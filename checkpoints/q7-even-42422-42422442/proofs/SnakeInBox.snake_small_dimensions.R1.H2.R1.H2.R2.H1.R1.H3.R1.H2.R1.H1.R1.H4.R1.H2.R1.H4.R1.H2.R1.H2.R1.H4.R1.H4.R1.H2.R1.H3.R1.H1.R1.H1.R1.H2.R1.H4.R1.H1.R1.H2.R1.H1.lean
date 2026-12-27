import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s41266 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2023543) (lf 1044923083607834632) (lf 57349)) (node (lf 2080612379) (lf 837753097467224088) (lf 2080612379) (lf 2080612379)) (node (lf 105565935583390) (lf 7527136356769936703512) (lf 105565935583390) (lf 105565935583390)) (node (lf 16711885001) (lf 116561923440716) (lf 16711885001) (lf 16711885001))) (node (node (lf 13745036271623) (lf 3547567) (lf 1098966279539032078) (lf 13745036271623)) (node (lf 15369347237) (lf 13087719478) (lf 15369347237) (lf 15369347237)) (node (lf 114912455614661) (lf 954863182198259740) (lf 114912455614661) (lf 114912455614661)) (node (lf 843877) (lf 9150539923744552026166) (lf 843877) (lf 843877))) (node (node (lf 1171471) (lf 3244349) (lf 1044939577892864062) (lf 1171471)) (node (lf 133603213631667) (lf 112163273293900) (lf 133603213631667) (lf 133603213631667)) (node (lf 61028197556239) (lf 10604232734) (lf 61028197556239) (lf 61028197556239)) (node (lf 13282196226605860044900) (lf 936823494854443016) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 29139004497941) (lf 3342697) (lf 1099005860212703288) (lf 29139004497941)) (node (lf 66524279136309) (lf 819738698689249304) (lf 66524279136309) (lf 66524279136309)) (node (lf 8855446076609772716176) (lf 1116992774689718326) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1080995317913796814) (lf 1004410480183771174) (lf 1080995317913796814) (lf 1080995317913796814)))) (node (node (node (lf 1335431) (lf 13872496543863466164280) (lf 9002812823478508863496) (lf 1335431)) (node (lf 6241361933) (lf 107214463729692) (lf 6241361933) (lf 6241361933)) (node (lf 1630403) (lf 954846692342661144) (lf 1630403) (lf 1630403)) (node (lf 1810635) (lf 15033417824) (lf 1810635) (lf 1810635))) (node (node (lf 9731907717) (lf 3227925) (lf 6567779561946705330196) (lf 9731907717)) (node (lf 15637733541) (lf 15033720928) (lf 15637733541) (lf 15637733541)) (node (lf 1663051) (lf 1080969471201902620) (lf 1663051) (lf 1663051)) (node (lf 1990891) (lf 1116994970625966138) (lf 1990891) (lf 1990891))) (node (node (lf 927820697673220230) (lf 3408201) (lf 801730897383931940) (lf 927820697673220230)) (node (lf 3825639461) (lf 954842291477118992) (lf 3825639461) (lf 3825639461)) (node (lf 8781650092566125265038) (lf 7084387480700872769566) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175145161) (lf 1044957718492545036) (lf 16175145161) (lf 16175145161))) (node (node (lf 954846693886673028) (lf 3539313) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 8254873643) (lf 8264852997332330070040) (lf 8254873643) (lf 8254873643)) (node (lf 9003002018649834406084) (lf 1117024660526923888) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129454063665) (lf 116012436029488) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 2483200005) (lf 138004951548090) (lf 8781289767206029213708) (lf 2483200005)) (node (lf 8191210140627843104910) (lf 13087260700) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 125908377247941) (lf 86869874556956) (lf 125908377247941) (lf 125908377247941)) (node (lf 794717) (lf 7379562419573154644020) (lf 794717) (lf 794717))) (node (node (lf 2885902347) (lf 3490079) (lf 8707800032884510294036) (lf 2885902347)) (node (lf 837764100167843978) (lf 864791188308672547) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 59928820162629) (lf 1117005965339246620) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906709733) (lf 918844283602698312) (lf 15906709733) (lf 15906709733))) (node (node (lf 10035389090457605750796) (lf 3539279) (lf 1098971775351849002) (lf 10035389090457605750796)) (node (lf 1098977826827436180) (lf 100065222246416) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 62128917192781) (lf 9150485867354883948574) (lf 62128917192781) (lf 62128917192781)) (node (lf 15772246187) (lf 950349691261059092) (lf 15772246187) (lf 15772246187))) (node (node (lf 10268893319) (lf 3441021) (lf 10268893319) (lf 10268893319)) (node (lf 9224227823600260169882) (lf 105563317338136) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827033) (lf 109963377180726) (lf 1827033) (lf 1827033)) (node (lf 7852679219) (lf 127558314950712) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 2617319431) (lf 16644964544) (lf 936825693676109836) (lf 2617319431)) (node (lf 1008911880453079184) (lf 1409187) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 13893165191) (lf 819754091852234780) (lf 13893165191) (lf 13893165191)) (node (lf 778271) (lf 7527109351664846848054) (lf 778271) (lf 778271))) (node (node (lf 9887580933094851559428) (lf 3178801) (lf 107762877497392) (lf 9887580933094851559428)) (node (lf 167133284139057) (lf 1080971125435793466) (lf 167133284139057) (lf 167133284139057)) (node (lf 114912724033677) (lf 900814494077878302) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449927719) (lf 9150593983432754987092) (lf 7449927719) (lf 7449927719))) (node (node (lf 936836693155233932) (lf 3408225) (lf 1062963868517138480) (lf 936836693155233932)) (node (lf 93696104730989123407757334) (lf 9150422809263519252496) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 132505178595473) (lf 13825835086) (lf 132505178595473) (lf 132505178595473)) (node (lf 1080994218402152652) (lf 129757338665068) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 10330573028832560988168) (lf 878307490117713936) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 35738356211743) (lf 6863008534118911098904) (lf 35738356211743) (lf 35738356211743)) (node (lf 5973385289) (lf 12483280954) (lf 5973385289) (lf 5973385289)) (node (lf 8121131061) (lf 7674476113383164837896) (lf 8121131061) (lf 8121131061))))) (node (node (node (node (lf 155655) (lf 8523800679) (lf 7674584199774221926408) (lf 155655)) (node (lf 2080595987) (lf 900827138058944536) (lf 2080595987) (lf 2080595987)) (node (lf 4362592313) (lf 8855301930079440338968) (lf 4362592313) (lf 4362592313)) (node (lf 1007709) (lf 13691240524) (lf 1007709) (lf 1007709))) (node (node (lf 9739988966106397196292) (lf 3178765) (lf 936826793187803150) (lf 9739988966106397196292)) (node (lf 125906229502117) (lf 13087752250) (lf 125906229502117) (lf 125906229502117)) (node (lf 119311039013061) (lf 864793387331960860) (lf 119311039013061) (lf 119311039013061)) (node (lf 942183) (lf 7379562422871689527354) (lf 942183) (lf 942183))) (node (node (lf 43432789794827) (lf 3244351) (lf 1098986071956291652) (lf 43432789794827)) (node (lf 8929043885775664726162) (lf 1080987068958376032) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 100949364644900102929465358) (lf 7379508364282998194206) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132506789404873) (lf 1044957718224109576) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 46732801187861) (lf 3309933) (lf 8781587032269226901566) (lf 46732801187861)) (node (lf 35737953542169) (lf 918817891967795224) (lf 35737953542169) (lf 35737953542169)) (node (lf 1745107) (lf 1080966176693944378) (lf 1745107) (lf 1745107)) (node (lf 131957436235982) (lf 122606955397162) (lf 131957436235982) (lf 131957436235982)))) (node (node (node (lf 1597579) (lf 16712130805) (lf 1044909887320424456) (lf 1597579)) (node (lf 10551960965571011592206) (lf 102265520603164) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 55530505183301) (lf 10603446300) (lf 55530505183301) (lf 55530505183301)) (node (lf 2056415) (lf 6863008549512073887796) (lf 2056415) (lf 2056415))) (node (node (lf 13490004101) (lf 3408153) (lf 6567806583544469602324) (lf 13490004101)) (node (lf 15570616484) (lf 16643981379) (lf 15570616484) (lf 15570616484)) (node (lf 5302214667) (lf 954873077803057180) (lf 5302214667) (lf 5302214667)) (node (lf 1990819) (lf 900825487046672448) (lf 1990819) (lf 1990819))) (node (node (lf 1187857) (lf 3162443) (lf 1071946878650089508) (lf 1187857)) (node (lf 64325255864357) (lf 6862900443329807499280) (lf 64325255864357) (lf 64325255864357)) (node (lf 53331750412365) (lf 7822257243650597011486) (lf 53331750412365) (lf 53331750412365)) (node (lf 7449976939) (lf 1004392886386851854) (lf 7449976939) (lf 7449976939))) (node (node (lf 1237015) (lf 3506547) (lf 1237015) (lf 1237015)) (node (lf 105015911276715) (lf 810742501127651352) (lf 105015911276715) (lf 105015911276715)) (node (lf 9003002017000365523092) (lf 102266661453876) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192107241) (lf 129757338239024) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 10000343173) (lf 1711434936395595868) (lf 765699906978791436) (lf 10000343173)) (node (lf 106113677910169) (lf 13087522846) (lf 106113677910169) (lf 106113677910169)) (node (lf 7822338331541218279556) (lf 12080021532) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6241820701) (lf 8855301945472603127860) (lf 6241820701) (lf 6241820701))) (node (node (lf 11476770955) (lf 3227941) (lf 801730904363253796) (lf 11476770955)) (node (lf 95119232770189) (lf 918841538581725238) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939109294114947140) (lf 1117009263874179100) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16443613413) (lf 8265096218100487585864) (lf 16443613413) (lf 16443613413))) (node (node (lf 88520417992845) (lf 3473749) (lf 104457765847088) (lf 88520417992845)) (node (lf 31339772796967) (lf 116557896908816) (lf 31339772796967) (lf 31339772796967)) (node (lf 53331750363153) (lf 8855392005370522796062) (lf 53331750363153) (lf 53331750363153)) (node (lf 7315742797) (lf 950357387842568212) (lf 7315742797) (lf 7315742797))) (node (node (lf 10671546503) (lf 3408255) (lf 10671546503) (lf 10671546503)) (node (lf 3959857181) (lf 116558433779736) (lf 3959857181) (lf 3959857181)) (node (lf 1728711) (lf 123157516910646) (lf 1728711) (lf 1728711)) (node (lf 16577896691) (lf 1099000917779185732) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 2617434119) (lf 136355549806784) (lf 8707800028486463782924) (lf 2617434119)) (node (lf 352291) (lf 102266124582947) (lf 352291) (lf 352291)) (node (lf 57729259987013) (lf 918833285130780700) (lf 57729259987013) (lf 57729259987013)) (node (lf 1843297) (lf 7379562420672666271798) (lf 1843297) (lf 1843297))) (node (node (lf 9887797112474236461060) (lf 3326257) (lf 130852622024752) (lf 9887797112474236461060)) (node (lf 32439284441139) (lf 900827140743299136) (lf 32439284441139) (lf 32439284441139)) (node (lf 121509793800333) (lf 94568604221470) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577798375) (lf 122606553030692) (lf 16577798375) (lf 16577798375))) (node (node (lf 1812111379) (lf 3514795) (lf 1071984262045827120) (lf 1812111379)) (node (lf 100617327796375) (lf 7527172381168909221904) (lf 100617327796375) (lf 100617327796375)) (node (lf 132506252353741) (lf 16644407416) (lf 132506252353741) (lf 132506252353741)) (node (lf 1957999) (lf 1004393987374891044) (lf 1957999) (lf 1957999))) (node (node (lf 88520954929289) (lf 107212048416784) (lf 88520954929289) (lf 88520954929289)) (node (lf 69823216705591) (lf 8855256894083166552088) (lf 69823216705591) (lf 69823216705591)) (node (lf 8120967257) (lf 116561118134336) (lf 8120967257) (lf 8120967257)) (node (lf 136905641320661) (lf 7674485120582419595272) (lf 136905641320661) (lf 136905641320661))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16712130743) (lf 7674611221371986198536) (lf 77978150488493595035746308)) (node (lf 10671579275) (lf 1080971123154092056) (lf 10671579275) (lf 10671579275)) (node (lf 1441187619047669808) (lf 7600959361861928157208) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1007699) (lf 136353267253326) (lf 1007699) (lf 1007699))) (node (node (lf 9740205143287027277828) (lf 3162383) (lf 9002947934765865107470) (lf 9740205143287027277828)) (node (lf 1324114369164140578) (lf 13087801408) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 128106595131529) (lf 1080966172666970140) (lf 128106595131529) (lf 128106595131529)) (node (lf 1925349) (lf 918836587021303866) (lf 1925349) (lf 1925349))) (node (node (lf 113809185431691) (lf 3547567) (lf 1098992669026058320) (lf 113809185431691)) (node (lf 3825639475) (lf 83572547584016) (lf 3825639475) (lf 3825639475)) (node (lf 131405666967695) (lf 8855247890182446678046) (lf 131405666967695) (lf 131405666967695)) (node (lf 15638257865) (lf 1004380791624548364) (lf 15638257865) (lf 15638257865))) (node (node (lf 99516071190675) (lf 3285391) (lf 8781695128555888640080) (lf 99516071190675)) (node (lf 11511056563710617616408) (lf 1080947480969052184) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1744981) (lf 1080973873275338824) (lf 1744981) (lf 1744981)) (node (lf 62129856946257) (lf 1044957720505810986) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 1089541) (lf 16712016089) (lf 8560226073697495678984) (lf 1089541)) (node (lf 86441664369572064459407374) (lf 109964249595932) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 46734412128261) (lf 864777994168942620) (lf 46734412128261) (lf 46734412128261)) (node (lf 1728667) (lf 8855256909476329340980) (lf 1728667) (lf 1728667))) (node (node (lf 13490135177) (lf 3375389) (lf 81367618945044) (lf 13490135177)) (node (lf 1400875) (lf 819754091852234787) (lf 1400875) (lf 1400875)) (node (lf 13758980235) (lf 109959619084316) (lf 13758980235) (lf 13758980235)) (node (lf 7852597349) (lf 8265069192104676802624) (lf 7852597349) (lf 7852597349))) (node (node (lf 26939175854089) (lf 3440973) (lf 7674728330355460833316) (lf 26939175854089)) (node (lf 7852171285) (lf 11543904272) (lf 7852171285) (lf 7852171285)) (node (lf 62127843434569) (lf 837756400565698590) (lf 62127843434569) (lf 62127843434569)) (node (lf 16040960235) (lf 1004407180038225934) (lf 16040960235) (lf 16040960235))) (node (node (lf 3691192343) (lf 3424633) (lf 3691192343) (lf 3691192343)) (node (lf 138001528610987) (lf 954857689203769368) (lf 138001528610987) (lf 138001528610987)) (node (lf 680007) (lf 113261777895476) (lf 680007) (lf 680007)) (node (lf 132507192074449) (lf 1004410480989077554) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 11074117765) (lf 14093884496544365527102) (lf 936836692819181580) (lf 11074117765)) (node (lf 123708011454623) (lf 837759151492251678) (lf 123708011454623) (lf 123708011454623)) (node (lf 1630279) (lf 13422362652) (lf 1630279) (lf 1630279)) (node (lf 15101305045) (lf 900818889976905780) (lf 15101305045) (lf 15101305045))) (node (node (lf 13624270987) (lf 3162407) (lf 91270202916902) (lf 13624270987)) (node (lf 95119165653132) (lf 107214598553654) (lf 95119165653132) (lf 95119165653132)) (node (lf 100344827939109294114897932) (lf 123153758814236) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16443547813) (lf 8265069198701746569292) (lf 16443547813) (lf 16443547813))) (node (node (lf 114909770817679) (lf 3408215) (lf 130849266139184) (lf 114909770817679)) (node (lf 65425170178103) (lf 6715425569931664982032) (lf 65425170178103) (lf 65425170178103)) (node (lf 123709085573325) (lf 1008893186406088734) (lf 123709085573325) (lf 123709085573325)) (node (lf 13429734148749317144652) (lf 122606553661476) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 1253401) (lf 3539327) (lf 1253401) (lf 1253401)) (node (lf 532533) (lf 10201579544) (lf 532533) (lf 532533)) (node (lf 2023647) (lf 105565599039546) (lf 2023647) (lf 2023647)) (node (lf 16577880243) (lf 1071984269629177960) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 13355786375) (lf 3227907) (lf 801728704132038670) (lf 13355786375)) (node (lf 1400995) (lf 136350985551939) (lf 1400995) (lf 1400995)) (node (lf 57729796874309) (lf 1080962874132037660) (lf 57729796874309) (lf 57729796874309)) (node (lf 1585320401457348688) (lf 864791192469504054) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 112711552868493) (lf 3359031) (lf 1098976176351641650) (lf 112711552868493)) (node (lf 92487031319405306755432466) (lf 105564056043584) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8117504253868195217548) (lf 105563719991326) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040911047) (lf 1004384089891045384) (lf 16040911047) (lf 16040911047))) (node (node (lf 10134659219) (lf 3228003) (lf 7674701316454277955634) (lf 10134659219)) (node (lf 855784546461073558) (lf 8855355968876922372112) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 123709085524113) (lf 927840490828185652) (lf 123709085524113) (lf 123709085524113)) (node (lf 69826438324303) (lf 122606552809508) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 119307817394313) (lf 94568200822808) (lf 119307817394313) (lf 119307817394313)) (node (lf 11732696719620923932726) (lf 7527109335172172431384) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 8120901657) (lf 12885934144) (lf 8120901657) (lf 8120901657)) (node (lf 136905641205941) (lf 9002677715489687502856) (lf 136905641205941) (lf 136905641205941))))) (node (node (node (node (lf 1335429) (lf 2039929) (lf 936823494652854280) (lf 1335429)) (node (lf 837756402512576650) (lf 286748) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 565315) (lf 7600977376260437671960) (lf 565315) (lf 565315)) (node (lf 1007643) (lf 136353669906516) (lf 1007643) (lf 1007643))) (node (node (lf 10268778631) (lf 3522833) (lf 936836693356052500) (lf 10268778631)) (node (lf 15503515783) (lf 13691805772) (lf 15503515783) (lf 15503515783)) (node (lf 8560226109437932765320) (lf 918839882200645660) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1925351) (lf 9150593969139103825978) (lf 1925351) (lf 1925351))) (node (node (lf 113810124955787) (lf 3342661) (lf 1071986464424575084) (lf 113810124955787)) (node (lf 3557187621) (lf 810727101253779472) (lf 3557187621) (lf 3557187621)) (node (lf 131405532684431) (lf 7822239229252087496734) (lf 131405532684431) (lf 131405532684431)) (node (lf 16712016101) (lf 122604942131212) (lf 16712016101) (lf 16712016101))) (node (node (lf 117108257235077) (lf 3441009) (lf 8781713156148537688168) (lf 117108257235077)) (node (lf 1531963) (lf 86871619387416) (lf 1531963) (lf 1531963)) (node (lf 102762974726248130400632852) (lf 1008922876307046484) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856716849) (lf 14965735472) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 4630585349) (lf 1007675) (lf 720654015100207116) (lf 4630585349)) (node (lf 88521357582479) (lf 116561319460892) (lf 88521357582479) (lf 88521357582479)) (node (lf 117111747322053) (lf 954849988058529820) (lf 117111747322053) (lf 117111747322053)) (node (lf 9224371956932425629850) (lf 8264979113515059462196) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 2885787659) (lf 3359007) (lf 855765297222058004) (lf 2885787659)) (node (lf 102815948431499) (lf 954870335466537012) (lf 102815948431499) (lf 102815948431499)) (node (lf 8634004080183119200394) (lf 1117004865827602460) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7315693605) (lf 9150539929242110165056) (lf 7315693605) (lf 7315693605))) (node (node (lf 44531361882121) (lf 3408207) (lf 7674701309857208188966) (lf 44531361882121)) (node (lf 134702322458773) (lf 1080958478233501712) (lf 134702322458773) (lf 134702322458773)) (node (lf 62127843434513) (lf 9150449838557864919070) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846282987) (lf 1044957718626762766) (lf 16846282987) (lf 16846282987))) (node (node (lf 3691241495) (lf 3219847) (lf 3691241495) (lf 3691241495)) (node (lf 1126004372998078634) (lf 94568201568280) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 581655) (lf 136351522422836) (lf 581655) (lf 581655)) (node (lf 16175177937) (lf 114354779979832) (lf 16175177937) (lf 16175177937)))) (node (node (node (lf 13221798021) (lf 16712081601) (lf 1098966279404814348) (lf 13221798021)) (node (lf 123708011454609) (lf 954870333990141982) (lf 123708011454609) (lf 123708011454609)) (node (lf 13893181639) (lf 15033171996) (lf 13893181639) (lf 13893181639)) (node (lf 1826911) (lf 954862085505450036) (lf 1826911) (lf 1826911))) (node (node (lf 1155085) (lf 3162411) (lf 1044928582776586282) (lf 1155085)) (node (lf 1062944631225090188) (lf 954870335869190202) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130305886871749) (lf 11544018974) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449944167) (lf 9150539936938691559502) (lf 7449944167) (lf 7449944167))) (node (node (lf 114909770817673) (lf 3391835) (lf 1071961172301299760) (lf 114909770817673)) (node (lf 34638307680279) (lf 810727106220032016) (lf 34638307680279) (lf 34638307680279)) (node (lf 132505178595529) (lf 12483657786) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507057823949) (lf 14966587448) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10330428896601853558792) (lf 107212047613968) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1564735) (lf 7822230218754297856024) (lf 1564735) (lf 1564735)) (node (lf 2023575) (lf 116560715481146) (lf 2023575) (lf 2023575)) (node (lf 8121131123) (lf 5239505895649074839560) (lf 8121131123) (lf 8121131123)))) (node (node (node (lf 11208417415) (lf 3326211) (lf 936836692953399310) (lf 11208417415)) (node (lf 1315106069256880132) (lf 13087703092) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 99135754527527676485877828) (lf 864791188308672540) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15101272273) (lf 7600977392753112088630) (lf 15101272273) (lf 15101272273))) (node (node (lf 7527046280383705464964) (lf 3211577) (lf 129753110380600) (lf 7527046280383705464964)) (node (lf 102816485367955) (lf 109964250038344) (lf 102816485367955) (lf 102816485367955)) (node (lf 8707854109071898083468) (lf 116558836432926) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9076870068535266164902) (lf 1004396184519131144) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 12013756563) (lf 3178857) (lf 1044949469739221048) (lf 12013756563)) (node (lf 1107989974220062870) (lf 711652306021744664) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8265082710607389065360) (lf 98967590256692) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 13503584177088541573198) (lf 1044957720103157796) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 972861642219094152) (lf 10939990040) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 106115691372703) (lf 8855274908481676066840) (lf 106115691372703) (lf 106115691372703)) (node (lf 14564368537) (lf 131954818023496) (lf 14564368537) (lf 14564368537)) (node (lf 1117027414004498612) (lf 801728703729385480) (lf 1117027414004498612) (lf 1117027414004498612)))))) (node (node (node (node (node (lf 90117) (lf 8523817079) (lf 1062937482117349384) (lf 90117)) (node (lf 1946378259) (lf 878304192119652376) (lf 1946378259) (lf 1946378259)) (node (lf 105565935550622) (lf 7600923333064909127704) (lf 105565935550622) (lf 105565935550622)) (node (lf 14564270233) (lf 123158993305676) (lf 14564270233) (lf 14564270233))) (node (node (lf 40133852209159) (lf 3383707) (lf 78069084061710) (lf 40133852209159)) (node (lf 12148056197) (lf 12482723875) (lf 12148056197) (lf 12148056197)) (node (lf 128106595147973) (lf 1008906378532012060) (lf 128106595147973) (lf 128106595147973)) (node (lf 876645) (lf 954863185017077814) (lf 876645) (lf 876645))) (node (node (lf 17043571204107) (lf 3277117) (lf 1071961175657136190) (lf 17043571204107)) (node (lf 133603213598867) (lf 1008922877850550356) (lf 133603213598867) (lf 133603213598867)) (node (lf 61028197523471) (lf 6715425577628246376478) (lf 61028197523471) (lf 61028197523471)) (node (lf 13282160193960349040712) (lf 950373879711924232) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 46731190542357) (lf 3178861) (lf 1071986461069115448) (lf 46731190542357)) (node (lf 35737953558553) (lf 837753097467166744) (lf 35737953558553) (lf 35737953558553)) (node (lf 696403) (lf 100067101884470) (lf 696403) (lf 696403)) (node (lf 131957436268774) (lf 1004417077253636134) (lf 131957436268774) (lf 131957436268774)))) (node (node (node (lf 1597575) (lf 13872496543863466033208) (lf 855758700152291336) (lf 1597575)) (node (lf 10478164980977407000588) (lf 100059182293020) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1663171) (lf 9150593950447406153752) (lf 1663171) (lf 1663171)) (node (lf 2056413) (lf 136355548954736) (lf 2056413) (lf 2056413))) (node (node (lf 110510650499205) (lf 3277077) (lf 738671706507608084) (lf 110510650499205)) (node (lf 15637733513) (lf 15033983072) (lf 15637733513) (lf 15637733513)) (node (lf 5302231115) (lf 1116998268757737500) (lf 5302231115) (lf 5302231115)) (node (lf 1925315) (lf 7822320312737077985344) (lf 1925315) (lf 1925315))) (node (node (lf 927828394321764490) (lf 3424585) (lf 8781451909986754379812) (lf 927828394321764490)) (node (lf 3825639445) (lf 1116971880478375952) (lf 3825639445) (lf 3825639445)) (node (lf 8781650092016033906830) (lf 7379535385880762466334) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712016073) (lf 1071979316256817164) (lf 16712016073) (lf 16712016073))) (node (node (lf 954862087250813074) (lf 3359091) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 34638576115755) (lf 9150296712871999160344) (lf 34638576115755) (lf 34638576115755)) (node (lf 8117540287063797563540) (lf 131952939090032) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13577312605488510992464) (lf 122609505796144) (lf 13577312605488510992464) (lf 13577312605488510992464)))) (node (node (node (lf 4630683653) (lf 1007733) (lf 7674512144379207122956) (lf 4630683653)) (node (lf 8191210140627843072142) (lf 10603487262) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 117111747289221) (lf 1409052) (lf 117111747289221) (lf 117111747289221)) (node (lf 6510321693) (lf 7527136372163099492404) (lf 6510321693) (lf 6510321693))) (node (node (lf 5033517067) (lf 3522847) (lf 8781587009179482718228) (lf 5033517067)) (node (lf 1053944578930204834) (lf 864791194952532022) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 44535388872717) (lf 113258154016796) (lf 44535388872717) (lf 44535388872717)) (node (lf 16443580645) (lf 7822347338732888768584) (lf 16443580645) (lf 16443580645))) (node (node (lf 10035389090457605750792) (lf 3375445) (lf 7674701312056231444522) (lf 10035389090457605750792)) (node (lf 134152566636692) (lf 102264245534736) (lf 134152566636692) (lf 134152566636692)) (node (lf 53331750395921) (lf 8265060166213724373022) (lf 53331750395921) (lf 53331750395921)) (node (lf 9224444023324234301610) (lf 1004392886789505044) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12282175639) (lf 3506557) (lf 12282175639) (lf 12282175639)) (node (lf 4362559541) (lf 109961363914776) (lf 4362559541) (lf 4362559541)) (node (lf 1777863) (lf 112162400469046) (lf 1777863) (lf 1777863)) (node (lf 7986896947) (lf 130856849883192) (lf 7986896947) (lf 7986896947)))) (node (node (node (lf 4764803079) (lf 16644833472) (lf 855760899175546892) (lf 4764803079)) (node (lf 1008911880453030032) (lf 1597612) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 8486430125394151096454) (lf 837768490630152220) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1843423) (lf 8264979114614571089974) (lf 1843423) (lf 1843423))) (node (node (lf 9887797105876965343236) (lf 3211569) (lf 114359947362352) (lf 9887797105876965343236)) (node (lf 167133284016144) (lf 102263037575203) (lf 167133284016144) (lf 167133284016144)) (node (lf 121510062301325) (lf 1008900885134966814) (lf 121510062301325) (lf 121510062301325)) (node (lf 7986798631) (lf 9150666041026793046100) (lf 7986798631) (lf 7986798631))) (node (node (lf 936836693155233928) (lf 3440993) (lf 1071971067906097200) (lf 936836693155233928)) (node (lf 105015642841255) (lf 837748703984304144) (lf 105015642841255) (lf 105015642841255)) (node (lf 123709085556937) (lf 14228488276) (lf 123709085556937) (lf 123709085556937)) (node (lf 1080994218402152620) (lf 130852622024787) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 10330573028832560971784) (lf 900827137522073616) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 69823350956087) (lf 7084369463003828371480) (lf 69823350956087) (lf 69823350956087)) (node (lf 8120901717) (lf 109964048269376) (lf 8120901717) (lf 8120901717)) (node (lf 66528305913909) (lf 720654014831771656) (lf 66528305913909) (lf 66528305913909))))) (node (node (node (node (lf 548871) (lf 8523800631) (lf 747672308692598792) (lf 548871)) (node (lf 2080595979) (lf 918841536568459288) (lf 2080595979) (lf 2080595979)) (node (lf 4362592305) (lf 9150449835259330035736) (lf 4362592305) (lf 4362592305)) (node (lf 761883) (lf 116562057658446) (lf 761883) (lf 761883))) (node (node (lf 9740205138888510980100) (lf 3195149) (lf 8560226076996030562318) (lf 9740205138888510980100)) (node (lf 8412526040113556504708) (lf 12885426211) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 128107132035269) (lf 927843783054671900) (lf 128107132035269) (lf 128107132035269)) (node (lf 942187) (lf 9150449853951027707962) (lf 942187) (lf 942187))) (node (node (lf 43432789794823) (lf 3326271) (lf 1044949473497514064) (lf 43432789794823)) (node (lf 8929061900174174208146) (lf 123158389571680) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 100949364644900102929432590) (lf 7527082316872943042590) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175145191) (lf 1062972116733624328) (lf 16175145191) (lf 16175145191))) (node (node (lf 83417800140907063963435012) (lf 3342701) (lf 8781695118660283990078) (lf 83417800140907063963435012)) (node (lf 66524816023605) (lf 927825091356753944) (lf 66524816023605) (lf 66524816023605)) (node (lf 1728707) (lf 1116994973712973882) (lf 1728707) (lf 1728707)) (node (lf 131407344877774) (lf 122606955462698) (lf 131407344877774) (lf 131407344877774)))) (node (node (node (lf 1335443) (lf 136905775554793) (lf 1071931485487300616) (lf 1335443)) (node (lf 10551960982613777399830) (lf 107214866432028) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 42336097181701) (lf 810734797835190300) (lf 42336097181701) (lf 42336097181701)) (node (lf 1826971) (lf 7084369478396991160372) (lf 1826971) (lf 1826971))) (node (node (lf 10268844169) (lf 3424537) (lf 765693304271880212) (lf 10268844169)) (node (lf 127554490237064) (lf 16644595832) (lf 127554490237064) (lf 127554490237064)) (node (lf 99740291179273090748661770) (lf 1008916274136809500) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8929278100447367282850) (lf 7600977398250670227520) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9346855575561) (lf 3342667) (lf 1098968476816965668) (lf 9346855575561)) (node (lf 64325255864341) (lf 7084261372214724771856) (lf 64325255864341) (lf 64325255864341)) (node (lf 62127843434573) (lf 8264979101420431556638) (lf 62127843434573) (lf 62127843434573)) (node (lf 7315742763) (lf 1004393985898496014) (lf 7315742763) (lf 7315742763))) (node (node (lf 1677910035) (lf 3252619) (lf 1677910035) (lf 1677910035)) (node (lf 105015911276699) (lf 819749700382408728) (lf 105015911276699) (lf 105015911276699)) (node (lf 729159) (lf 105565196386356) (lf 729159) (lf 729159)) (node (lf 16175194349) (lf 130856044576816) (lf 16175194349) (lf 16175194349)))) (node (node (node (lf 11074084997) (lf 69826975227967) (lf 87970325856268) (lf 11074084997)) (node (lf 123705863954585) (lf 878300893987373086) (lf 123705863954585) (lf 123705863954585)) (node (lf 8412634141899923931268) (lf 12214255644) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 761933) (lf 9150449850652492824628) (lf 761933) (lf 761933))) (node (node (lf 13624254603) (lf 3260709) (lf 90170691354660) (lf 13624254603)) (node (lf 130303739125925) (lf 954870335600754742) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344237589254090412032012) (lf 116556688949276) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906676933) (lf 9150539933640156676168) (lf 15906676933) (lf 15906676933))) (node (node (lf 114908697059469) (lf 3490133) (lf 114354578456624) (lf 114908697059469)) (node (lf 65424767508531) (lf 131951059927056) (lf 65424767508531) (lf 65424767508531)) (node (lf 62127843385361) (lf 9150539910550412492830) (lf 62127843385361) (lf 62127843385361)) (node (lf 7584194661) (lf 1004410478975811604) (lf 7584194661) (lf 7584194661))) (node (node (lf 12282224791) (lf 3441023) (lf 12282224791) (lf 12282224791)) (node (lf 483381) (lf 123155503644696) (lf 483381) (lf 483381)) (node (lf 2023635) (lf 131953610063926) (lf 2023635) (lf 2023635)) (node (lf 16846332147) (lf 1062972121565462608) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 9597689991) (lf 3162371) (lf 8781587004781436207116) (lf 9597689991)) (node (lf 417827) (lf 109962706092067) (lf 417827) (lf 417827)) (node (lf 40136939708425) (lf 927840484519739420) (lf 40136939708425) (lf 40136939708425)) (node (lf 12986944728738600517712) (lf 7527136373262611120182) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 95117487743115) (lf 3162419) (lf 134151156957232) (lf 95117487743115)) (node (lf 92484965266054652776169490) (lf 918841539252813888) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 130305886822541) (lf 98966650126366) (lf 130305886822541) (lf 130305886822541)) (node (lf 15638257863) (lf 14965956656) (lf 15638257863) (lf 15638257863))) (node (node (lf 3422724115) (lf 3539297) (lf 1071986461069115440) (lf 3422724115)) (node (lf 135801968418983) (lf 7600959357463881646096) (lf 135801968418983) (lf 135801968418983)) (node (lf 123709085556881) (lf 1409150) (lf 123709085556881) (lf 123709085556881)) (node (lf 69826572574827) (lf 1004396186398179364) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 88520954912905) (lf 89620398440472) (lf 88520954912905) (lf 88520954912905)) (node (lf 69823216705567) (lf 9150404799263056248856) (lf 69823216705567) (lf 69823216705567)) (node (lf 6510288921) (lf 123158187999296) (lf 6510288921) (lf 6510288921)) (node (lf 136905641320629) (lf 720657313366704136) (lf 136905641320629) (lf 136905641320629))))) (node (node (node (node (lf 1106053) (lf 16577880247) (lf 74770549178376) (lf 1106053)) (node (lf 12550660251) (lf 107212585287704) (lf 12550660251) (lf 12550660251)) (node (lf 12953575585) (lf 7822320290746845429784) (lf 12953575585) (lf 12953575585)) (node (lf 679963) (lf 13825458254) (lf 679963) (lf 679963))) (node (node (lf 84122371432583) (lf 3326223) (lf 9003083042754686468110) (lf 84122371432583)) (node (lf 1324114368157466630) (lf 13423108168) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 128107132035209) (lf 1116994970222805020) (lf 128107132035209) (lf 128107132035209)) (node (lf 1990885) (lf 8855364999165921312826) (lf 1990885) (lf 1990885))) (node (node (lf 87420906365063) (lf 3178821) (lf 1062977066146562152) (lf 87420906365063)) (node (lf 31339638579237) (lf 6715299469142098378768) (lf 31339638579237) (lf 31339638579237)) (node (lf 131405532717255) (lf 9150395795362336374814) (lf 131405532717255) (lf 131405532717255)) (node (lf 132506789388489) (lf 1004384090159480844) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 117108257235091) (lf 3342703) (lf 9003056057440805912656) (lf 117108257235091)) (node (lf 11511308769138242404404) (lf 1116976278524887064) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 64327135043605) (lf 109962706534472) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856946225) (lf 1071979318270083114) (lf 62129856946225) (lf 62129856946225)))) (node (node (node (lf 872488965) (lf 1121531563521933528) (lf 8707800026287440527368) (lf 872488965)) (node (lf 88521357615255) (lf 112163272884252) (lf 88521357615255) (lf 88521357615255)) (node (lf 97926681079912863791333380) (lf 900806791724777500) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 2056395) (lf 9150404814656219037748) (lf 2056395) (lf 2056395))) (node (node (lf 7379382255801213173892) (lf 3391773) (lf 1098959680723877908) (lf 7379382255801213173892)) (node (lf 1342104577679573002) (lf 819754092724666420) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 15772278987) (lf 927853678659469340) (lf 15772278987) (lf 15772278987)) (node (lf 7047258181) (lf 8855365002464456196160) (lf 7047258181) (lf 7047258181))) (node (node (lf 44531361898505) (lf 3457357) (lf 8707800041680603316260) (lf 44531361898505)) (node (lf 99517816152213) (lf 819749699845537808) (lf 99517816152213) (lf 99517816152213)) (node (lf 44535523123217) (lf 7379562407478526738462) (lf 44535523123217) (lf 44535523123217)) (node (lf 16846266603) (lf 1004410478573158414) (lf 16846266603) (lf 16846266603))) (node (node (lf 2080563219) (lf 3449251) (lf 2080563219) (lf 2080563219)) (node (lf 102816351084699) (lf 1008900884732313624) (lf 102816351084699) (lf 102816351084699)) (node (lf 974931) (lf 116560312827956) (lf 974931) (lf 974931)) (node (lf 16175194321) (lf 1071979318806954034) (lf 16175194321) (lf 16175194321)))) (node (node (node (lf 13221601413) (lf 14093884494345342271550) (lf 1044923083876270092) (lf 13221601413)) (node (lf 106113677861009) (lf 878304192522305566) (lf 106113677861009) (lf 106113677861009)) (node (lf 5302198343) (lf 13690830876) (lf 5302198343) (lf 5302198343)) (node (lf 15101305037) (lf 918833288486420532) (lf 15101305037) (lf 15101305037))) (node (node (lf 11476885643) (lf 3211559) (lf 936839992696242214) (lf 11476885643)) (node (lf 129753983303844) (lf 864793393975787578) (lf 129753983303844) (lf 129753983303844)) (node (lf 114912724082885) (lf 1117024657037197340) (lf 114912724082885) (lf 114912724082885)) (node (lf 15369543845) (lf 8855365009061525962828) (lf 15369543845) (lf 15369543845))) (node (node (lf 88520417976457) (lf 3424599) (lf 134148203675696) (lf 88520417976457)) (node (lf 31339772698647) (lf 6862999522521609830416) (lf 31339772698647) (lf 31339772698647)) (node (lf 132505178595533) (lf 1116979577463177246) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507057873101) (lf 14161281072) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 31337759301641) (lf 107214597963811) (lf 31337759301641) (lf 31337759301641)) (node (lf 532509) (lf 6715425574329711493144) (lf 532509) (lf 532509)) (node (lf 1826967) (lf 109963645616186) (lf 1826967) (lf 1826967)) (node (lf 16846315699) (lf 1099005867393450088) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 10134610055) (lf 3252619) (lf 87970460139534) (lf 10134610055)) (node (lf 1466531) (lf 12080021539) (lf 1466531) (lf 1466531)) (node (lf 44535120437257) (lf 1116991671687872540) (lf 44535120437257) (lf 44535120437257)) (node (lf 1585320401457315920) (lf 7527172402059630149686) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 112711552835717) (lf 3424567) (lf 104464342564920) (lf 112711552835717)) (node (lf 102816619602099) (lf 107215269642304) (lf 102816619602099) (lf 102816619602099)) (node (lf 8707800064226900869260) (lf 109961766567966) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040911015) (lf 122606285029384) (lf 16040911015) (lf 16040911015))) (node (node (lf 10403094675) (lf 3260771) (lf 8781505960878864318514) (lf 10403094675)) (node (lf 1107989974220161190) (lf 8855364976076177129488) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 132505178546321) (lf 1008905284121002036) (lf 132505178546321) (lf 132505178546321)) (node (lf 69826438291535) (lf 1004407181514620964) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 720660063086346376) (lf 94568201084952) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11732696719620923899934) (lf 7600896311467144855576) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 15101272277) (lf 113263120072776) (lf 15101272277) (lf 15101272277)) (node (lf 136905641074869) (lf 747685508200841224) (lf 136905641074869) (lf 136905641074869))))) (node (node (node (node (lf 1597573) (lf 66528440295481) (lf 1044909887320358920) (lf 1597573)) (node (lf 1946378261) (lf 1335324) (lf 1946378261) (lf 1946378261)) (node (lf 581699) (lf 918817895323631640) (lf 581699) (lf 581699)) (node (lf 104576584825608356753915930) (lf 14228111444) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 110511187370119) (lf 3358995) (lf 1044923084413141012) (lf 110511187370119)) (node (lf 127005875298439) (lf 13825761358) (lf 127005875298439) (lf 127005875298439)) (node (lf 8560262138234951729288) (lf 927847081589604380) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1990887) (lf 1008908579568877626) (lf 1990887) (lf 1990887))) (node (node (lf 113810124955783) (lf 3293511) (lf 1099008062188847212) (lf 113810124955783)) (node (lf 3557187605) (lf 837748699420655632) (lf 3557187605) (lf 3557187605)) (node (lf 8781650092566125297862) (lf 8264961087021922041886) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15638241481) (lf 122604942196748) (lf 15638241481) (lf 15638241481))) (node (node (lf 117110136316053) (lf 3457393) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228341811) (lf 6862900447727854010392) (lf 4228341811) (lf 4228341811)) (node (lf 134704738771093) (lf 1080987067414872160) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129722695761) (lf 122608297689136) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 1409392645) (lf 8523833403) (lf 639588116121894924) (lf 1409392645)) (node (lf 105014166282383) (lf 123158389325852) (lf 105014166282383) (lf 105014166282383)) (node (lf 125907840344261) (lf 1008893184392282140) (lf 125907840344261) (lf 125907840344261)) (node (lf 1810525) (lf 8855274923874838855732) (lf 1810525) (lf 1810525))) (node (node (lf 5033271307) (lf 3408159) (lf 936830091722686484) (lf 5033271307)) (node (lf 129205167038635) (lf 1008913530995081268) (lf 129205167038635) (lf 129205167038635)) (node (lf 1679437) (lf 112158642372636) (lf 1679437) (lf 1679437)) (node (lf 7852564549) (lf 954868682575216704) (lf 7852564549) (lf 7852564549))) (node (node (lf 44533509398541) (lf 3440975) (lf 801734195918815274) (lf 44533509398541)) (node (lf 99517749035156) (lf 1116987275252531216) (lf 99517749035156) (lf 99517749035156)) (node (lf 53331750395977) (lf 864777998329970718) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040943819) (lf 1062972117136277518) (lf 16040943819) (lf 16040943819))) (node (node (lf 3691175943) (lf 3375485) (lf 3691175943) (lf 3691175943)) (node (lf 1126004372998078618) (lf 98966247473176) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 974871) (lf 12080627764) (lf 974871) (lf 974871)) (node (lf 16175145169) (lf 116012436029496) (lf 16175145169) (lf 16175145169)))) (node (node (node (lf 7231862348606289805445) (lf 16711950529) (lf 9002749775282748817420) (lf 7231862348606289805445)) (node (lf 864779649745617040) (lf 1008913529518686238) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 15503794375) (lf 16107044892) (lf 15503794375) (lf 15503794375)) (node (lf 794719) (lf 1008905281033994292) (lf 794719) (lf 794719))) (node (node (lf 15944059559947) (lf 3195179) (lf 97867272699952) (lf 15944059559947)) (node (lf 129753983254668) (lf 1008913531397734458) (lf 129753983254668) (lf 129753983254668)) (node (lf 112713566560397) (lf 810742501530304542) (lf 112713566560397) (lf 112713566560397)) (node (lf 7047274567) (lf 954876379156611150) (lf 7047274567) (lf 7047274567))) (node (node (lf 720655664502898824) (lf 3440987) (lf 936856480001851440) (lf 720655664502898824)) (node (lf 65425170161703) (lf 6863008529720864587792) (lf 65425170161703) (lf 65425170161703)) (node (lf 114912858284177) (lf 12886310976) (lf 114912858284177) (lf 114912858284177)) (node (lf 132507057823917) (lf 122608298491966) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10330573011789929414664) (lf 13087408144) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 35738356244535) (lf 8855247886883911794712) (lf 35738356244535) (lf 35738356244535)) (node (lf 9076798002143725928598) (lf 123157785346106) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 7852679253) (lf 720652915320127496) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 13356032135) (lf 3350935) (lf 1044923084010487822) (lf 13356032135)) (node (lf 10773348927598900822020) (lf 12214255651) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 99135164195684672269221896) (lf 900819985864507420) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15101272225) (lf 918834387998048310) (lf 15101272225) (lf 15101272225))) (node (node (lf 918828891648401546) (lf 3227961) (lf 130852622024760) (lf 918828891648401546)) (node (lf 133603213615283) (lf 954875284275494988) (lf 133603213615283) (lf 133603213615283)) (node (lf 1695823) (lf 123155906297886) (lf 1695823) (lf 1695823)) (node (lf 1908841) (lf 122604673695752) (lf 1908841) (lf 1908841))) (node (node (lf 7748434236364146507923) (lf 3211625) (lf 1062963868517138488) (lf 7748434236364146507923)) (node (lf 9076653868811560468630) (lf 94568200765464) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8855378520966094717072) (lf 900819992575541302) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 13503584176538450182222) (lf 1062972118612672548) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 972865490711134344) (lf 10201096216) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 105015911309471) (lf 9150422813661565763608) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101272265) (lf 136352864600136) (lf 15101272265) (lf 15101272265)) (node (lf 1117027414004367540) (lf 87970057486344) (lf 1117027414004367540) (lf 1117027414004367540)))))) (node (node (node (node (node (lf 155653) (lf 8121147447) (lf 1071944681372106760) (lf 155653)) (node (lf 1946378251) (lf 864780748853870616) (lf 1946378251) (lf 1946378251)) (node (lf 105015844192414) (lf 7822284261949826400280) (lf 105015844192414) (lf 105015844192414)) (node (lf 16711884953) (lf 131955086458956) (lf 16711884953) (lf 16711884953))) (node (node (lf 13745036271621) (lf 3227913) (lf 936826793187737614) (lf 13745036271621)) (node (lf 15369412773) (lf 12483584058) (lf 15369412773) (lf 15369412773)) (node (lf 114912455614601) (lf 1116992771199516700) (lf 114912455614601) (lf 114912455614601)) (node (lf 942181) (lf 9150593966940080570422) (lf 942181) (lf 942181))) (node (node (lf 17043571204103) (lf 3162431) (lf 936856485370658884) (lf 17043571204103)) (node (lf 6863008549520194945170) (lf 1080980471888609364) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 100949364644900102929465414) (lf 6862999530218191224862) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13282196226605860044872) (lf 936823495659749384) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 46732801155093) (lf 3195245) (lf 1099008059235991608) (lf 46732801155093)) (node (lf 66524816023607) (lf 864774695634042904) (lf 66524816023607) (lf 66524816023607)) (node (lf 942163) (lf 900822191598796858) (lf 942163) (lf 942163)) (node (lf 1080995317913796814) (lf 1044957720237375526) (lf 1080995317913796814) (lf 1080995317913796814)))) (node (node (node (lf 1204363) (lf 13872496543862660726840) (lf 882780298319167496) (lf 1204363)) (node (lf 1302559) (lf 100066497314844) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 1008889887871205400) (lf 1613893) (lf 1613893)) (node (lf 1810587) (lf 16107159664) (lf 1810587) (lf 1810587))) (node (node (lf 10268778629) (lf 3326229) (lf 7674584206371291693076) (lf 10268778629)) (node (lf 15637717129) (lf 16107724912) (lf 15637717129) (lf 15637717129)) (node (lf 7181279307) (lf 105561572507676) (lf 7181279307) (lf 7181279307)) (node (lf 1925283) (lf 8855337980866691924032) (lf 1925283) (lf 1925283))) (node (node (lf 927828394321764486) (lf 3457353) (lf 9002812838871671652388) (lf 927828394321764486)) (node (lf 7852204085) (lf 79173293146128) (lf 7852204085) (lf 7852204085)) (node (lf 1712209) (lf 7527109338470707314718) (lf 1712209) (lf 1712209)) (node (lf 9150666052579048063176) (lf 1099000914021089292) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 954862087049461892) (lf 3391859) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 34638576050203) (lf 711652312464211992) (lf 34638576050203) (lf 34638576050203)) (node (lf 9003002018649834406036) (lf 136350985601144) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13577312605488510795824) (lf 127557509644336) (lf 13577312605488510795824) (lf 13577312605488510795824)))) (node (node (node (lf 4630814725) (lf 1007725) (lf 9002677717688710758412) (lf 4630814725)) (node (lf 8191210140077751713934) (lf 10940039198) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 125907840311429) (lf 102266124582940) (lf 125907840311429) (lf 125907840311429)) (node (lf 6241820749) (lf 7600923348458071916596) (lf 6241820749) (lf 6241820749))) (node (node (lf 9597722763) (lf 3178789) (lf 9002947938064399990804) (lf 9597722763)) (node (lf 1053936882281627786) (lf 878307492667850806) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 59929625468997) (lf 1008922871206674460) (lf 59929625468997) (lf 59929625468997)) (node (lf 15638241477) (lf 8265069196502723313736) (lf 15638241477) (lf 15638241477))) (node (node (lf 10035389090457605734408) (lf 3391829) (lf 97860293378096) (lf 10035389090457605734408)) (node (lf 1499191) (lf 105562780467216) (lf 1499191) (lf 1499191)) (node (lf 62127843418129) (lf 918821193858514974) (lf 62127843418129) (lf 62127843418129)) (node (lf 1941613) (lf 1004396185324437524) (lf 1941613) (lf 1941613))) (node (node (lf 10671546515) (lf 3359103) (lf 10671546515) (lf 10671546515)) (node (lf 4362559517) (lf 112160387203096) (lf 4362559517) (lf 4362559517)) (node (lf 2023641) (lf 113261912113206) (lf 2023641) (lf 2023641)) (node (lf 8255332403) (lf 1071979319612260414) (lf 8255332403) (lf 8255332403)))) (node (node (node (lf 2617368583) (lf 16107962560) (lf 936825693676175372) (lf 2617368583)) (node (lf 303139) (lf 100067101294627) (lf 303139) (lf 303139)) (node (lf 1646665) (lf 864790088797028380) (lf 1646665) (lf 1646665)) (node (lf 1827023) (lf 9150422830154240180278) (lf 1827023) (lf 1827023))) (node (node (lf 9887797112474236461066) (lf 3244337) (lf 127554087092272) (lf 9887797112474236461066)) (node (lf 1369155863667154960) (lf 102263037648954) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 130306155323533) (lf 1080958479173025822) (lf 130306155323533) (lf 130306155323533)) (node (lf 6912794663) (lf 1117009264277127252) (lf 6912794663) (lf 6912794663))) (node (node (lf 936836693155217544) (lf 3473761) (lf 1098992666072973360) (lf 936836693155217544)) (node (lf 105015642841239) (lf 7379562399781945344016) (lf 105015642841239) (lf 105015642841239)) (node (lf 132505178579145) (lf 15033794656) (lf 132505178579145) (lf 132505178579145)) (node (lf 1080994218401956012) (lf 130856850292846) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 88520954929301) (lf 918841536031588368) (lf 88520954929301) (lf 88520954929301)) (node (lf 69823350956063) (lf 7822239225953552613400) (lf 69823350956063) (lf 69823350956063)) (node (lf 5973385241) (lf 112163071557696) (lf 5973385241) (lf 5973385241)) (node (lf 7852564565) (lf 639585917098639368) (lf 7852564565) (lf 7852564565))))) (node (node (node (node (lf 155659) (lf 16712130803) (lf 7674593206973476683784) (lf 155659)) (node (lf 3959676955) (lf 954870333587488792) (lf 3959676955) (lf 3959676955)) (node (lf 35738356228145) (lf 864774699795087384) (lf 35738356228145) (lf 35738356228145)) (node (lf 778315) (lf 123159127523406) (lf 778315) (lf 778315))) (node (node (lf 9740205143286557491204) (lf 3244301) (lf 8707800029585975410702) (lf 9740205143286557491204)) (node (lf 1368103) (lf 12886237248) (lf 1368103) (lf 1368103)) (node (lf 114912455598217) (lf 954865381221548060) (lf 114912455598217) (lf 114912455598217)) (node (lf 106994141370981130044981282) (lf 864793391492759610) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9961593089371192508422) (lf 3350935) (lf 1062963872007028816) (lf 9961593089371192508422)) (node (lf 8929061901273685835922) (lf 131954482593904) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 100949364644899552838074382) (lf 7822230222052832739358) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 136904835915977) (lf 1071979315988381704) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 83418980840616371454885892) (lf 3162479) (lf 8707800059272789360708) (lf 83418980840616371454885892)) (node (lf 66524279119897) (lf 954846689523630104) (lf 66524279119897) (lf 66524279119897)) (node (lf 1990867) (lf 102266125140026) (lf 1990867) (lf 1990867)) (node (lf 1974385) (lf 1004410480452206634) (lf 1974385) (lf 1974385)))) (node (node (node (lf 1597587) (lf 16712130793) (lf 7674701293364533772296) (lf 1597587)) (node (lf 10551960982613777399822) (lf 105564055535644) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 55531042054213) (lf 819741997224149020) (lf 55531042054213) (lf 55531042054213)) (node (lf 1728715) (lf 7822239241346715402292) (lf 1728715) (lf 1728715))) (node (node (lf 110511187435657) (lf 3490073) (lf 9002776801278559600660) (lf 110511187435657)) (node (lf 15570616456) (lf 1335422) (lf 15570616456) (lf 15570616456)) (node (lf 13893214411) (lf 1080973869248479260) (lf 13893214411) (lf 13893214411)) (node (lf 1876069) (lf 918839885556187200) (lf 1876069) (lf 1876069))) (node (node (lf 26939175854093) (lf 3375437) (lf 7674701308757696561188) (lf 26939175854093)) (node (lf 3557072917) (lf 8264852992934283558928) (lf 3557072917) (lf 3557072917)) (node (lf 44535523155985) (lf 8855274911780210950174) (lf 44535523155985) (lf 44535523155985)) (node (lf 7449960523) (lf 122605076348942) (lf 7449960523) (lf 7449960523))) (node (node (lf 2080579607) (lf 3375481) (lf 2080579607) (lf 2080579607)) (node (lf 138001528610995) (lf 837764098891923480) (lf 138001528610995) (lf 138001528610995)) (node (lf 974937) (lf 109963242962996) (lf 974937) (lf 974937)) (node (lf 132507192107217) (lf 130856849883184) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 13221568645) (lf 14093884496544902529118) (lf 801728703997820940) (lf 13221568645)) (node (lf 106113677910161) (lf 819744752982736926) (lf 106113677910161) (lf 106113677910161)) (node (lf 8412670170696942895236) (lf 12482723868) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6241755165) (lf 864790092957876276) (lf 6241755165) (lf 6241755165))) (node (node (lf 10403045515) (lf 3309861) (lf 936838893184614436) (lf 10403045515)) (node (lf 130303739125901) (lf 1008913531129298998) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344827885064449117683724) (lf 1080987063388209180) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906676901) (lf 954873080621727816) (lf 15906676901) (lf 15906676901))) (node (node (lf 88520417992841) (lf 3539285) (lf 127550328602672) (lf 88520417992841)) (node (lf 34638441930791) (lf 136349106503696) (lf 34638441930791) (lf 34638441930791)) (node (lf 62128917192721) (lf 954849990877544478) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584194637) (lf 1044957719029415956) (lf 7584194637) (lf 7584194637))) (node (node (lf 12282159239) (lf 3473791) (lf 12282159239) (lf 12282159239)) (node (lf 483357) (lf 131951596797976) (lf 483357) (lf 483357)) (node (lf 1728663) (lf 136351656640566) (lf 1728663) (lf 1728663)) (node (lf 16443662515) (lf 1071979320820219984) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 10134560903) (lf 3187075) (lf 747685508603494414) (lf 10134560903)) (node (lf 1351843) (lf 116561320181844) (lf 1351843) (lf 1351843)) (node (lf 57729796874311) (lf 954862082686615580) (lf 57729796874311) (lf 57729796874311)) (node (lf 12986944728738600517712) (lf 8855301946572114755638) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 112711552835723) (lf 3195187) (lf 97867272749106) (lf 112711552835723)) (node (lf 92487031319406406334308386) (lf 954870336271843392) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 130306960629901) (lf 100066161770526) (lf 130306960629901) (lf 130306960629901)) (node (lf 15638257831) (lf 1004379691844468744) (lf 15638257831) (lf 15638257831))) (node (node (lf 3422740499) (lf 3162467) (lf 1071954575231483954) (lf 3422740499)) (node (lf 105015642742935) (lf 8855337954478412857360) (lf 105015642742935) (lf 105015642742935)) (node (lf 132505178579089) (lf 864790096044884020) (lf 132505178579089) (lf 132505178579089)) (node (lf 69826572574823) (lf 122606552743972) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 119307817394325) (lf 107212584484888) (lf 119307817394325) (lf 119307817394325)) (node (lf 69823216672799) (lf 819738703521300504) (lf 69823216672799) (lf 69823216672799)) (node (lf 8120901705) (lf 131954281152576) (lf 8120901705) (lf 8120901705)) (node (lf 134706483601589) (lf 7674512142180183867400) (lf 134706483601589) (lf 134706483601589))))) (node (node (node (node (lf 1138821) (lf 16577781943) (lf 855758700152225800) (lf 1138821)) (node (lf 12550627475) (lf 107212987154460) (lf 12550627475) (lf 12550627475)) (node (lf 12953567392) (lf 8265042148516679974936) (lf 12953567392) (lf 12953567392)) (node (lf 1007691) (lf 123159530176596) (lf 1007691) (lf 1007691))) (node (node (lf 9731907719) (lf 3375377) (lf 738678309751390228) (lf 9731907719)) (node (lf 12282290311) (lf 13423370312) (lf 12282290311) (lf 12282290311)) (node (lf 8560262142083443769540) (lf 102263037575196) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1876163) (lf 9150512904345811009594) (lf 1876163) (lf 1876163))) (node (node (lf 113809185431687) (lf 3227973) (lf 1071984265401319528) (lf 113809185431687)) (node (lf 31339638579221) (lf 711647907975233552) (lf 31339638579221) (lf 31339638579221)) (node (lf 113813078204559) (lf 810734802801426462) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175145189) (lf 1004392886252634124) (lf 16175145189) (lf 16175145189))) (node (node (lf 117110136283283) (lf 3375473) (lf 8781713142954398154832) (lf 117110136283283)) (node (lf 11511308769138242404376) (lf 83571339657240) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 102762974726248130400632900) (lf 1117004869317623884) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856913489) (lf 1099000916034355242) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 1409359877) (lf 2056315) (lf 8781587002582412951560) (lf 1409359877)) (node (lf 88521357615247) (lf 113260637044764) (lf 88521357615247) (lf 88521357615247)) (node (lf 97926681115941660810297348) (lf 918821190502694940) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1663131) (lf 819754096684089396) (lf 1663131) (lf 1663131))) (node (node (lf 1138699) (lf 3440925) (lf 801722101290909716) (lf 1138699)) (node (lf 1342130966965346338) (lf 878307492533633076) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 13893197963) (lf 954875276826345500) (lf 13893197963) (lf 13893197963)) (node (lf 7047258149) (lf 9150512907644345892928) (lf 7047258149) (lf 7047258149))) (node (node (lf 44533509398543) (lf 3490125) (lf 91263223595046) (lf 44533509398543)) (node (lf 134702322573477) (lf 837764098355052560) (lf 134702322573477) (lf 134702322573477)) (node (lf 62128917192783) (lf 7527136360068471586846) (lf 62128917192783) (lf 62128917192783)) (node (lf 15906726091) (lf 936826793389326350) (lf 15906726091) (lf 15906726091))) (node (node (lf 3691175955) (lf 3506553) (lf 3691175955) (lf 3691175955)) (node (lf 138001260109995) (lf 1080958478770372632) (lf 138001260109995) (lf 138001260109995)) (node (lf 778263) (lf 123157382692916) (lf 778263) (lf 778263)) (node (lf 16175177961) (lf 122608297689144) (lf 16175177961) (lf 16175177961)))) (node (node (node (lf 11074183301) (lf 115457101795695841518534718) (lf 1062937482385784844) (lf 11074183301)) (node (lf 123705863905425) (lf 878307491057238046) (lf 123705863905425) (lf 123705863905425)) (node (lf 4899528711) (lf 13825064988) (lf 4899528711) (lf 4899528711)) (node (lf 14832804045) (lf 8265096207105371308084) (lf 14832804045) (lf 14832804045))) (node (node (lf 13624500363) (lf 3227943) (lf 93469226172458) (lf 13624500363)) (node (lf 1062944631225090188) (lf 878307492936286266) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130306155323595) (lf 131949851967516) (lf 130306155323595) (lf 130306155323595)) (node (lf 9003074085041038983332) (lf 927853681880711244) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 114908697043081) (lf 3490135) (lf 936853181466918960) (lf 114908697043081)) (node (lf 65424767508519) (lf 7084360451406527102992) (lf 65424767508519) (lf 65424767508519)) (node (lf 114912858316945) (lf 12081004596) (lf 114912858316945) (lf 114912858316945)) (node (lf 132507057873069) (lf 14966587440) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 31337759285257) (lf 107215269134371) (lf 31337759285257) (lf 31337759285257)) (node (lf 434205) (lf 6862999526919656341528) (lf 434205) (lf 434205)) (node (lf 2023623) (lf 112162668904506) (lf 2023623) (lf 2023623)) (node (lf 9224480056519836713138) (lf 1071986468652433516) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 11208351879) (lf 3260675) (lf 855771899660582926) (lf 11208351879)) (node (lf 1315079680977813508) (lf 12080930868) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 57729259970569) (lf 98964502642716) (lf 57729259970569) (lf 57729259970569)) (node (lf 15101305041) (lf 7600959378354602573878) (lf 15101305041) (lf 15101305041))) (node (node (lf 774698310208405636) (lf 3522871) (lf 114359947362360) (lf 774698310208405636)) (node (lf 100617462112403) (lf 954873085252239432) (lf 100617462112403) (lf 100617462112403)) (node (lf 8707854109071898132620) (lf 112160789856286) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16577781927) (lf 1004392885984198664) (lf 16577781927) (lf 16577781927))) (node (node (lf 12013707411) (lf 3309923) (lf 882809985133166648) (lf 12013707411)) (node (lf 1107989974220161174) (lf 9150539902853831098384) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 132506252353681) (lf 1080962878159061044) (lf 132506252353681) (lf 132506252353681)) (node (lf 13503584177088541573222) (lf 1004410480049553444) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 7969714099905612644488) (lf 107213927677976) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 106115691405495) (lf 7822257240352062128152) (lf 106115691405495) (lf 106115691405495)) (node (lf 14564368585) (lf 116561655005256) (lf 14564368585) (lf 14564368585)) (node (lf 134705544077493) (lf 765699906710355976) (lf 134705544077493) (lf 134705544077493))))) (node (node (node (node (lf 1138823) (lf 66528306077753) (lf 801715504221143048) (lf 1138823)) (node (lf 1946378253) (lf 548892) (lf 1946378253) (lf 1946378253)) (node (lf 614467) (lf 8265096191712208519192) (lf 614467) (lf 614467)) (node (lf 1827037) (lf 131956428636256) (lf 1827037) (lf 1827037))) (node (node (lf 13490004103) (lf 3391763) (lf 1071944682177413140) (lf 13490004103)) (node (lf 1035927981061849222) (lf 13826023502) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8560262142083443769480) (lf 954868679756480540) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1892547) (lf 9150666026733141884986) (lf 1892547) (lf 1892547))) (node (node (lf 711647915559436422) (lf 3342663) (lf 1099009161700474990) (lf 711647915559436422)) (node (lf 7852171315) (lf 864770297587531792) (lf 7852171315) (lf 7852171315)) (node (lf 8191291231262545068174) (lf 9150404802561591132190) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 136905372803273) (lf 1004410478438940684) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 117110136283269) (lf 3482023) (lf 117110136283269) (lf 117110136283269)) (node (lf 4228341803) (lf 7379409281792660979736) (lf 4228341803) (lf 4228341803)) (node (lf 134705007206549) (lf 1117015864433901664) (lf 134705007206549) (lf 134705007206549)) (node (lf 62129722695729) (lf 116011630624816) (lf 62129722695729) (lf 62129722695729)))) (node (node (node (lf 2483134469) (lf 16846315707) (lf 639588116658765836) (lf 2483134469)) (node (lf 8191075032088930599054) (lf 131954482479132) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 112713432342661) (lf 1080950779503951900) (lf 112713432342661) (lf 112713432342661)) (node (lf 6510321749) (lf 9150422829054728552500) (lf 6510321749) (lf 6510321749))) (node (node (lf 2885804043) (lf 3440927) (lf 1098959680723943444) (lf 2885804043)) (node (lf 129204227498123) (lf 107214464335924) (lf 129204227498123) (lf 129204227498123)) (node (lf 59928551710789) (lf 954876376337989660) (lf 59928551710789) (lf 59928551710789)) (node (lf 7852564517) (lf 7600977402648716738632) (lf 7852564517) (lf 7852564517))) (node (node (lf 44533509398537) (lf 3457359) (lf 9002812842170206535722) (lf 44533509398537)) (node (lf 134152566751396) (lf 94567664697360) (lf 134152566751396) (lf 134152566751396)) (node (lf 62127843418185) (lf 7822320294045380313118) (lf 62127843418185) (lf 62127843418185)) (node (lf 16040943787) (lf 1071972719321268238) (lf 16040943787) (lf 16040943787))) (node (node (lf 10268893331) (lf 3391869) (lf 10268893331) (lf 10268893331)) (node (lf 1126004372998013082) (lf 100065759117336) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 103367511432038938879508502) (lf 102266795671606) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1085498367919587536) (lf 122609505796152) (lf 1085498367919587536) (lf 1085498367919587536)))) (node (node (node (lf 1105927) (lf 16175079617) (lf 76969572433932) (lf 1105927)) (node (lf 1008894837821472912) (lf 1080971123556745246) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 13490512007) (lf 16643981340) (lf 13490512007) (lf 13490512007)) (node (lf 778319) (lf 1080962875072053300) (lf 778319) (lf 778319))) (node (node (lf 15944059559941) (lf 3244331) (lf 10737877040) (lf 15944059559941)) (node (lf 62126769446929) (lf 1080966172666970147) (lf 62126769446929) (lf 62126769446929)) (node (lf 130305886871693) (lf 819749700785061918) (lf 130305886871693) (lf 130305886871693)) (node (lf 7047274535) (lf 8855446074954330406990) (lf 7047274535) (lf 7047274535))) (node (node (lf 7674566190327676371080) (lf 3318163) (lf 1044942872669356080) (lf 7674566190327676371080)) (node (lf 93696104730989123407855638) (lf 7084369458605781860368) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 132506252353743) (lf 13423181896) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507057627309) (lf 122608701145156) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10330573028832560988180) (lf 878301992559493136) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 35738356244511) (lf 9150395792063801491480) (lf 35738356244511) (lf 35738356244511)) (node (lf 1777753) (lf 131953878499386) (lf 1777753) (lf 1777753)) (node (lf 8121131109) (lf 630578717843881992) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 7305658333200028598407) (lf 3449251) (lf 1062937482520002574) (lf 7305658333200028598407)) (node (lf 12148121765) (lf 12215148598) (lf 12148121765) (lf 12148121765)) (node (lf 99135754527527676485877768) (lf 918834384642424860) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15101206689) (lf 7822347328837284118582) (lf 15101206689) (lf 15101206689))) (node (node (lf 918828891447050372) (lf 3277113) (lf 134151156957240) (lf 918828891447050372)) (node (lf 133602810945683) (lf 1008918479804039244) (lf 133602810945683) (lf 133602810945683)) (node (lf 61028331806735) (lf 131951999451166) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129454227529) (lf 122604673761288) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1220629) (lf 3228009) (lf 1071971067906097208) (lf 1220629)) (node (lf 35737953558581) (lf 10200776728) (lf 35737953558581) (lf 35737953558581)) (node (lf 8855446076609906966672) (lf 1008906383632629814) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 132507192090831) (lf 1071979317867429924) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 972865490711117960) (lf 13087473688) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 105565935583414) (lf 837753102030815256) (lf 105565935583414) (lf 105565935583414)) (node (lf 16711950553) (lf 13422805064) (lf 16711950553) (lf 16711950553)) (node (lf 1103514964915290292) (lf 882793497022201864) (lf 1103514964915290292) (lf 1103514964915290292)))))) (node (node (node (node (node (lf 90119) (lf 8523800691) (lf 1098966279136378888) (lf 90119)) (node (lf 3959660571) (lf 878307490654584856) (lf 3959660571) (lf 3959660571)) (node (lf 1581121) (lf 8265006119719660945432) (lf 1581121) (lf 1581121)) (node (lf 761931) (lf 136353133035596) (lf 761931) (lf 761931))) (node (node (lf 40133852274697) (lf 3293449) (lf 855761998687174670) (lf 40133852274697)) (node (lf 99517413499013) (lf 12482797626) (lf 99517413499013) (lf 99517413499013)) (node (lf 128106595147913) (lf 100064014286876) (lf 128106595147913) (lf 128106595147913)) (node (lf 876647) (lf 1008906380545622070) (lf 876647) (lf 876647))) (node (node (lf 43432789811215) (lf 3211583) (lf 1062957274937262148) (lf 43432789811215)) (node (lf 8929061901273753084066) (lf 116561319805012) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 100948774286038799349235726) (lf 7084360459103108497438) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13282196226605860028488) (lf 1004417075240370184) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 46731190509573) (lf 3244397) (lf 8560226103384309628990) (lf 46731190509573)) (node (lf 66524279136281) (lf 900803493189877784) (lf 66524279136281) (lf 66524279136281)) (node (lf 679955) (lf 1008908582655885370) (lf 679955) (lf 679955)) (node (lf 131957436268750) (lf 1071979318001647654) (lf 131957436268750) (lf 131957436268750)))) (node (node (node (lf 1335435) (lf 13872496542763149099064) (lf 936823494652919816) (lf 1335435)) (node (lf 34636696838159) (lf 107214597963804) (lf 34636696838159) (lf 34636696838159)) (node (lf 46734412161093) (lf 94568603435036) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827019) (lf 16644030584) (lf 1827019) (lf 1827019))) (node (node (lf 110511187370117) (lf 3375385) (lf 9002749779680795328532) (lf 110511187370117)) (node (lf 11141415048) (lf 16643981347) (lf 11141415048) (lf 11141415048)) (node (lf 7181295691) (lf 918844280247222300) (lf 7181295691) (lf 7181295691)) (node (lf 1990851) (lf 9150485886046581620800) (lf 1990851) (lf 1990851))) (node (node (lf 927828394254614662) (lf 3539273) (lf 936838887815708708) (lf 927828394254614662)) (node (lf 31339638464533) (lf 86871082516496) (lf 31339638464533) (lf 31339638464533)) (node (lf 44535523156041) (lf 7600896314765679738910) (lf 44535523156041) (lf 44535523156041)) (node (lf 1925227) (lf 122606285078542) (lf 1925227) (lf 1925227))) (node (node (lf 954862087250813060) (lf 3424627) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 67624193450027) (lf 11543969816) (lf 67624193450027) (lf 67624193450027)) (node (lf 9002984002601856041108) (lf 100067638165556) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13577312604388730732592) (lf 127558314950704) (lf 13577312604388730732592) (lf 13577312604388730732592)))) (node (node (node (lf 9463472261) (lf 958573) (lf 747685508469276684) (lf 9463472261)) (node (lf 88521357598865) (lf 10603749406) (lf 88521357598865) (lf 88521357598865)) (node (lf 8412670172896167502018) (lf 11543756828) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 761941) (lf 7822284277342989189172) (lf 761941) (lf 761941))) (node (node (lf 10403029131) (lf 3195173) (lf 9003056024455457079316) (lf 10403029131)) (node (lf 1053944578863022218) (lf 900827140072210486) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 59928551661581) (lf 1080980466318344220) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638241445) (lf 8855365006862502707272) (lf 15638241445) (lf 15638241445))) (node (node (lf 79724190736521) (lf 3424597) (lf 936846584397054000) (lf 79724190736521)) (node (lf 34638441930803) (lf 113259361976336) (lf 34638441930803) (lf 34638441930803)) (node (lf 62128917192777) (lf 7822347315643144585246) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584194667) (lf 122605479002132) (lf 7584194667) (lf 7584194667))) (node (node (lf 12282159251) (lf 3383707) (lf 12282159251) (lf 12282159251)) (node (lf 532539) (lf 113259898847256) (lf 532539) (lf 532539)) (node (lf 1777815) (lf 116560447045686) (lf 1777815) (lf 1777815)) (node (lf 111830139851395719213236274) (lf 1062972120760156228) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 4764852231) (lf 136355549806784) (lf 7674701295563557027852) (lf 4764852231)) (node (lf 319523) (lf 107214598930486) (lf 319523) (lf 319523)) (node (lf 44535120453701) (lf 900818886352863260) (lf 44535120453701) (lf 44535120453701)) (node (lf 1826975) (lf 837769594705231926) (lf 1826975) (lf 1826975))) (node (node (lf 9887797112474035109892) (lf 3309873) (lf 129753110380592) (lf 9887797112474035109892)) (node (lf 1466419) (lf 107214866989114) (lf 1466419) (lf 1466419)) (node (lf 130306960629957) (lf 1116987276192055326) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040927463) (lf 1117015861346893920) (lf 16040927463) (lf 16040927463))) (node (node (lf 1204243) (lf 3490145) (lf 1062977062656868400) (lf 1204243)) (node (lf 135802505322675) (lf 864770301748576272) (lf 135802505322675) (lf 135802505322675)) (node (lf 114912724066449) (lf 16107536496) (lf 114912724066449) (lf 114912724066449)) (node (lf 1080994217999302828) (lf 134151156957267) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 84122774184073) (lf 1080971122617221136) (lf 84122774184073) (lf 84122774184073)) (node (lf 34638576148511) (lf 8264961083723387158552) (lf 34638576148511) (lf 34638576148511)) (node (lf 6510288969) (lf 113262583201856) (lf 6510288969) (lf 6510288969)) (node (lf 7852433461) (lf 639585917635510280) (lf 7852433461) (lf 7852433461))))) (node (node (node (node (lf 548875) (lf 16712130791) (lf 765686707202113544) (lf 548875)) (node (lf 10671579283) (lf 1008913529116033048) (lf 10671579283) (lf 10671579283)) (node (lf 4362543153) (lf 7527172385566955733016) (lf 4362543153) (lf 4362543153)) (node (lf 680011) (lf 131955220676686) (lf 680011) (lf 680011))) (node (node (lf 9740205143287027277830) (lf 3293453) (lf 8781587005880947834894) (lf 9740205143287027277830)) (node (lf 1324087979878400006) (lf 12885450816) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 128107668906181) (lf 1008908577555300380) (lf 128107668906181) (lf 128107668906181)) (node (lf 1892581) (lf 9150503897146556252218) (lf 1892581) (lf 1892581))) (node (node (lf 87420906365067) (lf 3375425) (lf 1071971071261786192) (lf 87420906365067)) (node (lf 1482805) (lf 684626310076760080) (lf 1482805) (lf 1482805)) (node (lf 114912858300559) (lf 8264952079822667284510) (lf 114912858300559) (lf 114912858300559)) (node (lf 16712016103) (lf 1099000913752653832) (lf 16712016103) (lf 16712016103))) (node (node (lf 83418980840616371656237060) (lf 3211631) (lf 8707908152260916215888) (lf 83418980840616371656237060)) (node (lf 66524816023577) (lf 1008889885857382424) (lf 66524816023577) (lf 66524816023577)) (node (lf 1728659) (lf 105564660023360) (lf 1728659) (lf 1728659)) (node (lf 62129856946281) (lf 1004417077522071594) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 7158066364012550996100) (lf 16712114409) (lf 7674728314962298044424) (lf 7158066364012550996100)) (node (lf 10551960982613777367054) (lf 107215269134364) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 46734143692805) (lf 837756396002066460) (lf 46734143692805) (lf 46734143692805)) (node (lf 2056403) (lf 8264961099116549947444) (lf 2056403) (lf 2056403))) (node (node (lf 13490069641) (lf 3522841) (lf 801722100888240148) (lf 13490069641)) (node (lf 15570600072) (lf 1597566) (lf 15570600072) (lf 15570600072)) (node (lf 15772262603) (lf 1117002666804314140) (lf 15772262603) (lf 15772262603)) (node (lf 7315726437) (lf 7822347334334842257472) (lf 7315726437) (lf 7315726437))) (node (node (lf 44531361898509) (lf 3391821) (lf 8781505953182282924068) (lf 44531361898509)) (node (lf 7852171301) (lf 711647914417700880) (lf 7852171301) (lf 7852171301)) (node (lf 53331750412361) (lf 9150422816960100646942) (lf 53331750412361) (lf 53331750412361)) (node (lf 7449960491) (lf 122605076414478) (lf 7449960491) (lf 7449960491))) (node (node (lf 1677910023) (lf 3408249) (lf 1677910023) (lf 1677910023)) (node (lf 105015911211163) (lf 918828892184739864) (lf 105015911211163) (lf 105015911211163)) (node (lf 729111) (lf 112162266251316) (lf 729111) (lf 729111)) (node (lf 16175194345) (lf 134155384815664) (lf 16175194345) (lf 16175194345)))) (node (node (node (lf 10000375941) (lf 14093884496544902398014) (lf 87970325921804) (lf 10000375941)) (node (lf 123705863954577) (lf 878301993499017246) (lf 123705863954577) (lf 123705863954577)) (node (lf 8412670172895966150788) (lf 12885426204) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 761885) (lf 7822320306140008218676) (lf 761885) (lf 761885))) (node (node (lf 11476787339) (lf 3326245) (lf 1098968479770247204) (lf 11476787339)) (node (lf 130303739076749) (lf 1080971125167358006) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114947084) (lf 1117015860944044060) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16443547845) (lf 1117002667207360584) (lf 16443547845) (lf 16443547845))) (node (node (lf 114908697059465) (lf 3359063) (lf 129749620293680) (lf 114908697059465)) (node (lf 34638441930775) (lf 9664708624) (lf 34638441930775) (lf 34638441930775)) (node (lf 114912858317001) (lf 9150593953745941037086) (lf 114912858317001) (lf 114912858317001)) (node (lf 7315693645) (lf 1062972117538930708) (lf 7315693645) (lf 7315693645))) (node (node (lf 6715326495144419672198) (lf 3506559) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4362510365) (lf 136349643374616) (lf 4362510365) (lf 4362510365)) (node (lf 1827015) (lf 12214845494) (lf 1827015) (lf 1827015)) (node (lf 16846348531) (lf 1062977070374420584) (lf 16846348531) (lf 16846348531)))) (node (node (node (lf 11208302727) (lf 3219847) (lf 87970460073998) (lf 11208302727)) (node (lf 1368227) (lf 136350985551907) (lf 1368227) (lf 1368227)) (node (lf 57729259986953) (lf 1008905279020367900) (lf 57729259986953) (lf 57729259986953)) (node (lf 1585320401457348696) (lf 9150449851752004452406) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 95117487743109) (lf 3227955) (lf 936846589766008882) (lf 95117487743109)) (node (lf 92487031301390908245950482) (lf 1080971125838446656) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8707854109071898132676) (lf 102265185058846) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16577847527) (lf 1004380791356112904) (lf 16577847527) (lf 16577847527))) (node (node (lf 82814444134824463330082835) (lf 3195235) (lf 1098976173398360114) (lf 82814444134824463330082835)) (node (lf 135802505322663) (lf 7600977371862391160848) (lf 135802505322663) (lf 135802505322663)) (node (lf 132506252353737) (lf 918833291573428276) (lf 132506252353737) (lf 132506252353737)) (node (lf 69826572574799) (lf 950357388916310052) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 119307280490633) (lf 878288798956634136) (lf 119307280490633) (lf 119307280490633)) (node (lf 11732417495893935570974) (lf 7084387477402337886232) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 5973286937) (lf 136352327729216) (lf 5973286937) (lf 5973286937)) (node (lf 136905641205973) (lf 8781316786604770230280) (lf 136905641205973) (lf 136905641205973))))) (node (node (node (node (lf 1204357) (lf 1117028513516142774) (lf 882780298319101960) (lf 1204357)) (node (lf 12550627467) (lf 13087637532) (lf 12550627467) (lf 12550627467)) (node (lf 1597507) (lf 900803496814116888) (lf 1597507) (lf 1597507)) (node (lf 614427) (lf 131955623329876) (lf 614427) (lf 614427))) (node (node (lf 110510650499207) (lf 3457297) (lf 87970862792724) (lf 110510650499207)) (node (lf 15503646887) (lf 13691543628) (lf 15503646887) (lf 15503646887)) (node (lf 7969930299079227113608) (lf 900825483422728220) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1876131) (lf 927843786276061242) (lf 1876131) (lf 1876131))) (node (node (lf 113810124972175) (lf 3293509) (lf 1099005863165591656) (lf 113810124972175)) (node (lf 64325255864371) (lf 9663905808) (lf 64325255864371) (lf 64325255864371)) (node (lf 131405532717199) (lf 6863008537417445982238) (lf 131405532717199) (lf 131405532717199)) (node (lf 136904835899593) (lf 1004393985764278284) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 99516071190661) (lf 3408241) (lf 9003074071839315427408) (lf 99516071190661)) (node (lf 11511308769138242387992) (lf 774706007527112728) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 102762089264516544363790356) (lf 112161729790028) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856913457) (lf 122607492284464) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 2483101701) (lf 1040507) (lf 9002947931467330224136) (lf 2483101701)) (node (lf 105014166282395) (lf 116559171977244) (lf 105014166282395) (lf 105014166282395)) (node (lf 97926681115943859833552900) (lf 927828389891653660) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 2056347) (lf 7084387492795500675124) (lf 2056347) (lf 2056347))) (node (node (lf 1006739467) (lf 3522845) (lf 7010564470111323176980) (lf 1006739467)) (node (lf 1342130965958639626) (lf 918841538447507508) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 15772246155) (lf 1008918473160097820) (lf 15772246155) (lf 15772246155)) (node (lf 7315693637) (lf 927847084810944576) (lf 7315693637) (lf 7315693637))) (node (node (lf 26939175837705) (lf 3359055) (lf 1071947978161717286) (lf 26939175837705)) (node (lf 134702322573461) (lf 900814493138354192) (lf 134702322573461) (lf 134702322573461)) (node (lf 53331750412305) (lf 7822284265248361283614) (lf 53331750412305) (lf 53331750412305)) (node (lf 15906726059) (lf 1004417075643023374) (lf 15906726059) (lf 15906726059))) (node (node (lf 2080563207) (lf 3187075) (lf 2080563207) (lf 2080563207)) (node (lf 855786745484361882) (lf 1116987275789402136) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 974919) (lf 131953475846196) (lf 974919) (lf 974919)) (node (lf 132507057856721) (lf 122608700391480) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 13221666949) (lf 16712081633) (lf 1071944681640542220) (lf 13221666949)) (node (lf 123708011454617) (lf 900827138461597726) (lf 123708011454617) (lf 123708011454617)) (node (lf 98531217785703672605851654) (lf 14227767324) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123160135106764) (lf 9150539922645040398388) (lf 123160135106764) (lf 123160135106764))) (node (node (lf 7453250302387237781643) (lf 3326247) (lf 936842191719497770) (lf 7453250302387237781643)) (node (lf 129753983303820) (lf 954865381221548067) (lf 129753983303820) (lf 129753983303820)) (node (lf 114912724082829) (lf 136347898544156) (lf 114912724082829) (lf 114912724082829)) (node (lf 1892455) (lf 1008918475173527628) (lf 1892455) (lf 1892455))) (node (node (lf 114909770817677) (lf 3359067) (lf 1044939574134423600) (lf 114909770817677)) (node (lf 34638307680295) (lf 9150395787665754980368) (lf 34638307680295) (lf 34638307680295)) (node (lf 123709085573321) (lf 12215222326) (lf 123709085573321) (lf 123709085573321)) (node (lf 130307900154029) (lf 122607493185586) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 48932092846101) (lf 878285499884830736) (lf 48932092846101) (lf 48932092846101)) (node (lf 1423172670513905692) (lf 7084360455804573614104) (lf 1423172670513905692) (lf 1423172670513905692)) (node (lf 1630359) (lf 113262180548666) (lf 1630359) (lf 1630359)) (node (lf 2007157) (lf 1099008066416705644) (lf 2007157) (lf 2007157)))) (node (node (node (lf 13355835527) (lf 3293443) (lf 882793497424855054) (lf 13355835527)) (node (lf 1315106070263537698) (lf 12080144436) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 57729796874249) (lf 837769590141796380) (lf 57729796874249) (lf 57729796874249)) (node (lf 15101304993) (lf 7822320307239519846454) (lf 15101304993) (lf 15101304993))) (node (node (lf 918813498284261508) (lf 3178809) (lf 127554087092280) (lf 918813498284261508)) (node (lf 133602945179827) (lf 1080973874818842696) (lf 133602945179827) (lf 133602945179827)) (node (lf 8707854107422429315212) (lf 113260301500446) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15503777959) (lf 1004393985495842824) (lf 15503777959) (lf 15503777959))) (node (node (lf 12013723795) (lf 3342691) (lf 936853181466918968) (lf 12013723795)) (node (lf 1107986125593821334) (lf 1008885489824694288) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8855446076609906966728) (lf 1116991675178090548) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 13503521126143666995278) (lf 1004417077119418404) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 972865490711134356) (lf 10200834072) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 106115691405471) (lf 8264979098121896673304) (lf 106115691405471) (lf 106115691405471)) (node (lf 16711885013) (lf 123158724870216) (lf 16711885013) (lf 16711885013)) (node (lf 1117027414004498644) (lf 87970057420808) (lf 1117027414004498644) (lf 1117027414004498644))))) (node (node (node (node (lf 1204359) (lf 13872496543863466164312) (lf 7674647250169005228040) (lf 1204359)) (node (lf 1946329101) (lf 1597468) (lf 1946329101) (lf 1946329101)) (node (lf 1614019) (lf 9150539907251877609496) (lf 1614019) (lf 1614019)) (node (lf 1810643) (lf 136354475212896) (lf 1810643) (lf 1810643))) (node (node (lf 84122371432581) (lf 3178773) (lf 1098966279941685268) (lf 84122371432581)) (node (lf 11208532105) (lf 14228676692) (lf 11208532105) (lf 11208532105)) (node (lf 8560262142083443753096) (lf 1008911876090232860) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1892515) (lf 1080966173606936634) (lf 1892515) (lf 1892515))) (node (node (lf 7600770206283894702214) (lf 3375433) (lf 936838887815643172) (lf 7600770206283894702214)) (node (lf 64324987412501) (lf 900799095143366672) (lf 64324987412501) (lf 64324987412501)) (node (lf 8781650092566125297806) (lf 819742002056183838) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16712081641) (lf 1004417075508805644) (lf 16712081641) (lf 16712081641))) (node (node (lf 810731505810817156) (lf 3506545) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3959840811) (lf 7822131139562495524888) (lf 3959840811) (lf 3959840811)) (node (lf 134704470204565) (lf 123156846067808) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129722499121) (lf 122608700391472) (lf 62129722499121) (lf 62129722499121)))) (node (node (node (lf 4630618117) (lf 16846250171) (lf 7674485122781442850828) (lf 4630618117)) (node (lf 8191210140627843104918) (lf 10939777052) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 117111478853765) (lf 1116979577059786780) (lf 117111478853765) (lf 117111478853765)) (node (lf 6510321741) (lf 837768495193604148) (lf 6510321741) (lf 6510321741))) (node (node (lf 5033287691) (lf 3473695) (lf 9002893894868871446548) (lf 5033287691)) (node (lf 129205167022219) (lf 878304194132918326) (lf 129205167022219) (lf 129205167022219)) (node (lf 42336231399437) (lf 1008919572671741980) (lf 42336231399437) (lf 42336231399437)) (node (lf 6778560549) (lf 8855355999663247949896) (lf 6778560549) (lf 6778560549))) (node (node (lf 10035389073414974177288) (lf 3490127) (lf 936842186350592042) (lf 10035389073414974177288)) (node (lf 134152566751380) (lf 98965710602256) (lf 134152566751380) (lf 134152566751380)) (node (lf 44535388905489) (lf 8265042151815214858270) (lf 44535388905489) (lf 44535388905489)) (node (lf 16846250155) (lf 1071979316391034894) (lf 16846250155) (lf 16846250155))) (node (node (lf 10671562903) (lf 3416479) (lf 10671562903) (lf 10671562903)) (node (lf 1126002723126591642) (lf 102264782405656) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1777875) (lf 105565330604086) (lf 1777875) (lf 1777875)) (node (lf 1990771) (lf 127550328823864) (lf 1990771) (lf 1990771)))) (node (node (node (lf 1006706695) (lf 16644964576) (lf 855760899175481356) (lf 1006706695)) (node (lf 1008911880453079192) (lf 107212987940894) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 15503843527) (lf 1032220) (lf 15503843527) (lf 15503843527)) (node (lf 1040479) (lf 1116991672091082804) (lf 1040479) (lf 1040479))) (node (node (lf 42333143965709) (lf 3309867) (lf 104464342564912) (lf 42333143965709)) (node (lf 167130062790672) (lf 1080966172667043898) (lf 167130062790672) (lf 167130062790672)) (node (lf 130306155323589) (lf 837764099294576670) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449927751) (lf 1008919574685155406) (lf 7449927751) (lf 7449927751))) (node (node (lf 936828446616682632) (lf 3375457) (lf 1044949469739221040) (lf 936828446616682632)) (node (lf 93696104703966975552176150) (lf 8264961079325340647440) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 123709085573265) (lf 13691617356) (lf 123709085573265) (lf 123709085573265)) (node (lf 130307497500845) (lf 127558315409512) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 84628054252196339615170568) (lf 837748699420712976) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 69823350956091) (lf 810731504266543128) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510288981) (lf 136351925076026) (lf 6510288981) (lf 6510288981)) (node (lf 8121131093) (lf 630578718380752904) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 1122313) (lf 3514795) (lf 1071944681774759950) (lf 1122313)) (node (lf 11611185285) (lf 12214362166) (lf 11611185285) (lf 11611185285)) (node (lf 99135754527527676485861384) (lf 927841584031383580) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 8302034753247350751392) (lf 8265096208204882935862) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 918828891648401540) (lf 3178813) (lf 936853186835775550) (lf 918828891648401540)) (node (lf 102816619585683) (lf 1080976073842098252) (lf 102816619585683) (lf 102816619585683)) (node (lf 43435743043599) (lf 136350046027806) (lf 43435743043599) (lf 43435743043599)) (node (lf 66528037642313) (lf 1004407179635572744) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 46731190509587) (lf 3309929) (lf 1062977062656868408) (lf 46731190509587)) (node (lf 31339772813337) (lf 810731499300290584) (lf 31339772813337) (lf 31339772813337)) (node (lf 8855446076609906933904) (lf 1080963977670688822) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 132507192058063) (lf 122606686961702) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1269787) (lf 878300893584719896) (lf 1269787) (lf 1269787)) (node (lf 864796144299327646) (lf 7379562404179991855128) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15101272217) (lf 113263388508236) (lf 15101272217) (lf 15101272217)) (node (lf 1117027413064843444) (lf 936836692550746120) (lf 1117027413064843444) (lf 1117027413064843444)))))))
set_option maxRecDepth 524288 in
private def p41266 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x166c80c921f24b703240678fe124af057c7f4812d1661487e55b886d11a2487c81387370e7a40d43de82a1201a099c1a686e105212ade80c88e1156e1e341704ab791c22adc80c80c9019e3f847f4922d825a0b7a55bc8e120322adc90f873d234e0b8290fc59b24ad2ade55b82850b36487a55bd2590b370e5480c82c904fa3f842cd80cf24b5166e80c82c91fc209f41ca925b20320b2c819922d201a0a84818879d072a0b2413e8ab7204e103c13f828104da3c0c783925f00ea1bcc39e8789053a166c355830124d12ade7f09033083e40bc27984c7156d49a6353883d005e499610a83ba8b3701d4379829d0f121cf41d483b1075e0fd41b6836f07f62ad408e81270d5600bc0b285190faa05ec2ed859b03da069a916d027059609f4140826d051a0ab491692650f11499e37387af0f0549968138281059609f414682ad245a1cf43739019081e0e541368a791b561aac932901f0692369c1fa881306e549961d48301205a0d346d3526384ce0d24176522d84ce40642079033072a40d48d386e105c236dc470871f10da23441488847069240dc916901ea4c31b343b1525f8f7a36da92ecfe1072a406492dcfe902be04b459f5259872a355292bc26d0589495636c87970e012dce3b1878d0f561ed481a9031103a2dca929c73f0c71494620f844f89d6113a927c4e709b218e2475c9b711d549360f08881910222ba925c63309e948f67f080b90d9a40dc1ca901902fa087c01d88ff01c2039c1ce8129025a12ec8168fff1fd248f43da8760a47b3f847f6803b043e0e54351923d0b22164c227902ea47b08ec209818f03a2096a91ac41f089d48ae03d85daa41b26e4471498b8a32176a1cac395246921ee43d898a872b0e540ba922b1fd90e569068395073248f2919c9b711a14836187826d04d209ac808901f204e48341408323064a3fb481b817524221f3415c82bb07520ed41d99232a41b409c187826d24563fb402a828b0da248321cac395246b407c188902691ab21cc46a49778d1a21ec4bb459b8b36167c2ed84990de3108403b85190de2118a1cac30f04da48ac7f68055072a0a2c3689234a47f1cac15a4395872a409a91bc78d0f050e569158fed061e09b41ca919f0f9a48321cad23f246e4044140922b1fda05d402a830f20320d14180922911b221b447b8325081e40dc3fc8819072a07440cf52498ec2491e39987350c71491640c8860a487238c170878d0f3a1e5c819903524831cc43c1523fa4563fb40ba923d861e09b491e5237a4563fb40ba830f04da48dc91ed211246948de14083a9076a0ecc15c82bb246e1f3491a523b85c248e646889b711c148de1879233246b40dc1929026a46709b48cf817500aa3c0c7839231084618e42ce81a4a4631aac017829b0d5600bc40a922f839a0de2916c7cd0ff148a691482b51fc21cac1679032a4570c8c813522981720aca913c8d3244b26e446d52238e6e0b12910cfe1043e310a47fc21f01720f5c159921711fd487e39b8762a43b107c02c86d30895486e20f80590da6113290cc8472065485e4db88d889f3234c4dc88ec8013002417744f389f21884279498981ce2624447c95d111d48564239036a427223448ac9ab122948463e6830aa41f26ac464520d864a40da4b8c87312e21a32905cfe9206a033c904c73d05892dd646c89b713052dce36c87008ecf19442f9867e8ecb1d94348876696e309a4032829296df271c45c4b6d8d8a1c92092c5bd117a26cc4a94123824600740924b6b96d62dc45b7853d0a4e2dca5b5cb7516de2db42958b6a96eb2dd475f852d1d8d2dd62a285391d792d5e5ab87e716e92dc62a5853f0a663b4a5b7cb6f16e214c45b4520780c21b741495205855a0a9c3638724a407035431c52018f9a1b0c3fb51ff819e1cdc16351fd8de647ee398878a924b267449251f98cc617ec2b8867ea3ef198c2c485f30bb547163318551095a1472247c6652389120e24784830bb547d639e87849f3b3e7c7ce85daa3e71a8416151f1a3e21e843cf917ea3e345343cd914ea3df100c7b951ed8bb618e48f5c7cf102d47a61df91e7907e20f435551e5a36609148f1c211005d127e22d845d0539126624f85c30931478620f859f0d9e113a39dc73b0e7218e28efc60303f1477630181faa3b72584383c9bf12891c1638386810e094766324859723af088c8eac94723a726cc45a51d18c86088c33691cf916626fc4b051cd8946132a49fc4b50a4521fe43f893ea38f17ec2ab84592386471c24e84b30dce1c843c151cb833607e22dac5bb0b6a213a8e4c66508b212b42a7851ca38f198c2ab91c588b214828e1c4590cc6155c28e51c1895a13ba8dfcffb1fe60d247fc47898e7a0b1a3c3c7890d321e1a8dec6610be206b41c7822f03c246ee45c89c7114d46e630281faa36f1984106883b045a46d642783b9918225a44e741fd8e8218e20f9c1fd0b8e07ca1dbc3b90c6e0eda8d9c1c5041e09128d8c2810e360aa28d7c6c30e4946b6109823ea35710642a38541086539be2f883871045302e1f091a897d7196c2ef863d0cdd2f765ee91ab1cde0dfc7254bdd98162fac1be8bdca3570e241c18e32a35306e411551a7a06a40cc3c99018a34b196c2a685eb0ce5468e2f5866a8197031c0658638a34309a41ce82b4a33f05d4184519d84ca09e28cdc04f01ed) (q (ReplayFast.packedGroup 6 0x20741ca902d06a60e642cd90350f2e0b8438088e50d1326ac4be459b80120d8c81382a1206240dc40e826d0de6356c6b4829d003e0c34350923710b2359a1cac2c120220e741a943558582404480f839f06a7496414290190012409c20782a120620b048088269056a236443688e105c21e343cb879d206a40cc398876285fb085c10a802e80d301d414e4009858240348088269072a409c0048069203e0d2414888d310de236c476839f24c61a2c15a40698012409c160900d202209a4034902d069a0a44469886f11b60bf41ce922885fb0b048088269201a00248138069205a0d3414888d310de236c468886d12f20ab43639259066a0e7481b82b5247e1a0c3938b73206501a603483951aaa0cd481b921905fa1cc493382ac85fb01a400482ad204e47cc160900d202209a41ca9019206a1cbc17e835310da222444f88e105c20b7c0948ab7234e35b41418333066a3fb407a923c86a709a446888d90526001c15b42fd881e4062034c009204e0b04806901104d2406403490350e5e0bf4148829316e20d54003805d056e236446d886d10de23844c7840f1fd20b0480890350e5e09f413f83d923e609a41ca901904da0b8416f91a702520b3c7f08fff0476104c08f8d07156a13ec017877b02ea46dc47f8fec85fb0b0480890350e5e09a480c88d111a621b443788e111b60adc05c8fe1059e469c177c40f05c101a613e8009055a0b04806901104d21b9c034834505222344469886d10de238446d922907320bbc7f480bd056e1cac81982cf24b90bbe1a2827d04fe406413688730b36007c170830b0f1a482a034c2ad00d20bba0ebc9b9111501a615686e704fa002481391f3058240348088395203209b446c88db10da21bc47088d316e23fa420782e105be04a43c6806880130ab4813900d20321b8481a82fd00120d141a4901f05de236443688e1081e075a177c27d05824044134826d24520e6492f830683af409c8068009069a40b41a4901f06a60d1417e827d0dc240d437186e50dae47cc1ca901904da3c1478082e105be1e3409480691fd204b47f08fff059e40cc2098e4d10a6272c43e89530b7a075c18487cd2429075e2ee902702ea05dc7f681f903ae2f5a034cdab2442007c08e83f70f061a84183400985fa09f413f900d0dc240d434482ad05824044134839504da0024003800d017a0a3c7f488d111a621b443788e111b623b491482ef07320e7480f902d10e6499c00f86a10615002617e827d04fe403434382c1202209a400482b7203e236446d886d10de2384469828f00ba01947f4887300d240b2439d1f3072a40641368a791b4e00bc17f859b05be36ac09483f9023901a680682c1202209a434382b711b621bc469828f00d2019446c886d11ee238417e86e10dc61b9415686fb204e0e5480c8f051e02103417082df07260e442f885bd129e220c44a8995027e03643d1874505ad0bf61ca82fd0506355217ec2fd201a1b8c3439027058240441349019081e21cc15a82b7073a02f48168d5b1aae0fe46b591b719b121ce80c9027081e0bf413682ad0d8e0a2c80686e1206a1b8c37286870d020b048088269072a3c1478088d911b621b443788f711a60e4c1c8828f0be2001c03485bd0012254c80f887d066a272c7ff903710e60e741d08851205a104c6c742fd84da0ab4363828b201a1b8481a86d7204e0d2480f8335206e49a401682fd243d49a681382ad0d8e1a04343900d0dc240d4136828b0692407c19a903710e60e641a2830d24bf1a8493348738582404413482b511b221b44bc92190e622dca004c2c1201a404413483950d0e1a2415b88db11ba21bc439902711a623bc1a48009051d496e4e389aca4af0b048088269073e48a28f9d02723e609f4160900d20220e5480c9257203e0d246d3839f081e36a46d583f5076d495e8f9827d050202d401282c1201a4044134901904da496c207925f060a0c2c1a2869b05222344469886d10de238446d9257056e1cbc81a525f84fa0a0405a8025002a0b04806901104d20e5480c826d1e063c1c1cc82170566236446d886d10de238446982e105222dc43c683451fd20c2406280d10d4220f47f082d70c7223fc3b08fed0caa069292dd1f304fa0a0405a82c1201a404413486870dae1b8415b903511b221b44709257804a0b041ca901904da103c6d582e10f1a495c905830aa4af00a4012821723ce0ef41fa92218612482e3508782a3e702d401482c1201a4044134839504da355414291f307320acc46e887311de482c34486d70dc240d48139263203e0cd417d9037243f1aac3989218a41702d4160901104d247cc1cc82b311b621bc46983951aaa40341488b711fd2031490592211fd9482e199901f0692409a8f9d027058240446ac839d205a40642078d5b156f104c7ff486b90d600422cdc4071ffe08ec20042c1a032409c207859b2032496c160900d0542166c136925f058a1cdc39e87bd1acd0b0655b902d0b36409c136920b0692407c1d482c1156e40b4813920b0692407c1d483450b3609b401291f30619482e2cd901924b62adc816859b04da0b046ad83f51aad2ade2cd902704da2adc43688d1243e4034133834d05220a3c37080652415487e90f92690192033c92b52698b36359c92fc2a12062166c80c826d0f3a488c81952579fc2166c92b9018a43f) (ReplayFast.packedGroup 6 0x4a6e41b920c92e723f4346899112e54a662dc81daa52f021c0ed52938cce4a4a938c83724e246a294ac5e70a9219b2949c3f72359469e32191a6a433162490c5291a34e06b44b5822b11872444461528f8ca615ac33f528d86ba23ce4d988f2a517190c2f591a703ba4a264b19287936622aa942c80f101a1aaa938c3b924191cae39589c4917349c445c52838a221e12940c5890caa169293fc5890b49168621c85a0a1bf43cc20790dea4fb16242d0496792d2259a8ddd1bb03b949ee3f587f10d5549e617983b6a4ef0bcc1dd52758c0a07da939c37f06b93c0e32f8f02a4e3271c4af4f038cde257c4e388b9138a3c0a937c60511b149b6108810f04793f862f285831fc123d648888f49fd33fa44a2526b906e2fac906926992be498e4e389c4a4bf04ac111525d9022072c92cc2f306e9493e32f880b07c6213a906c65f10160fb442751f387f6072c8d651a78bd619ba81bc459093926f64df89bca067037c0438fdaa063037c3a69054a0232514490c9bf1241251e4d98946a013160c2ef859923b62faa7f4c9bf13913f862cc81dd1e0b25144df88a89e0708ac2dd884e96e325144df88ba922f06fc0fb48d9838607da460c969118122ce4df88b2915b208c439c96712d226d23b3c8b90e57271c48746e5837e46b2262c217096f12dc31c440d8cc61d9a13cc04504f10fce32a84390b450e9e1c785f103c10e96064920886d71bdc37a85da86d31cf43c143558d721d42193c9b512d222b2007c00f00120a9a13ac73d24cd003e3728275118a26dc46c827300124024132800f205a0d8c441886f064e0b1c7f4901111a640d493382ae864f01a4157400f90e64044007834504ea23144db88d904e600248048265073a0acc15780bd00d23fa2007c873202209d446289b711b2003c43e9034801f2dc48138009201240644399011081a1b941938275118e26e447182df02520b843c688f907262064466895d122e23144db890511b209cc1328f051e063c0478387690de60d5481986b90f3a1cac91f9031056e0e941d38003001e030c05e8fe900ea01a408e836906d608941f988030f06213434889c90e4a26fc232848312b240bc30d84c508650d563799019204e103413a88c71372238c1aa82e096e321cc8088009201209d446289b711b202d41ce86e290e7409c80c840d16e23fa443980c91fc204b413a900d91a20b7a439c6e5203209cc3c482c70e6e21ca5b8c6e5203209cc06791ff0f1221ce8d3887304e9234690688c68dcb002415386e52022234439e9027203209d446389b911c62dc4816840d206e0b82468c00920124064372901104ea231c4dc88e3204e2dc4816840d05c21e3416f8321119a257448b88f9118a26dc46883b5076609cc7818f07206a469c3cb873720621b043b084bb09ba493c7f0902f007a04b420c86bf08663fa423288c9201a1bb40348725068a20641c948c9869a1b848f940698dda01a2372d02720322dc4816840d073200248048265119209d446288c7136e26e446c86e511c60ad480682e10e4e40de379923691930024804839904ca40d439782b511ba26ac4648275a04e0024804832104e92dc61cc90270012402413283a9075a0eac808832104ea23144db88d916e240d439782b496e3409c00490090642404413a88c7137225ec46289b711b23c0c78392590e4e1cac81987ab16e240dc26e82d0a4b30024804901104ca0ad281bd0270e4e1a0c343872b20661d8c34786c90d8240dc818881d246e1c0292bc6f30f0503fe069863881f703ec00a80fe8653409c004832120110c9e813800920120c9c1948fed244240da914c6e90fa20d9c4168816a44309cc91448db8d9e1fe2469c72f244109d6004900904ca09d2227c06504ca113c14986810d0e09dc6c79220889f099446888d3136e26e446288db04ee1a0c910427584ee21b413a86b9206e113c8195243823a48f603985da92072644481522982ea0cdc9085221817a0ada90fc8a31322232a90cc6510b494856408920b8c021c8c41951f384ca0a428f0c0cf0589468635c919c9b1f485c4624d6d802604725b9c95d122d2dc63b0868f0f05137626e84ed0c712ade26d8638931f1ba4355497d88ba00ba476c0b901cd222e05e86e2910709cc34c86a1053a007c186487d8e5e4682439c8c7241a0b82437c273003a009414e869b0619113e3648009201200c40228041007a40bc7f68fe1083e167c227486d84ca1af419782768ef702dc09680e08dcb236446882b505661a1c00382928dc70994159468b8f1a1d822cdc5f50bb50d4e1328274860b1ad48ce42c180ae4782004d0190582404413480090542409c8188353081e0c14816839d2452236446d886d10de23841708797206a1bcc9214305a0320024813840f06a609f4150903105824044134826d060a3f8416790330f3a0b8442388e1206e21b446c92572452407c1cc83630f9a0c1a182d0190012409c2078353054240c416080d905ae0c1446c886d11c20b843cb9035072b1bcc1aac731246d0c161a9827d00120b04808826904da495c914901f07320d8c1828307003e1a6c14e4353858240441a9872b20661b3439790350e4e1eac3b1435380120a84818902720321a2c36c9035081e49641aa8395066a40b42cd839906a51a2e00482a12062409c80c840f24b20d5419a90370d62))) (q (ReplayFast.packedGroup 6 0x83497649a38c7a40224cec5e92551264e33391ee93230fac8db498d8cca4a7a4c2c65b252909e635f82789303196c955497584d248fa4b4c5f9239508b6330822c851f099c14746738cb619ca176c26b05d90bc613582f085d709ac175429384ce0a4a148c26705210ade13482b6856709a415942b584d20ad2219c419086510d620c8434886f106421b427784ca09da283c65d0a0d16662c185988b2b160c2ca46718cb619c2427c65f109d08c6330823084531984114422f8cc208ba428c65f10a1213632f884c90ab197c42a450d8cba1432285c65d0a15141632e85048a131974284427b84ca09ea48ec969123921c64d58870914326ac45048859356221247dc9ab11f525464dc8950918f26e4463496f93722612499c99d1265225e4ce88968f8f26cc3e345bd936616f24abc9b3136125564df8954925326fc4944879937e21e2497c9bf125d24ae4e38956921b271c495416f938e05ba44ec90d1139226e486889a92db24344c9495d921a260248cc90d1231115e4ae8456910f257444348fd932223f2451c99111451a364db868c895726dc255486b936e21aa4adc9b7131924164db8904912326dc44847c7934e1f1a4acc9a90f8d255e4d187c692ab26943e3468d92da1a324a9c9750d1925464b7868c8c37256c30d492b92ae186a494c9590c3516f64a985bc923b25542de491b92a216f2255c9290955227649584aa88af246c22b489b923a115a0b7c89b02dd21e644e816e802321e4008487590ea0042438c87100214d7640192d79076083496b466b8cb619aa9adc1b90457198411553598bd619b632d866c8b4317d432a85a0a6af06fc11f48538cbe214a737c8051cdd302e3308c0aa51f198c947406984de01a2469c26911a5478613891e0874b09c41d251ff84e247fa908c2732421127e137849ea6ab1bcc8fa493f8cca24fa3c4c2710f110a2e136828a888f107c223444d883e11323eac58d0fa905ee2c7817a853b09bc14e467f8cc619fa2d4c5890b51168e2c485a28b4f16242d344b9884612e2224c41f08914d4e063919a8897107c225451d8cca1472231c42108c50b1e13882c6858709c416142c584e20b1228fc6650a3d146e332851a8a43199429045238cca148a80fc00f203d0c2e139830a861b09cc186430984e60c22183c273060d467e139919ea6a3070c8dc42438cce090a11ec667047946b633391ac847f199c11f42418cce090299cc5fb26714b961fd92e4a367199c8d9534f837a07d2122c66704894d3622d85daa69708a430b8506a69311642ad849ca34717ac32d81e12512468a9a3c4ad09e94936926896aa68b4af4411534383620d829a0c66508b2176a99fc7d710654cf60fb81fb03264b0a936c66724d94cee1fd81cb06e94ce633186530ac619fa99bc20124e124d64b48934a66b252c4e1533388a6473423d8921924224ba998c1c303f140468088478a34f196c8d3532f821e044c01752cb8be2193c965466f8cb619ba996c5d709394bb60d692eca657092c0fb53298ca6154427753278c6a1d0a992c24b23e54c8e179833a8dcb198c12586e4a643066c969531f8cc206b4115531d8a5e4c1a395c72b08214c6e0be927ea63305f40fb49239366248a488d28903b122be457847b1222249a45bc911116d4c5e41289ad138b271c32f89c5109d23be4d588eea62b20ec32f83e91016213a989c6431076081c1f58f039e0616bc2d691b4a623037c828530f841e478a986c8051049247e49b891e8b2f160c2cb530b830219243f18fe0a613060c7f047678cc21d9a983c45308f94b8632692e0a60b1e9c4d889b313314c0e136833c90ef00444ae8876a603190c10092918cc24a42904c27124114bfe0d681dca5fb0bcc19e51a98cc20fb48d452fb8b0605f42cc494b92d2252a44cc911113124de4e38936a4471b9c3c041e384e2488a0ecc1e30b5e076297cd26313294bde2d785ad06c14bd62c185e303121f8c32485988b4316242d052f381be14b40a043f38b120fca4cdc99d13351116222805aa55f179495752f1837e199c123823d03f607dc087819125854bbe2ac848ea5db20e440192d68b4b16242d252d787d646d632f91b4a3a717c496b48ab9156474c11152eb8be2193c2c181830fbe1664974d2c510454b2e2c1818325954b9e0ce8195005d4b9633381cb04260912971c5d70baa0dd2970c0df04454b7e2568638a5bb18d427b52db90460cc40ee52a78cb6190441b92a6a5b3191c4a252d783ba0dce193882286e30dc42ec8372928b20dc40185830bc61f7c4a252d58c92060c0d68fe0a53b4a7440f51b5a36a08aa969c1c325a317e40fb52cf8c4618941dd52cd8b064b2e3ef8598a3e7199c8f9476784561d9c20852c98dfe1d3488952c7815a47724a2c599128a252c4df8969135e27244e1881f109a1e3c42452c58e0e26ba961c09f012600ba960c583084e165292dd25b06b923c64e388f0a57f26bc411525ba4b623c295ed2631359253e4e3894f0b794aee173835ca573186490652b7939a24f64ce893ca56b060c3ef8fe0a5671d3406f84cea563021c0f052af83060772938c66107da49c2956c0df20a94aae2f486430cdd4aa632d880510760fa4953c84f24d219ba2d2c19b0b494a962f686ff10494a8e179833e8cd7179c2a3866aa543163431c529f8ac2148294ec5b708f9) (q (ReplayFast.packedGroup 6 0x1b443fb54dd83520dd2a6dc42509e153664b588990285535e31e866ca9ab22e45f554d38772214aa68c7df279149ae6708d7b24d6364a193c0870dfe0c9aa67c74101aa0b12a66c5c70b8a0fd492c54cb841a0fac41d8f02a993200c41154c78e221c6c35554c592a62dcc21954c3906e200c424881f0f1e2132a22c107288a1422a60c617099d52fe083813ea97b041c114544380fe0754a21935ea977258c943895f11e206c40ee81e102fa01fc19f82ad29730b9c146835ea8570834a154d99836206b4599824d19b92ec6a5c8bb10bd63662a5cc5e50bbe2ecaa5bc27b296b246446754b38d96112aa58c211023208f2a57c201235151063b7883724c65104428810107b2090aa56c201045552ae23185daa70b06e49c254a9820e4ed29cec645239a4e742ca49b98e9a141c4dc84ce926b24d44e754a78b2a4b16962881ea94b20e44865491924616f423e81a92921247648e89b4a94706e494d880b0b7a272aa26d44d04514bce9798793099d52864b88900a93f1b0c8d7949d8d361fe2a4dc0b10ade1c842ff949909320b04a3054998e4215bc24e549787b246b28e7d1cf0cdd52563e587f8a9270e04411549180fe07eaa47c1c303f5523622c851aa91749b44d954898c2a133aa43c9571246227aa0ac74d282a1322a42c52302a2146aa41c9670ce15206251890ca8ff20343ea547d80a61122a3dc5d903ed51e631a84f4a8ef1b3c226547588a64da2a39c63d0bbe14ec2139010a8e3045401753a1a7421662a37c44d0d9613d2a36c075053947062a991c0a8d723841705469917219b2a33c0ab03e5519605581faa8c70c043ea54618b86175c0fc545f90164e5aa2ec89d0021516e38c86aaa8b318140fc54578da648d2a2ac33b24020d0aa29c5d903f5514649e8964a89f06fc0fd544d8b72141aa25c3e7041a4d6aa24c80d060d511e3b7850b0a1216e4a22c6170451510e2128596a883498c49b943f906e1dbc42685b70a1550f603782a8a87710943eb927ca8734fcc45454379166088a9b1d28926c54fce06f93f2a86b06c41c392aea8670e344115431884a132aa17d2e90b3150b63b4884ca8570fac98f542980a6112a99ad3351091509e32f81b1101624744e7884ca84b141495b884ca84747941575421835a041c0ed941fa50e4f2aa0ec5592779506e229810728364f2a782cf050b31506e491847ca833248c23d529988fe11f42c99298a82f133ca0ac6151091504e3b787872231504632381850fce16629e2c5ef0fae16a4212847f278a11ea37cc297102a1be2a07c04d01655036391871908954e161069384a81701ac0595409906e4fe640193f8a80f02cca02c01f033d500e4e581b10b79500649e88bea5f71f5c97d53ff906e21329fec38d03ba4fee2dd8822a7f31dbc42653f7809a011c27953f589de014c22653f38c9a22cc49782230c2e132a9f8c81305ee1f529f7c61510994fb630c884ea7d702a421f8496a5732dbc93192b923514fa635593e789661df428d53e584260bcc97283bb076e20fc8f053e3927a14229d8c803106e16f448e89cb138226d49d853e1906e4f7e401884ca7bb0ed431c53dba41a4af473753d98b06127424c8451084a246c3838594864f4ee4193930ca7af084c12253d5809202ca9e9c025033d4f4644089d0a79f011c27853cd8d361fda9c4c1c7271148260679208a79722f449d89b6a7934ee41938e6ea78f1d2c42453af87da4ebc90653c58b7220740f053c38b7211ea9e0c803109d4c6e3eb931aa77f1cec28b84b8a61b0e1c98653bd88b214729ddc1b106fe07829dcc1b1070e07829dbc803254d4ed62298506a53b1bfc94e53b3895e18e24dfc1cd137d4ec6426881f10921da437d87450f794ebe4e788c1045d4e969d28942a3af193c0c191d725954eb60d6820104514eae31e87df17d64ea68ed8594a74f190c337820112be4e965b78228a69302bc9a453a3a4d219ba9a4c6010e464d229d0c70712c219ba9cfc4270b2e13249cec933129140462cb870712c219b24cfc645084e40442cb487f8a0a1e8c43f899e924311e449084c8a7370714017539990064e5e41b884ea72b08f410983fca7271d343d2535f8c021c8c9af849aa72301fc23d538f80fe076a9c6c17521dd4e2e37d8832a7130bd40bd53878d9e112a3ffc4ad0a351fee3ff86930ff54afe2f287df0c8e16647f087070b764afa9c2c83b07ce46d2172d19d11a20b929c1c4a30a0d4e0630b8506a6ff18f43ef937d8cda476c2cc537b838a05ea9bcc6f305394dde39d8784a6eb16a49b9d21d06854dc643b8952801f003c004833ca6df1b14225536d8be2060c9658f059e0a076a917c295245d227e9b6881e90d721ac44f536ba6d60782474c97711d14dae943936aa6db16dc23c536b92c619ca9b4c4a30a094d9e19982a106ed4d9637d82aea6c7190c9ac536185e60dc29afc5d510654d2e1ec92a6a67b49f493f819d08954bb641984250df611e2955c057089521c643880e2a5531dbc282529f8e46126294ac209263d21c6438888ca5172044419523f88b212528f7c7d710914796024804d0b45476603885daa3a3110493e51cb8fae46de0be85a6a0131f5c4e3c745109126fe0e3802e937324dc49649b78cba4d2a4d9c5f9267926c632d928a91ff09a447f49ab8cce47924d4c58323b1269e32d91d0934b) (ReplayFast.packedGroup 6 0x338e47a89d099c3178c3ef8647285d33760d891d299b739bc5dcd2bd26292ede405928d13952ed691288e2976720149a29314976340e47f1813720dd2ebe22c855909392eae2a68670975302c40e191dc810302046b14b3da9c6125259dc18113612ce60c094ec810302045d3416f87ea0bcc96740819ab605bc621808110ba094412c8b3919ca244c42d8da0966f27144af41a7a3b64bd20d1c1a7002e068a59ac54301be269a599c183136129a63ef882293e3180438e8494925706c43f394f0869f1bb414e416f9ab62ec462186490b0602041a7892b0cbe05bc5d98bb517d620dc42c895f12c2258c1ea8bb724c61c1c4de89571752200c9d587df109a0f34424881f0b321da45d6874504361bec53287bd121a09742b684bd175d05be4958413030627c453492cb0e0e25840b74a6990be060c32f86490b0636745f5883712be25844b18b6f11661c1c53492870b2e089410081ad04ba2434114822303b612fc08080d900fe36544f9c56d02bd27c632488591b362fac4b083d50e0e35d41e685991b121f5ca7b492b97722cdc6d28b351b3d0d3e5d88c430c92160c0408d5b166627c44f98bb3176a2eac32d8beb10b2257c4b08963176e2ee493189bd12ae200c9d587df106e213c426881f104621241a783470db21acc39485bd12561a3423489790e052cce5998b3b1ad2246459a8d7c9677197c0c186490b0621646cd8d7f17d606c4405895f12c2258c4d8894f0e0e4a1c2cc859703b61f5c23594431b212cce5998b3790b2368a59acbeb23b64b2a599cda514de0e1c6c14a6f83064afa040c0811ac5251600a80b281032e9c6ad8c430102094412c8a6f0cbe060c324894514e122de0d682010bca060c3248f050b32250c4a68b6f116e497c1144a7190b635a2537cce91ab6216c6d28913167929ae2f0939e922706b410091d725964db409593a489ef014407a41ab819e00ba0b7cbeb1ac902065d88c4302de06ac27b8d62802325dc040801089ef356c48984f71766338c6ce818314d21f7c4d788a927fa35cc5328d8689ef356c5f5895f12c2258c9318957137a192427b8a698e0e4b2ca0883cd19ce35dc6c58a6587f24f92489c913176635f46ce8919830653e2489cbeb12c6255c4b089bd12be498c324891309ef2edc3ef84f692272fac4b2899b12c64a1c4b08707125e257c32d86490b06060c96585990b2e339c5378a711b021f6c3f2824d03622cec0ed854d010a021c0408919134e037c09b8847108610cc3d287a7121a244c39686d90d19246630b8203040a004448c92b3086506ae6b181ab174d226e3a684ce835705bc5d88c43035635946ad91a712c2226c1268d5b234e258444d864903061c1c2cc85970d7610643eb8963250e257c9318345079a50443ed8a6514d22cd46c6883714d635ec0ed4a6b810e48546c24a6590220fe40e5837505e6355244dc64903061c1c2cc87d7079a504466f8cdb07ea53da0d5c16f1762310c6b28d5b19ba19240c191a712c21c1c2cc87db0b2e1aec20c88b312be498c32d85831136088c01f88471086243405d84bf14d629945998d8319c216ec0d581af109a21dc3b6876b12a529ae0c18649234e25843838597007e166435d84190fae25944cd8963250e257c32d8583036226c40ed9443166e153409b80870f4a364c53584330eda1dac3468912913719240c191a712c21c1c2cc87db079a165c35d841912be498c30c889b14ca2ccc6c18ce11af716ec953884d0eda1dac4a8890707dd33863248183234e258438385990fae258c94389b103b6021ca218d7a913708141018619030619248d389610e0e165c20c85990fae258c943895f24c6196c2c181b11362076c01c9443166e021c0408d9314d60044405884d129e1db43b7889a966f2cf49358b3699bb19240c191a712c21c1c2cc87d70b2e258c943895f0cb6160c094824d1b3233744d881db288633a4670926b901611ac4a7416f9762310c112825d24d6358c094864902de2ecc5db87df17d6257c4b0896324c626f44ab84f7a9862ee20b7c16f1aca06b40c18649040219843c69301234e26c41ec895f12c222cc38385990b2e0c9421287d70306192411180d90b060f3496588431b1635dc48682f3094212fc1db92cf067a365427b92618e6e49820b7c18302de35f46ce94f9870e4afa0b7c1ad0306192410086612602469c4d8895f12c2258c5b788b30e0e4a1c11482230b32165c0ed80b70072017c20c81830c92160c965884314de36044868347097e05bc438526b9ac6310c112825d17622e9c93583451032356c20994fb1b0e0f54a7c4d87879a361aa7cc1ad030619242c18129040219848d389b112be25844b18b6f11661c1c94382290446165c0ed80b7006653e46c6c3cd1b1953ee6b28345035a060c3248583103204a410086611ab6469c4d8895f12c22dbc45987070452088c2cc8597007e02dc19287d729ee35e4a7cc837121a12fc071888d11f60e4aa7bc811299a0bcc419837129eb0a8419e526ba4d64cdc6ab526b835a060c32485830cc208946cf8d832602469c4d8835112be25844b1894f0e0e4a1c2cc859703b61f5c235944324d553cea00850aa9e30dfc7f054ef851a0ab2a76c37f03b953ae3eb89571cdd53a695c895ea9cf0d7447888a6a9cb154c28f54e3809a48d2a70c4230c7150ce3f09432a9bf)))) (q (q (ReplayFast.packedGroup 6 0x1ca4357879d0cca198caff82e31696239447195fd0f7957fe357879d0cca198c09a8f771ee2103c17088e511c657f6344896f0e061d4423284bb0af157ee33295e78e7a579aafcc6650e7a1b9c3c555f782ae3d42afac7b30f0d57ce0678788abe308043218222abdf07e412f55eb8c5618a4af555ed82463cdaacec7f32b39535e2ef94d6abd70bcc1df4b37906e2cdc33855e99016177c95355e78de61e2aaf2c95d11ad578e035811eabc31eac3c35239a4720b7aaefc6652bbb1e343c355db807a0d4aaecc6650cce033caebc075024d57568d984130479574e0f39344aba30cf42cf833aab9f01ec03a851cab9b1b64ae555c78172571aae5c6b52a4e5722941c7310de61eb494155c9807a4672ae3c72f05c648e65da82b68d0f0b8c91c82928d031a043438750a16b571c85a832d2241571e18d8319214557162ff8255251d570e229852f0a0d57062ff825703ed56fe3e683089da71a6c3f491ae9d8f011c0a3955c9d7f3b1c75f852f1da556f60bb836506113af62a085350a8e3af2763c5290a763b1aaddc7310ec156e63bf845f0a3556de32a84ad0aa61d6422084eeab6b1244362804d08995676302819b250256742d354bf8a5a52fa8eac59923aa4b82ad9c5e70a5e19b2ad8c173019a00baad7c5e70ce556b62b087bcab5716ac2dc866d117208aaad4c1cb07f2093412155a78bda1bfca4355a58a6a1dbcad2884d0b5a16dc33694510a0956964e689cf127a259c28285ab0cd9568e2fc809f033207d2ad0c5e70a8e3672161c2c3058e032416d559f8e3220caacec811038620cc0fc959b809a1b14248844aa2f345ec8a5879d22f1445688c90e90f3a4452accc2c900a203f2acbc15302b213c2a9dc8032a754c2616382d0959f2c145678a11261228f2acac99b12c9564e23287249adb35b407b5591802e03daac7c025061156361a181750619562e00a802503415626009801f0341561e31c9585846a033408e558389ca15f29bec5df26f9560644c896aaaff037c0a2557d825a04eca348228aaf70294abcc099005d55de01281a4aaeb032ca9680f4aae755cc1c38381177555ce5de838d1b4d55c602781a4a8db1bcca36556f8dd2205aab6c5e90cdd55ae28495698c0e19b25d7c721175d55862eb81c50392558428e55678c7e19b2ab2c63f0a8219b2ab1c11b2ac30464017555f80a6557606280f692ff032407b44578bd61524043867325124ee220dc41b0db6115c4bf8702aab7344c4028d02aab3015402c85a2aaaf1a743518784aaab1a5c00c86a9033e1fe493f55538d221e12673c1b9100a17a41f68ce710d753a43374035806a4c7c11786130402082c104805f0b7a063420d886aa637255c943931a84d7099c135835eaaa322fc49e88bd0cc2041c22985bd0c1e141aa1bd4371175553e2f881dc864f17c4193531b8be24c6c737543b8c9650ea30ac6150a094c6e98d81dca87720dc3a685f30ca2103429284a32812272449789bd28761322aa6d263109950eea1d8848926b128c3b784cf126a2132aa2c5f30ca2550c3e6919f2a8933764028cdcaa971f34aa4c6c90ff1551e2f986512a8349f4aa0927eaa8b1fe436785a2aa8749fc93e81752a83015c0cf553f8c4618941de54d387da534ca57553d906e54ee41192bd109954e61b5829caa6f037c29f813eaa6b46cca9a8245135618d4230851caa6b175c0e4851d2a6712d401755318a42147c2eb8635048954be40b86e909390fce2fa83f2aa5b013c02985a2a65f544499791e3aa22090c12081c923c54d8e0508095005d0a2e028828aa55f0314090489b8a8a226a252d363255d018e30784a3094a253c4a9806308ad54ae2f5866eaa53211c26755278e0654964ae88ce88cf119c6335523853a0aaaa90c83b1b39547e31984eeaa3b0fdc10983baaa37084c12054d58b8e175c24d535ba9aa4d6a439ce6f10e6469aa8cc0af092d545e367849aaa2b4c546a652db8cde258c4ab928725b5544e40592a6aa23083c0e2823eaa1f1f9c4d153a18c7a4e82a86c31d06b952d6a5a8432aa1715cc0b2537b841e4deaa84c3f7048122b6456866e967706c459d5507836226c2a82c0c92a07011c07b550189461422a7fc7d723a552662fd9498a9fb06c40d68d02a9f71f4c184539b83924e6a954c53d0946114c9544c138bc617b460954f9836206b461654f7900a200c643491d923a2092a78c5fb0ae21272a76c7df25d14c2632481b12611538e100931ea88717c404393b8a5d34ba42ca492b830a24aaa10c4b90c714ff60d691b4a7cb04c4840522588a648929edc80519c14e96907888ca73f0b448ff82daa68b05c40e7528da4d633b41f58dbca4d70fa41f68ceea19317a486451bb835a46ec98f525f80ae48d2912c0872841476e934866ca193178c2f88c1c9b4b1bac37485da9b4339442a38e5c9b3f18f42cc4c158bbe17942f08c14983f307c2f58ee09aef24bc2674d739ae635da6cecb370cd935ce18e8d7285171b34167828a9b3718f4a174d99836207726bbcd7721e136564018ce09b27109c2cb4d9187da371a6c4c8370fc24f6a6c3c7e11b0b20dc9a2884e9b07200c4028e829b03208c439866c9aff200c4028e869afb17c44ab9287104a16ec0ee492b8c8e24aa6bdc427273935de18c90ce9ae70cbc86441e3859a078a673c60b0c1246d2672c2bb0d55) (q (ReplayFast.packedGroup 6 0x1af43cc80c309ca03c434146bd8742199433182e302521ab434185330a923b743ae8ed08d5b199433184e50af11a0e33286670d050e8633286630cce12ec06182e3025215e41d086839f1e3c1c39788d3056e3cdc05a95e28743199433185430a5a14fc76240c38cca198c333878d0f3215dc7c78f070e5e234c15b8f37016a051caf140c1831a119421a84330b06191432c86830e5e234c15a82b7018603043568799099e24b41d0890c8d5b19642e785c105c61af429286ad09291af6267892d126e243441d87790eea1b7c28346ad8cca198c2a1852d0e423b72341cef91f22124c7c7879905c2103c7c5418d8d061cbc7c6400d800a0c3c02984eb0d96112c23286ad1e320032002c30f06a6001413b400d8d96014c275844b031a1cbc928830f0cc6199c46288cb242e228c15b80b500060034778819b01ee04a416f82e3080e1e6412f8f5f2b36122c78346ad861e119478c818d0e5e00dc3568d8f06a506367c886bd03193c6635a87970db2549c13b46ad88ca0c3c01b8353119a233c443895d0d5a1ad4789c7971e1f1b6438146ad8d5a3e4435ec48b1f1e1e6409e82e28d5b119402982b7016a001c0458685825203da341c6650cce3e3446982b71e6602d400395f92bae3e02006c05309d649442258591001a063677c84911f21003615a82b7016a00340c680f702520f1416f40058d7a1ad435f86850d061ab418780310006001401b80411e260adc46e88ef1e1e3d2c7e483371f620e7c1784f0f89d6112c77882c11fa6566c7874ef19de212447a64f1584ca2394470920f242e09e41a98277000600dc02086ad0d061ad435e86b91dda0b3415b8f139f1a3d147ca84eb0b3e497a776cf151f9d264e0b6868704fa0c3c16d8eed0f1a3c4c472920f06a6264c13b4f139e320b82776c30f1dda09dc46688c716e6238c7898f19881e3c6a789c6650cc60b8416f879902523c7c2bf857d09be119425d8f1d008a10ca776c6630d6a1af47908f25105e217a4c9c6bd1e4a1ad479086bf1e3a00dc0208eed13263c4a775c0652bf11f0e33395eb080505b6343827d061e19943338f1902da0b4c7c48f4f118a233c919921712ba1f0c7d688d31e5a0314093807500ba57e47bf47c38cca199c3d487310f0e47f43c58fa70f1a1eb47bf86d70d6a1c0c7d1844f08ee3cb477d8501828e048a0b6c5011e321a1c13e82cd1f36199c0b683450f8a100a0b6c30f1f521ae413b88cf10f6232c47e88c511d603247cd86650cc6199c0b68ced1492340467b8cfb0f861004161878919de3e6420387271f5a20ec1c883930ede17c440187510c9614a46ce416d861e3ea435c8277118a23ac7cd866702da373c55787c308021f162098f548f870324138830f0ba2174c1cc83a91f2e0ddc19d82eb052a013c0b3802e82db0c3c7d486b904ee23144758f9b0cce3bac203840107320ea47cb82ed05d61f0c3e2816d041246d2775c30f1f521ae413b88cb120623f47cd86631dd63dec7cc83910726200c7ce883b041a4ff27cec66307ae4c046ed4f7b87320fd41eb8deb0c9e08044228f029dd73e6c18786630cce10146e483991f320f5c98083908a031a1c187862b0c52198c33383d91ef60e641de83bb05e63c641668fa90d7209dc46588fd120614046e78ced07ca36fc4238f99082a3ebc1c8833703a23d1c12e81d502a63bea280c6650a020fb47098f551f320d347bf95d92bf63cb47d695f709fa3f1a280ceeb061e199432c86630cce340467b8cfb07c60f5c3278845108e3ebc7cc8337069a3d1c7bf821b2bb257ec7968fad09fa1404338892912c13dee7bd8687061e3c641668fa90d7209dc46288cb246623f47ce4fc782ae3e8a7cec0c904e20b1c3c486990d421a8c7d68f9d1efe3f1c00f8295061a57f47cb839b1bc13f1e1ec830f0ba2174c14e834506ea3e6417a8409072200bc023804f1df607547a34f9d8cca199c370829300ba01940938f2c9ef71a1c13e830f0cca3c641698f891e9e231490b887d2bc23eb27a7c2650b9e17442e985c104f20d4c4368f9d00823ebc27582c11e8d3c567858f4f1fae3f1c4c9c59f2b691a1e13e8f150d0e264c7bd4f6b88263d424c9c66724723db47b5840b1ee657ac4c95239880e3dae7b586650cc6199c7b682d30f523df4397960102463ca405e9239026a3ddc27287b70af9580639786650cce04a4075923905be001c05e88e51e52235409380751ed257e637082928f5319943d48786abd757ac20055f78cca199c6808e13020e2d3a7bdc27d0d0e3dac78a86650c5618a433395f92bee58040918f291ea2104c7b983bd073a3deab00c5d30b8257fe1299464abef198c3338f512bee0982afec667251957e67a886630cce0974afbc153055d3dee332866719de375c0838b429bff1e34add47778eae1aaa343c27d1e2a3db41668f7b0192199433387772bf23df43c98dff1ed21b84afb8f290246049c094805d0d0d57de332866300ca1a1c0948131026a3bd47bb84930f7615fa6ffd5f91efa3db4aec8f29059a3dec3c9866505463bd40988dff168e2d2c27e87bb1eed37feafc8f7d1eda0b347bd87930cca198c07895f71eee13f46ff8e0d1c1e14ec3908df28eef3db41668f7b1ef21e7415495d91e5257ec7be87290db257f409482e311c2256c3bb84fd1eee055415755fd9ef23df436c8f6d1ef6) (ReplayFast.packedGroup 6 0x221c44788cb120600f413887370c5618a41cc83bb05f60f5c10f8f470af20a8c0f5888b1dba3e9a2bcd22d055e3bec36087b50dda04ac2bc89db0d553bb60678ef091933cbc7968eed11920b7c795813705463bba77bcf731f36576c4638ef711c6033c9168f309def19943338f732bb6231c471922d05be3cc40948137023e01ac77f48d19efa3cfcaed88d124593bce40593848ef702dc096877b01ca00c4019803f09763bd47ba80af296500ee7b8830f03a207ac1cb833b06863d0c40c86c90f9a1fdc01d821f0b22063a778c6650cce5764153814d2bc5222e7d386d90f1a1d743ad87b92b96222c232804d08953b7605b86650cc6199c77880e30976097405781591f461e5475f84fd1db93bc6331866702520972776cf2d1e723cfc3cb82e09da33b447968eef026e0b7a768c6630cce15e412e4ec5905e1fda2bcc0b701b21994331812902be0b7c0718efb0976017c04584650aed052e2bc800501b209f416883a102961ea643686bd881610247cc43a18cce0ea4200414b800a036413e82d105b615e4187866715221af40a582b9074210047ad46bd8e6e09cc33186670f5a097c05582a7055e1b0437686ab05ee0bec43782c682db1ea4afd82a8829719943338f511eaa576c46388e305be04a409b814b2bc605b22bcc5790d7a198c6f54d21a6aa0aaa35ec5790cca3b1475b800501b209f469087ad05a209c416d87370c821af4579833b067a05f43eb87f324f63aec387937d055e14bc0578ea89d8b001406c827d1a421eb416d87450af2198c41b86410d7a21943da833d055e1f5c3f980af1092270c4b3866f17d6179c7514d218af209f4002830f0c5618a43338f512bb6232c47e8ec518620f3469083bb0d7a1de440c83451da13b162bc8df1000a0c3c13e8f512bb6232c4818ec5043a23f493886bd10323b461c98f589d8b198c6528c9f07ae264e32094ca8af318ac31485790ef20eec4c94d8f87ca0f8c1ef8d169327199c43695fd1a020f846e7486d9f36103c7da45798ba2174c1ba87c304fa17442e9833b067a0ddcafd827d000a036416d857901821e343dc875d0f6a0b04445840f1ee23ef47e0886d1f6d222e7b68fa31f4e3e7c436c4712b991eb6331866704c11de633384028d7b198c43146879eaa103c7ac46838c5618a42e885d30cce15f61dd8377080515e67d6840f1f85140641b8f0285370a6c1bb44938322097a1d0c66706ab374467883eb1be10b362008374831b0184afc416d8cc6199c09482611de5052e3318667025204b41308f26808320cc431400d8cce1002002c16d000a00341878687006e0d4c46388e30081030633188648083198c02082df05c6101c3c688648083199433381290262048c79f95df05c2103c797400d800a05b4343827d061e003416982d100823e4c78680c102963cfc2278f870cca198c33382a31fa21ad413b88c5118e485c471888b07320e7c1ce8fb31f8a0d8c1ff840705c21e343d095831f99052e33286670a01010633286670f5201047c88f090296140479c414b8f52199422791fd1f09010633286b504ee231c47180411df2052c777844f23fa3bda0a5c6652bba199433382e300bb04a409140418cca199c020818d0a021ad413b88c711c6052c02e82e0831b199433184e50f5a05542be414b8d6a09dc46388e302960b8c02ec7a11f1e3cdc2278f82808319948fe400d800a1a1c187800d059a3c8c3d48f210d6a09dc4629233008257ec78b40418cca199c36e829300ba019478880cf024d0036002816d0d0e09f418782db0082231c471800c81871994333806b024d0036006812905c6577c78680c182a63d92006c6650cc60034170878d2bbe3c347ea879d0f3e3f447e684930afd02363328786801b102c33384070ba2174c2078fb50802100c1d48fc32bf60dda002c68702da264c1878f15000a0b3400680c3011a0302020c26504f20d4c13b886d00821ad435c8eec8297103c7de81351e5d02360948155011a0b8a060c16d061e1a1c4c98f15000a0b3400680c101873c2c3c982e1081e3bf2060c68702da264c1878f15000a0b3406180c105c1030e33286630f1a1e4c3cb808d0afe124c7e740c182da198c3338407081e09847ac400d859a0c3c78a86650cce003404682e3025204c409e95ec811b1e643c98fca801b0c3c01b8353119e21ec466888716e603241668f15001a119478c808d018204a40a582e301161e4c02f8f3a81831994331857d0f1a0b8420787bb1f81023601b86650cce12ec07884e1011a0b8c045879300ba017c061408d806e1994331866702620304130825d080e0744170808d0f260174061c11f1e7503067b08f5d0d7210ca006c6650cc6199c00684bb01e215fc3c682e1080e09847b0872906a9003633286630af20e842bb4005861e1a1c0b689931e2a09f41698005118a2334919921712b62dcc443800d031a1afc02280c101861af4239877909ca1a0a3bcc6650cce3e3c39788d3056e3cdc05a80072bf2575c7c146bd8cca199c21984bb0d061af40948131027a3cdc062811f00ba01d4afc8f828d7b0b8c0458799000e3e3c356c72f056d1a0e33286630aee1ab41d0c78d02520b8a061c07f0cca173c33185c108ca125c24d84e50f6e15f409481570296022c02f8f268183063402286bf0e8a3c5406184651e320302061c3a10866))) (q (ReplayFast.packedGroup 6 0x23c0008090904320842d688269f530834a524fa783865192796c5e31e59293e1a1833b0f9a0c32526ca4d149e00ba7d1c5ed0c8a109c3f192e89f3f02c40f94f9d8ab64ef27cdc80310761dbca12487f8e9a1bfc29e84a308a621fa7ccc5fb0aae19fa120c2430482171c312867e9f2f170c33f4f958cbe498c4a7861127813e4e2af867f0b86171c28e86350479364e3228d9287b70f6c1ef8d1e9f23190c4354f8fa3e245e27c6c8032a792ce60d88b389f1717c49e440d18c42034275fc1b9275d267e2f0899e9d7b3af475f4f89838a575260fd0c9183d3e1e2fa93ea9f0b177c9d54f838be24c3243cc5f12771161e2c3887892b316144ac47c78b0a1f1a4aac58512a912ae20e84aa913b107444e4bb98d9e2ee27c0c837249d3dfe03695d29efb0324acc4c138be2304a13cc5e52821099613282789ef7197c96c4f798bbe18f48084f6b837e3daa76ec5f31db93dde41d83df27813dd632792b49ee7070cae04f718ede18544284f03906e0f947814f6d8a42147c23095329df30bcc14282831df13dae12492928b3716242cd4f698a5e114c28240d181a24efa7b2c34306761f343fb4f618a86134478694d69ebf084c11e4f5d848e06fc0fd926d25853d6e86f8409081643727a7c7bb02c93d363f087df15713d2e40595a09e8f27244de8848926b14ac49a4f45883e108c9944f4387b2105279fc5f30ca249f279dc4230d46108434e855f1e513ce620f84230ca615ac2774f37883e10842fd85712a313cce2b38f0a9e63107c35386950bf2168c93e819b0ff13cbe42086389e5b1f7c77841e783ce176a795d18f22be1e4c8c84f298f06146a792c7830a453c8e5528f218ede2aba78fc63d1b393c762b98f0a9e370fac427822b8b7608aa78bc3af0c713c5616182d29e23061485e4f0d92662592785c41f084202b4301849693e3107c21089f09e1317dc2d14f078c0a162c21088110386176a77fc27d055d3bf677e8311063244a277ed123064245b277dc38f2a9d3be61b88295052e0bf48f383ba9def09f419e4ef5822212d428e4ef18c8e4cd42cc4eed8a8a4e4a774c559247d3b7632885a29773167c2264b478e1e516a3d4c7a91ac123262f4937e90db469c93493148f87080478147ad8ce222e411647a9820e2cc2343c6090c324a42315c8c313a221422e7c5f117724c322e0c5f1100a06c49868387135a23c41af449380a61b2c92843a180260054093415986660eea03ec0051ab60036343800d00fa1a8c1d080050c5618a40ac82c5077d05663d483a1080e199c777400d8f52003420380c90f8501f624987a907421eb400684070cc6174c33385c102b2054c0a4807d005e013caf7407d8b9e174c333807d052a100a249c3a1080e18ac33185d30cce0be4249817a8f5b18ac314877984e609c41df41e38192078a35ec7430d55174613392068743101c33384010f51056620387ac8077054c130400d80761af40ac8f271eb6101c2e885d30cce003420182f306ee57643e141598d7a00ec203877911920564436862b0c52199c5a38333001a0efcaec83a108052d1e77687c28ef33cbc2078f2c8d071cbc15a43ff8f820bc2060c40307750106106931e80771a1c3d48101080e00ec06080410f5a198c3338edd0f5a174433185c102be05643dc83391066219a0acc6630ba6199c2e095ee8183040434387a90076101c3d684070cc6199c77480418f6a030201dc4070d0603043d6815900761eec152815e807703043d685d10cc6174c33385c100820cd419c837707fe097c77b803a82b303043d686630ba6199c2e0877906c60a8477887bd02b22d1c020c5d10cc617040204ef18cce3bdc2004683880e199c77884070f5a030477a81590cce100420380c11dee1ef415186829def18a431583bf2bf61a0a77ac15f0f760aba778c00d1ddf0bcc2014ee9855e3b76055825e9da3062c90f95da968f0ce4af749018f76058a47ec4a3106e5692477c0ed005d234648082ed91de0bb2464c14d0f59228669b84271a650e862e885d306f20ddc1d087c2911706449c448858ede31523e2ccf11bce041c5a2477b8e521d4232cc3e507da36fa2bcc3eb185115de0a58c2889fb37840ebc3cd18bd05b66148c5f0297532c62640c398b2022e1e68dda811318ac314927680771ef40ac81f8800b00ec0a5800501b20c3c13e82d10112022c2098f2681173dacaed88c711c6101c91687c48113576406780c3054d00ee0a58407000a036418786650cb2198c333827d05b60b4420a816d1dee3bb42bc80891dd23db47948f71025a02dc91688e511c2238c46a88fb110a228444881d71dd63da404582a300763de43cb857710b21ee47bb84fd168e33dc7098e0d178e0434708877b044e17ac033881d0c9e4ec22bbc6651c1e2d2c27e81591eed022e05b8f6d025a199433182af1dea1ed4019805f0116038c08684650976149c2bb8f768af323447d64089861e0014aed88c711c62334443888f118a48cc01e827d0296036416d82d102da105477684071dee23249168f990af2222c1578efb0f6a04ac02f8ed103a20222445d5db118e238c91688c524663bac7bf88cd111e232c47e803d0cce0a8c4458fa71dba0744055839124d657da2bcc14b000a101c13e80d905b60b440b684151dda0c3caed88c711c63bdc4629233119248b47758f7f119a) (q (ReplayFast.packedGroup 6 0x59c61e983c718c5236e2d188db24fd59be1e8966d87a63122b35c3d307a231b244fc53d113d59a6624966783062eea666c74d19995996a2b849aacc70e141c5838f17a5598640283e105e14e0e29493829f47109caf04b5d96aa0e045ae4ea59cda392475288051f45227e32284270dfe227aaf0c5e30c8a1652a8bc1c12bc12ebe0588bae81f30b2407c54618c0602c413e94611eca0d0ca2a9516acbf47940fc565d8d96111a44fc5ed113d596e22c855b1f59596605891deacaf438433e915aac8f128c0839646a94f178ca53492582fa0d0a44fc59512921c1c49289af113d595608384a307ca593c4e689cf127a2304b2385b9045d12e63a084b8aca714b48e65651a3ce18e2b27c3e5273159361798ef6ac97114c49056498fbe4ef2b23c52d0a0d52a629f84a3295126464018990ac8b1f843ef8db2ac8717cc90c56418bf611642ab849692fb10844be563f88de16f2b0bc7e12c2d505e49789bd282d58f61c683871c5558ee15c82d6ac73109476e563783b605f476e56358be654b4af54b3d8aae11642fd8b3d202158ce043810708a6507c1d34ad7878e00d49f687df15ad4fb61c785f110060f949f6563182fa4e3ab17c5b1125158b649488baac5710943eb8f3ea9cf1c843de48758abe1032105c40d0aea2182033c0670412082c43a88a303151f06402838510451746360872489f309f4aef42f1871e255c94388f31f0639bc77d83a706ba0d843e0816b05e213e42e8547186861b247b24eef877e3bbc1de525b87c220140d6925b06620c74a73954ea4b720140d68e6f24b651c201ac38f035a17c4330880307ca20dc4278fcd1396273c4d688a71182208c1d381dd0fbe00d27e6cb6f24c63f32247c55b091d58a634b86a90ff1484600f8295039a48441bd549d8d1e5272b13c32d22553d3e7a782aeac4b1a5435387f8ac470a7422f86f30a45588637982acaa331a3ca8c561f8d3a1a9c40b8fc0ac3b1a5434e8724ac3736943925619854e01a415756178fbe3962792c69d08421a8c2118f248d3f1a5c34f826f04da1c94154542f8bc650bab0ac5230f661472b09c0c52c1d58460e18378a4b70c6c92d560f80d60472b06c37906e2204c185550b815a542aa2bc05928ad4fb641189ad16de498c9f6931eac1705f49a75609815e0ab2b03c27d06855636ac6833cac0b031408e56038d221a4c420560182ea0c2aafed23f013a0abaafdd21d1e7d57de79f95ef8f921fe434788169da74dbc7698f3eabdb4dbc90e923eabd717cc90c93871db9461624691e50895454e8c291530f3a46028bec79322f9578e06a82c6abc311742cd55df812a576e14a82a6a98f09b413882d0a4630abca6395d689a309cc17f9230899b133430384d0abb3498c9e0514586364512aebc2af054e1bb48d755d587520b4aae9c27d05b5572e39a86cb0c7220fc3b0536f89164dbaaccc1750775560e2f192ccaa7b09f477b918387520b428bdd14f23061e648bd47358d961cd43b05533aa662f7c1c38e34aa670e341c08bec886b011435f843516e6233413255278e6e1d82a90c6c10e4a546634c87609da71b0c76987f8a94b1cdc16354938b8a171c1ba5489870e474aa3dc7cb108151c60d691d2a8cb1a4435087f8a8b7041c283543da76255229dec8372779504634886a10fed0b0e16182d2a7fb453c8bf879723054fae1549179055d0b0e34882c2a6eb4ec49ba53c9835a52f29dfc36706ca176a9decf4727314ee63e69206a7631a4c35087609f5319847d45385a70a4a6a9d7c45d09394eae2949566a7530e046c340f9819203e29c9c11128e14e2615c83bca70b47c44e4537f8f7205829bece2107d6376a6c3c8031b0d4dd636487f6a69f0e1c402895711e639bc1ae87d705ce0cfa994c4610a454c3633284590b354c1695e9398a5d3101420a523fa47e0aba96cc7fb2179487e40986a9243d4ad614382daa4d71d5435552519dfe09f491fd43d016533761c38cdca473116477a5235900a524a8f8c9bd0e0e192c2f187df0b2a47c4512522d8a76109c9d4866c915b200c456521f88b24d0477a89bea40f1b443fc51fd8a3e148c22c8580a323464493f51f1897a21228c8c5f526e945e6037829ca2db52543fc8301077544a629d8d9ca24709b419d50f38be20784412807f0df60ab2718c687109d2fa65f48387071a38c25f4cbdb07022fa286fc3eb2a41363e97f92892a550f761f083dd1ccd0f6e6c783db1a6143060098015023940462fd8557206d3f5e879867d22ed3f5698288249f973f2c86e4767835a200c3b38fcf96de498c7e74411835a0e3c1f284112732272c4e7928711820e9c098822e9fa743ac33e91649fa3439c33e91609f93465c8608593231927167e490f88c131824a44490f902a117c8fb4767871e17c44d688a710460cc477d441190060f942088767121e18644e24fcf87ca3f369e08619263d3f2e33e914a9f9319f48bd4fc796de498c116861927813e8e7d18fc707021bfc7364fc78bda191421387e3294d3f1640288031ce1391e3f087df1c8d3f0e13e82a69f8310842c585da9f7b03ac077802e9f6f17e40c9934e9f6b0be47d9c1bd02f53ec62e2947a85171ed414582ae9f5f09cc137837687b70f741ed4fad893a125c51bc6c5246928962c186451251209e51b8a39005d02465138a25005d023e0cd94668003) (ReplayFast.packedGroup 6 0x199422c93e725421d6421d91c0a5431aac8f392a0a70f128c9c2c10728994d6611494450c1624dc4af9358a6cf22fc5b7893d12be55aa98bc45f13194c2e17f817aa59b14bca0c95b2a39f190c8e795f0a58b4b142cc525b88be176a0d3c1a717d548661e48dd08b8b1714a29502f837a06440fa4c9b8ede326a7e7c1830b313ed60d6838d26153e7e10f84cc944b12fc5124ed3815e11b22d4d27f0b5217d490e42778d7209da759c38f17793a9605082fc9773015c5dc496d8a8e25b2736c5470ce539a61c78b7c9c93170c28e4e45855a4d9c153496d92be56ba46bc96d11ad390e2d1938724fd18464019316874f0e3c0d685ed0cc2200c7e783e5236a26b4453931f0c2220941d3963f117938ae0c88fb4878b180c0cc969287870f141e18c4887bb0f941ee4c9f82fa4a8a605c18726e12b5e14382d0913f09cc13883b688df302c45e838f24b63e7a236c5672d09082e03a802e811f5acc04795c5103221a401a808f0ada02acb5b816481fb1d7416d408f806a37940478c9f006a198432596b301fa390c10585830fbe178c56b8e49113e109c7368ea50b2a06e44028943294e253c229846f08da02acb198eb30892157c8174ad78fbe17fc3258571015a391463c81f315ae38aa722c0ad0ae2178c2c185ff0cc206e440293d91c8a1bec9664e499c86327cb5985ff006a325cb5f8d5b051709f4b30420b806a023c6f440fd993e5acc325808f006a15d47218fc51bd21f7c724820b084e529c37d80ab055a058c0b282af018a51b407e828b0f7903f6b1980fc9c93178c3ef8fc50c963914b6189ae9c8b02b440f86fb258e175ca78420b992e3aa473482010415390e64f96b30bfe3e9a720cca507aa3932604c4530a4e11ea5ffc803294d082e33088372709023e105803517fe30040478e4307aa32625ffcc9f081a15c401a8bff0bda378a5ffc0350416327c40c8bc1081a14942b885750abe2ffc720808f2d7e39143a686ff1c9206647698c089c9317cc90c949f1813302488b4e4587aa3922720c8191782103429285710aea157c3258ca1192e326c3a686ff0946114c49084251e7e3b740cc819b1da63026a1e911297ff192c2f987d70fc2486479f842517fe066c7208e492c9639125ffc64b18122ffc601964b8e9a17b437f84a32c95327e64f96baa59b529c4d68425129e114424b4c9f993e00d4b5985e92cee25843838641259a37a2b61c707259b4b340be94669c570f5471556b98d961b2493e4c9fad72327c01a96c187aa36aab5fc3d51c815ace10596b2ad73082c01a808f1781327e1058035193e2e142f4967712c6255c2fc85e9011e31943f092351f4e31e2b58c04f034125064a088c30451082eb588201035a082c8eb936d2596036403f894316de08a4080815a841700d46f496b91032082ab5ec4b30a3503f613e80fcad7700d46f556b9806a33846f54c9f806a327ab5bc0f11ab533863348ce0ad6b0f346e856b3806a2f02b58c035189d50c62519430ad5f06e411856a5ad4a26d2b56c9cb2d57255c40f56a981560592b53d3991fd25a32b52c9672d1d5a8e3b493e0a47b01dc91e56a18fda4fc2948c6412521363e3208d8ead3f01ac0174a698bc629a2b4ec7df113d50563259414ad3715b40b2568b8ed23e5a4d4c0df084e26a2b44c5ff2d113ed610a8fb4a8df51bc2785661815607ecb2ac2af054e07041a75633814a065c0f955838ad6103277ac5551de9553e0498fbd02c13eb61e996969f3f06b4b304035806a101c670c81910c52c863f687d480870f345df4035acde0c3c330803503a217fc13588032c9e27244e5870712ae5a6c1e980671642160c2f186470fbe560c2ca8043103e05f446c81f7035216f42348f9f18f52c861e98b21081a315a590c3d319c22c8465a4ce18ade2dee2ff8651033657ac8f281f2964315d42ae8b212caa32f21f0c3c7192909ae1e98c5e80cf194c2b4867e80871f7c32385e30b061984402838507c206e43e094ed19c226b420c804316de23c44a78c0b045e09ac0334ad7832e3eb42eb81fa93bf0f4c62b441185720efa01ad66f061e101c40c963316f6553c4d28ad7006a104410589deaa9f5a745bdd6332c9e273c46089cb11e64a1c1f288032cde0c3c5bd838f035a4fb401a954f263e1f5c135817d04024a8c5114b7bac6659bc203881916f65a84b45969ead4359bcb198b7b2d360f4cb508b8d081a15745c48b0f2caa2e2ab50d66f2c662dec203881904165a7a5bdd64f1396255c4e487070bc6191c3ef958307a61f040be8b81264609f45bd569f87a62e32b4ec3d32d3909ee35f827aad3b0f1c5c15633ac662f4462f838f035a3dd470d5633ad36101c40c840d041614942ae856f2d3a0f4c5928cc32c6632c2b4ec3d317295a6e2039244ad330f4c6295697878e3132b4ac075023958aea9680f689931324b158848ad2710fc8f2952d2ab2016ab48c3d316f951d62939474acf7257cb3d91b4ad1f17a4b3b56898ca65a22b46c6472b055a26b44867ead171034b44c56910c15a1e2e48638a3770e3c8dd568581e205927cbc6530aa23e5c3ff56838aa219fab40c571081959fe2ff867e8883110479f5419a832258ab3ec0c502c959ee305866eacf31fec3198623292a110436484eeacef190433756758c8236062f48d80ac6706b4b195673830a4afa9fdc5af27f5))))) (q (q (q (ReplayFast.packedGroup 6 0x33c163572da5ce590ab88c06b01665b1e00a8120ad8716bc2dc847cad6714fc00441d38bde16e40e9847c8b4b17e42d247a98f1a20644308917174e5acc3d48cd8ad675b0c59896b32d8e3572b59c40d2672155cb5956c7864e355c8f98c43255b0f346ac47a98f1a20dca2286512d86103459885250f523e6495685511aba1da46af93df0e9a27344cd96c68f5308943c6878702461ea215fc3f522de0bcc1db837106760cf414b829525ce1fd43f682bf0d5545be1fa8ef8a257355c6b4971119b144968959125064245ba895c311063244aa7bbd72d24d23ddab96c5e90ce5142649b92630a115cae1f2883710a20ee498f57298fbe4fb2b93c5f1071e208ab92c51b0a3e118408e57238ffa3c243fc5721816e038aa55c36b29555c7e203966317b90d864058360ae3b18fc2a18670ae03197431f9480a8db05cc0cf52f3849606fc9ca971a9f2702c480848558a9251b2284c50b0a1216dc9f74619822e3e4c12786210c4a14742eb823c8c0f14dca00895f2e02181a286c22f045a16e42dd86170c32143495b88549283128c29681070c9a037c1008229128222ec45f892f112e4bcab8dc1bf0496090aa09c47508654d261d48788a6671a6c14e50a3a17a0cbc85147c187a6310a1b9cd5f28262cc49a488030be2192c3e08d63081a17cc2b7855d10ba35746b08d5b010e0e3c99984250b463cfc0be87d706e60762999c0872666037c62153498ca2358c3e0c7c12691504e3b2934990ba356a3e0c7df0bc600d41e387c119b11d962038d6b0eca35a40478cd910c215d42068d630bc60f1c3ef87c19ab247cc3e08d568ecb357c42b8d670eca1d34a09910d0a7a14ac6ae93491ac14bc6978820f1eb9504e6b38d5f0e9a35acb8c855f28263582b8ccd5f1662359c3b2874d05ba439ab8bcd672b8a19fc6b597159662154416e8d610f0e1dbc874571387b20f7c8d68d58a3c31cdc8f0571199ce35aab87c2531f4d537ea6f833e9f5f190c33747c18f824af47c04a7190321e34430491794e220dc32f85ff1006245c6b1840d0a4a3ebc99c85511aba358437f97038ede502422989cb284a524630794909f5f245c6b196c30f1a357c3a68c430eca357c7d78b30922f191c2ff87df1ef6178c0be8f731aae5c0c48b8cd8ae07200c1f6929b277a272c3a689571abe207c99c86ff1ab95b0e20695830abe5ace6af943b1ac151166b18f7b0306310a956cd6702523e5c6af87650e9a310c7d7c0fb25591ea63d48d610ede41fa2dac3e50b692b0e56181c310223eba2dad26316de16d2a00c93716de51129b3c8bf26ce24f42d5850a8c0f19c433986072e054e063208670a3a34e044af940087bb1fbc2fb91d087b70f741ed4f93849e3e4a068c63501a1367e2ef8d9eabc70854b6154638bbe5aca7c4c81328c51cd626c87349b2717846c94883841e3e22437c7412bc518361b183a910de220c16340638c1a018aa48c5ed29214c6e1c3931aa53317bc94c4ef984da3be28eac64923a955d62c49574aaab00acaaa4f038c823c0aaa8c5332aa153462f194d09b37178c6cd54878bda521aa51c65f29453c162f28f04a667149c999570d895e1d0ab85c07f0e46126ab84c101285b11442db942d0a455c1e32085eb12c64a1c4b089bd10925bcc19892feae0b08a40838e129e3708349318b6f10763c6ab7dc1071c215b9e3798368a8b706e4b735401820e14dcb7d86730c16181c2d5822d2802516ab4ac0cf2d295c0e2d78940ae03182c3384941820e250428456ff82fa268a2dac22d045e18642da56fd8a9256bab7dc5370ce24e044af56f99066514e3dd87b509e526de386845b0929261629b81070bce2614229895f28a624dc4db485396de498c42888530c3208aab7bc6d10ff94a2694481daadeb20f441f8b4723ce203c41956f3864a2122268c30109a140fe81f813721095bc62c7858d06113dc642985b71ee15bbe03f935eaddb117c28e5329895a4ca2b75cb47055d5ba62f581ad07da202c43586870c1646d2b73c80b23695b962fb92809b1f17ac6c754838c824a6c2a69483139d5b8e3ed87e512a55b8608e851ca70324dc5b78107045e08b42dc9380adbb06b411756878bd659dab3dc665095a154cb4387feac7b02c4b6e4be3ac7a2f5c1c08be29e1b3c342664fcd8d0e06b42f488031f9a59ea084c1090ee64dc2b6fc1a903f148e62ad9238ada71c4cb6940f980a203e2b6ec60329aa07e2b6dc27d06755b66a2a82aeadaf06b496d56d584fa35aab69c7090d555b4625880d6ad9f1d7427a84af2bc60b5aa70c58b29c15b363ae84f4ad9707ac15654dfa9be0ceab64c54d0ce55b1e37f87a2859b070c16656c581324cc2b61c2ff1f65448e1399122a3bf026c8ef56bf895a147ab5dc7e324695ade0d68efaad6718f42ca56938b1e1634186568580fe07e296dc38d100617a432092daaca3154ca0c84210ffd592e3908494a9cb12b4a7254198b12199425685532b72506296fc66525bd1d6622185a28ea7199425685532b7247043ac87532541582eb058962a6d71524043936aa88f041ca23563f8e9a36baa7fc17d29fd51160839444a53b021c94e5445a88a16e428554bb8df652eaab5c971121155a63ef881ea9e312b42a7948ca8db021c0a15453917e2dbc49e895f2ad2141aa26c6652b724a82a0cd5b72ca14f662a984ad2b72) (q (ReplayFast.packedGroup 6 0x481614e9204af5306fcbd457cf9c5600babb3c76f26d14f7e29a876f2ecd0ba61f4880b05d24c527cac3e303624ac47ca88a68c2b114c298876f0c2a4f7ab5bc17d2d6d0ba667182e8a4e715d420642e983620ba493957cd90265f2e1808374af93066c2d357c785fe5dca6cdc7e3100a0e046cd562f83365e72a04c7f32c853dc693189370ede14e47b848958a5a2252776c837100614ac25194090ede3bb4a1253e3925a133a776d62f139129be1c78a6e926b5024251876f126a3bb44e6812d27c55f160c18f7aaf8706b44a054f388a61dbc08394f32979184eaa885bd0c2652f2ba4c4a3121a5d22be0c2012eff5dfc97052978bde4a5aa0fc1070a66114c0d6941f25615efe2f7941b810e506aa55c66906e548ae137826d05510f0691594aa83fb07f41e057b98c8e5ee2a85c7cd2a155ef634d881506160dd2a03c049280d504e062919a807300e4a0957bb815609820e7c023005a073c7e057b98bc21662bdbc22912be16bc33657b58bd62ce2a0cc65528315ece2ac948caf6309448f957afae4a048abd6c4e126dd5bee28e878aa8531b14a1455e58bf249f21ffd6fb19fd05ae0b583fe96d31b74af244c3898604e45b457ab88ca02cabd4c0ab237150fe12a808ea637066cb2148bf83624c6a042c8c313a222fc49e8107287d00460428010a97f52fc6c957a784c609840df93d6af4b4e6c2ed57a38156056a285c4530a66142ab22d6451b715d9ebb394d6a7df178c6c2c7df100636127b4d3ef1ed15e860c18596835f097c047405f80be06bc0ed579f8fbe4e82a5fc943126e51d29fdc24d08294f761d993dc9f9f19247e74efb871e4fec77d489581be4e1c44a94beaf3b1fccb72579b920a0fbabccc04701665e5e00e80f6af2b10949f957938c92060c11157918a664ed2bc7c64d01be594a9e2d3c502fa07640ed881d03a55e36973927eaf17080478157898c0a4bc25bdc25716f535ee2f687df1af55e1e05281f8af0b1fcc2d257838a923672bc0c07f28b15dfe9c388b0aefb06a40fb574f841a4a42aecd5d912855c6e0de9274ae3306fcb8d571784e609bc1b854138d66504a6fcc6e10e5e5d3a6f9cdf30a7a149c7074df39bf214ac6f955e58526579438057158d821d82b89c655087213baa22c0df2982269a982c0b123b949760de819124e92446488866ea42745bc97e51bb87ea105275cc12b03b5359606380f6993f09cc13883c096af34242138d0c94e306fc11e47c1a09604ac7fb40e7a426039a3d4cb570fbe2d223b3ce471d721f9c725446f890a01c423143a39ba233c41f38dbe86af0e8c1ab8dbc86e735941b9846f174e095c3e0446f9aca11bc66c837304a21f02237cc430f5235a40e8837314c629840d682011ad64d746ac846f1ab602041ea92711aaa0afc6ab446f835a4d746ac85f10ece4fb41f2846f1aaa1f5c8dd8c9f1aad245e1e98d5a8f53216c3e0476587f649721b9c7651ace0dcc32987a91ad217f442d867f251e35acb8a8d5a8f531d946b389170f522e9a3b2c373122e2e9c033885d10ae171c2f98d5b1ad635a46b18035071e200c66c8a692e264c121b9c917174e1d9442b8d6b06e635a23b2c917174e1d946b48d670f5335ac3d494448ecb1d9442d8d5a922f245cb8b8d68922f29c448b8d6694e321743e0c7c11ab5245e53889171ad55c5e2ff88571ace35ac48b8d5b0eca194cb8b47658eca5c62bbdc5ff04aa3e9aad4c1172b51589e108823c861b005c18654b7808a52dc21950a3a1460cc4b135121865e4482bbcc31d2249463601782fd271144ce3be948ca263463489986b72261463635f86b9231954261289508aeef06fc1258f5eae671dbcb9994089ddb1dbc29c88371dda26549b4c93724c64da4bbac5b710995dce4088374aee317ac953576f83860dd2b6cc0a5032e0a0cb6c56838ca65a0abb6c2b9005d5dae34786ed0ffb1ff44195739870e4a92121d73904855da60d281f8a76f17a49db53b3a7661aaab9bc5512d7d5c6e12585ff2e6e5c6a92cc81124b15cdeb9b823eaecf14244af57658382026c8ee576383620e1c0ee52cd8bce114c9665761a3ca390abafc65123ca57aabaec0ed01e600baab3c5292ace5c044af54c58832531235ec58b0b1a18b431786bcaeb75d6c84b8325213d5d6e191833121f95d66362844caeaf10342458edcaeab1d742795395a72a100aba9c12f20955d463c9877aae9f0a4c00382b6ae9b557c7638496a207462433e91029b330e0c6cc52b18bde4ac2ba5c60312fa00bc04d8496ae93250c6c9574780d64aba954c20f047916ce3a684a30c9e1dbc41b865f08a64aa4a1289390b6624bc494821d099d4e1e49b8b6f04024e1a30cc55f0c31542e19b919e90571b0c41587f89e3b007c0128120843305cc10c428b9e3a094c05686032e1e47740f981bd2a1603bc14581a4996b18f431f864319693c760568f1d2e8b09b413782a69e3b094cb4097451e3a217aba2c253015a3edca858fbd03824b1a687c3d51a1d5d0e32195f111662584338574187aa36d2a85c0ad04a605942b8950b10bd59d63f096748f5b08043d6573f84a602b40f951f9849e47e2ac0d71d028356040a042b38566489c148573d9006201471a573b879a3122b9cc6052e6f07ec0fb806b009256c2b9ac58f0b120692b99d2b70a155cc60df926d047a058c10792c2ae5f) (ReplayFast.packedGroup 6 0x57dc51e51258a5e278a890d12522420c948925469a8d252b2b5dc859154928ee320864f147558f642d8a90ac132bac12c89e4ab6756cc3388a090a4a14d44f88a10abef15cc4f8483b90761dbc42855ed8ede4272af4c7f3033d57662fb87f30b4d52263f98e0ea88717e42d1532d8bd205f4bcf531d8bd25e7a935c257237547763288f309c1f17e4be4462f9022199c0e58fc08c5318bc31485da9697179c98e4b37835a5efa4cec75b24d5166e8ee860326590d8611d960e83af104c24283f7018626741b083f707f20f6459b81d707b20fe41fb8361133a2cdcaf483d907f20fdc1b0899d166e20e432083cd1896202cbb895a116fa166c6284b378c822d0c6de8de11bba15344058b3694c3066c1f9459b837e4c12242cb4b2bb2522440c8e0f07f20f64a218a61090a075c20685572c1257b46e1943b1b89121620685fb0cce06fca2792d1090a1234afb859aac132f14a1d8bc6abdb4e644e586510bf622fa530c99d07ee298462d54439c1e2674af48e0f10722d2caec948907f2510c6e78e1b1c1220142f186470fbe1d34778884902fa270c4e0894b12ae165440f8e6f084a1becb1e8bd0a887522470795d907b2510c32383cd0fbe4ef495ec74d18a52d2e5a592bd1c1d57667078b4b26724af61e68c5096972d2c0eb8e0e96972d2c4ce83f907b257646e592bd10b6373295ed39910064af4ab455d9933a576470795e9879a316aaecce0f262a272c4ab880b169655a4a44ce0f079a5222ab4c5e10dfe55a2a44c85b18b92d2e5a58e0f28870f3462b4b4b9c1e26741b083f910b62d2c6e78b4f1c4e3894a21832717a1510e0df95c1033657625a5ce0f1076216c4ce836107f20f64af493992912272c6e58b4b250e57b4a218bccabdb26740df95c10336316c1e48db6abd30f3462e5489881a14942f98465273217b440186ff139618444ab8923103e1f5c79f9643084a015c23c847f08a601fca279489177a021c5a05489870e2f1c2a895ec9c1f26741fb83f907b236f46f08ddd1016216c6ef93971396255c7078dd30dfe4a942f68f830702207c5df8da90fbe06fc9688dd89c1f4ce46ea874d0c964ef43ef8dd9081a50ec2ab8dd6933b21744ce4ddb825a3f6a6c2cc5118a6109c62b491f834a004cb63450788a6109c2518c09123e141a499c933099526c61c38d84933b104c1fb83d910b226746f08ddb276e377a4cec9b110b226740df836107f2383c1ec81d725a220ec982948918ba2c5c62885e910061904bc15489a9123734af48e18a5a3066c9684f5d90763d72707c3d92bb2383cb04960b87963122b04d315139e259c1e4968f1b71576654b8c5ea913190c7aed3c124d255b24d8c85907ee0fe44d84f1f87b24eda4d8c99d07b226c45e893b7179d26c62f583d91362544c707d3b71b9926c61ec8dcf18be389c4d88aa09c0b06c440594889bef1f9c6cf44fd90165dc45be436189fa0fdc1b080c2933b0f3462c436186c20fdc4ce8a6190ba26ce1e68ddc933b0d8442e8c5a86c30fdc1fc89b3133a13f412683f707b229841b0885b1be70f346ef4d9b90b638621b0c361155b0f346f04361870e17c40d883d9106e517c1ea861113961bec37f88f306c20dcc14682a92c1209f46d64a6198be202ca2f89cb12ae216c62e85f1070e4a946c28c512d02315a4cec99d07ee2982550cde1152f0f246dd4a9386fe060484b44fd933a0fdc27e8a61977e0f345be44fd87ee13f42f58a6107b2544a53ec5eb2a2526c60d88387234e582c4d84a6187f20fdc4d9cdbd079a312a4cec3f707f20f644d9899d14c22a5c53e8a931b7a373c6e68a811076200c2f192f10bfe3c7c6e44a9394c226cc1ec8a930c7a177c550880b106e3672550c24d14c22a5c54989b31c4e519c0be88c8952726744d98df7049a366ca334a7d94c206fc12692c713660fdc1fc83d9155a29f45428a931436202c41d85e10c9236746f98aa0952f29840df824d258e26cc1fb83f907b22a5c5568a7d150a2a4c50d880b107617843248d9d152e216c5504a97849a06fc93a817d133a298496389b307ee0fe41ec978915022a245578a95143e202c41d85e10c92367455186192b8a2a5c54e499d849a5ea41fb899d1b5237ee1ea8c4c933b26cc1fc83d9133a373c6e68da71076312caec92f4933b26746dc83c918b926766fd899d1bee36d24cec9b31bf63124324899d1b7537ee1e48c5f1366178c98a92bd2d7526ce6fd824d037e49b41fb83f907b229844d985e71c0a371c70d8dd9101620ec6ce864318ad38160df85f92bfd26ce9638a93152a26cc6fa4dfb849a06fc9368df715422a8c4d98e149bef06fc6f9c5ff2bfd366e5518aa12f12387c71083d902fa5a9a54bc6490b0619745448aaf153220dc103974894c306fc12692c714c237cc54b8e051bee38342938e0301e20dca54dc5470a5e383a54bc24d037e49b49638a612fa22a5c29283f92e62044cb5492c72fa22a5c4d9814703e607ec0be804f0c0a00bc6fd8191153614bc6e08df51b3636b254dcdc51c16366c6d84a97952614bc54d4a618a4a06fc12692c70c32045c11e8635041e14742e184211eba2a4c550853b152e05840788a609c0b149412696a89be714940df824d258e1034ae295c110b621740be8df31c0a38247038f7b1c015f4654a852f153937ee6fd852f1c210d3e153834f055d))) (q (ReplayFast.packedGroup 6 0x2a9455781b51539181e555852f90b212a6bf28a90894b01fc37d9306885f25ac44c813e885b3c8c847434b95aa0f4c51541b58c7e23f2006caab001a06d44ed41bb942a3dac51741b5953a2aac0068669069606d40dd842d04c210bc520940110b25e7a217c00d037619a40da842d04c2216454e89850c0d10b60da8a48882f202c25243598bce544a0ddca9d036a06ec011800d0052047c34e8f271e0e0a748368a49150214dc839834d23a106ee0838a48836b0f3c0068a9d0052008c0df81b502423d7a0dacaaf1ed614dc3348a3b0ce2257c93186670c0a06fc7e088010c5e107c41b884f109a0f643b797a7149a040430e81b50376493c5178aed1e12066c1ea8ab48377006c0168029004606ea0dac537003600b40148023036a06ee04883d3158906d62ef8583106e19a451d867112be498c42687730ee2213c49b89630c0a197420b924f13aa2ba422995c3129e12a41ac81b5037610b47bc92cd02fa5a12216c42d085e21dc9b896e30f8d0d2e4fe8aab13a6003401183cf0a5e00a4bee85eb153a14dc3348a3b0cda258c943895f003600b479081a1001a008c059865d14961e342bf8a5503622a7c2c18a571462114c04392b1129e0d2c80f4a578362258c94389610e0e257c93181831f9e4a5c4218a1715f1295600d802d0052008c56380911596021c0c18fec9497006c01681a1004602cc33480291496372c56380911596021c0c18feb10b2098a525c5eb0a6e19a451d866d12c64a1c4af865d003600b401480230362292c4138a310b06114c4a7880b1481292e0d885eb1496060c57a8b0525620e0c42c8aec949706c494b8d9915ee216457449d3955614bc2f58a9d0a6e19a420f84210c0218743178a3b1e4219b44af896324c64a1c4e98a3d1b9629540d8970b03b5274e2f58a9d0a6e2aac334852f0c0218bc5258a3b0cda258c94389610e0e257c931800d04c6101c79082252faa295c7b8876f0bd6105c00d802d0052008c41b93ff142e569440488070122274c56583ef094e3f3c3f2956a94af17ac20f8b0714822b440c18fcf03621f5cb7781da949b372c586924f15dd292e29786010c5e18742f58a9d0a6e19a400d802d0052008c51d8f210cda06844af92631496295451e8091149a290252ac61d03062c145658abd149b1dbc40593fe94972a74aab8f23213926163b78aa48a5f00343348a9d003600b451d8f2104ba0684297861d130a285452c8183149526162f585370cd228ec336895f16de4d640d694bd040228f43b78a408a5f17ac29b866d12be2dbc00d802d034219a412e8023016614bc0d694bd130a0804518452f94ae285452c80870a5d285e3b7880b109918762b289f08a5f060c7f544a58ede3da2006c00d079f5f54544400d943e29341e784a50c0a5c3c00644a59e0e18740e18605083e108c937959703f10036526800d079e3c1c30e8f33083e108c0be84a509e20364be89742894b19a42b68864879f2a743348a171476003450f95b312c21c1c4af83cf04be006c0168f210342293455784a50a6a5f44afb8aa4894b12943b796ba894b214c2848227153e27f42ef8fcf094a1f5c19292a314f10f3e00d802d1e42068454e86a30d3a0f3c2b68781143e2abc552876f213a5cc44fe43cf803600b479081a10cd2003451d8a9d0d461a74297878114aa56cc4b0896311664a1c1e785352132443c3b78abd14250f3e50883cf16092956b638a41147a1dbc887452f9e4219a451d8a1f2b6625844b188b3250e14bc1e78a9e8a5f284cbc58859140d0f3e2ef8201035a5e4c0c193a703b60364080807f02b9003650b8a4d153a006c0168a15001a0f3c4f78f2114b206840c18a4b2bee15b452b852f2131292e52f8a9d0d461a743c095ed14b90f3e3028fa6801b285c526800d142e2854526801b005a094c4f78f210bd629640d083d503064e8452587d72545003650a866914aa097c783800d079e292a526c669153a006c0168029004628ec52695e92d8e290404883ed101620dc6ce85e72fc557a65268201155e49c45404a4d8cd228ec50b8a9d003600b40148023142a297c526880b2bd22954bf4885914b95fa63b793ff139e259c8d3866b13de3ccc52b55e990160f8caf48f3314ae179c95355e9942a27bc79081b107062ccc52c4f21883e006c01685f70caa49f4af48f098caa3c2250bca9d142e47cc54097e5143e3c8457997e787ee1052790c80b106e2a447b589fd234e257c931884d1e425aeabf2c3d3143d5f8e51885eb1e6627b250bca17049a5f863348864942f107cbaa824d1ab6107cbaa83d3142d56ce8d395b2abb3257c9318f80957b0604aec8abcaf6f107c211856b0ca613c29b3c2132a114d660d681070a6e4d9c9ac54018c86080429b810726ce5004bdb57df8052008cbeec12125c95f6e2f489a701b2574abecc3f90829430e33e90c2afaf13bc278876381e21d8abeac3cd143d5f4e51c8b4915ea021c44a57c98fbe2832bdfc7df160d5ea63ef8b04af3f3c84586578993ce3cdc5845193848e06fc9635117a32619f488b40f5883e006c211802901e95d562b680f12ea95e0e2b2875d2e254bae1278575081a4bac57640f58ca615a427780f509e1592e20f84210bf615bcb2540f58eba03d2ba4c12104795cc60c18a9ea45b177c91655d9883e05f40c195d9160d5b1e29785351462) (q (ReplayFast.packedGroup 6 0x209e2f68434810b041cb9980850b7252f23b1c525143e0244100800d153a15ec3b181ad104e52f4be088c310fe2c044e893e0904f1974bc489e513d2193c77647638402275cbbf8a0a81eb209c0068a9d01220f3c50f80f50ec61f7c01182250052206442e8f37023e17ec33186a30d4e1a7434a88170f02073c12b93392102447443f8761020e446c3a689e6904f003454e8091079e287c07a87630fbe008c112802910ba3cdc08f86a30d3a49ac3c0882713d222dc50948278fbe209c4eb97c513cd209e08388b721261dbc508476390ba3cdc20f8f3f04022c145a485390ec62b2c9358b07141a02149e447638402209a07ac41f1e7e024450f8201079e003454e80f524d61d8c5658827a4e22c1a3b1c00d01220f3c50f8a9d01ea1f7c12b885d153a1a8c34e87811e46447207ac41f1e7e006c01681a101ea28244ea8af5030622dc84f825913c503d620f8f3f104e03d442e8c132f521bfc29887df15f628340d6834b28362d221a5c6a30d2a1d8a07ac41f080e108c3518695069624ec329885d11fa1494beb80f49277006c20f8f3f005a06845058183116e582484f48fd8036107c79f802d03422064b0e88fd142206b40c1936d217e11d486348fd8dfe445a1a5c41f1e7e206442e8b052c3a1bfc1a5482788a6107c79f8c130cba149c47e893b141a5f4c12c91bb1ece44445658575100a0e1c4138acf135a5ce249dc5270036107c79f802d0342109c9ce9109217e037c12c818313ad23f63ef84bb10321a8c34a8a0d2fa6096442e87612f525874964487f95fe1dbc58044358a6648921a5c531222d0bc65408ce7155d024604897d5001a0d2c21a8adb15ce28ac50182f115b229bcbe288fd15a90bc6bea8091153a00341a5843515b62b9c5158a030be2107c79f87d705e25f5421a809115b60d2c5018a49001a0e3c1c38ad5157e213e12897d885e30f4c7c68ad50ede23f2048c93b149200a4011809123e6213c97240919492084c01480230122261417845dd8fbe3e32178c2f1248a0032048c2f12fca2a74bea800d14920d2c2ee80910b8e4a3c79b8f232fce2bac577887f15d10bc6bf2800d14920d2c178885d140e2b145178fc5070e4baa178c00d14920d2c10985dd0b8e5f5404897e500ce00a4011964b05e22616090950885e3006c01180b3005203dc5038aeb145e27848198ae8812306a4128898501220f4c4f64091883e0e3c0488a1515a23b7479f880529fd024600d802d0052008c17883d301210bc640183d107c63e0417889ca930b094420f8a07158a28bc40283871eea2bb476e94ff1e7d213e12781208bbb29241a58667001a2064b0f85dd0bf617ccbf2884f252646b45038ac515da2bcc1ec89b0909f093c12889e1140e2b145768ae9145e021c0d8936c81eb14c4427853313ca03d44f3434b9492199c0068819037e0d2c49d85ff264a587a49dc43515450d2e52484352faa2b6cbea800d130a0d2a30ac93b139618524c2c1bf0cce17fc7e088190d4e1a74573881723ba3dcc56c817d1ef623f642e8ae0886b292451897d5086a3dac5444435afaa10d45444827900a06c44a74435886a00342f48a9d0052008c1fb97e7049a209c4ec867312be258c943812125ca4f5c4c288fd03522774bdf800c93bb114c2f4865d1006253c2c18a9e93b314dc8924985904e5f9c126800d149a295451c4827afce093401480232fba5f9c12683f7042610d40068819083e00a4011812127ae171c52b88270046006c059834e904f0ce431192cf02b20cd42d34339a4fa0ce42d14435879e10d42fac3f727f510d621a800d1032209c7a685f514ad209e4ec84350fae0f3c00685e9153a107c00d802d0052008cbef88270bea16842d3927d02fa18ec52c866d12c2258c4978957250e27744c280911592128c06f952893bb17a4bb189dc94b314dc29489e4904f10d400d802d0052008c52c88270fbe003252cc3cf13b210d48d38963250e255cbef800d0fbe2b2c7c188790df601fc77f8a6c93b310d400685e9153a275cbe485370fae16844f68a0b0c82128c9d580df12c2211c6bb4435879e003440c89d90bea295c4fe83f7082a00342fa83f7042617a43338a9d083e006c016802900460934bef843514b20fcc2d180f70c764b3c337833512c2258c49789571cde02444ee8ac90a6e128c06f84cf14ce1d1416d4a59903205f419c961f035229645138e05148129662f491a710e6258c5688957250e200c0ed881f00fe4d9221ac5f50b2211942f4841f003600b401480230b42169c93e80f70c4618ec0ac866f12c2258c49789571cde02444ee8ac92f1e037c21a905a94af107c00d802d033e58942d349d9879e003454e89fd13b2093452a97df1471295600685e914962fac4b197df12ae39bc51349d98bd247cc51c863d1496295451389d9100a0e1c29b8d8094732b2c4398a3894ab4a4c2e383f72a3647cc2f4841f084218f45258a27100a0e1c6c085250a6a14a424b8495147a28cc0a39452949b003440c869513da006c01681a1080e0f544ff8f6504fa0202525c183274128c6670800c942b2bcc5838a4114de284a4eac7df15e9274ebd3951a930b39bc8e5976291fb2bd45188ac7286a282243bc2f329bd1d8e79c87632f6d213e296852713c51876100822c8c0f14e4042400d801a2aacbf2963d154500360068a990c0e) (ReplayFast.packedGroup 6 0x1d42557c015058d2aae37982a8954b0d8c9bc4aa38a2257d254fc23b029a096a54cc67d10c52a562c4858f0b9a16fcbb442d582aa0b52548c7310f092a2602484a88b17011c2c5858f018a5a7a540c65509e929e65dc96c494c71a3c3488782949317849604a1f884e0f4c63344c388e6130a509c0cf023927c600f80250239278ebbc912093b7428c1918321064a429a4c7c73124cd209e147922712e90ade39780b9031a489c15b45b587623c5a297c813131d12a60ba81a081bb12a429788630842003421184a9154614bc55585b50a4a2abc53187690a4604042f486410cda25ac44c80dd0ac2276c2ac8a950aa62a644138a1f079a54dc54480871ed627f2413c00d01ba16d42b084230842008e0148023023a5852297c52f01b916d62548aa301ba16d44f18aab13e22a542a48a1313b516d606e8aaf09522a8c4138a91001a1084211851b0ed21474080883714c62aac4f88a952b5e257c93185b51f0221445248a8107b20f7c0e58a8924b20f4453c4a638c8217a48ed93e0904f209c509c00d0846108428e811714920374557851b0ed204042548aa3106e278c55589f1152a179c50f8faf274e257c2dd954c93c712a45518aaf001a108c210851b0ed217a49f089cf12ce3ebc50f482781ba2abc00684210846146c3b484a91546209c54a89f1155617a4b3b896da4d24f82413c9db09522a8c06e8aaf001a1084211851b0ed25bf44af885924c64f8455544a981ba215c00680dd155e2aac40184210846157428d87690d2a20dc9f089c913961c1c4de895709522a7c3ef864710921d1450985e3103e2a6437d83db167a2a52254c00d01ba2abc55584210846157428d876927c2272c9438957083e3cfc76e91dd10ba1f5c0be89fd1df62a421edc7df1f45037606e8aa5001a006c21186a3084200a434e869500461e0c5178a150a3604744ed855115325f9454882510ec20f6c50f40dd954a003421186a308421a7455180dd09522a443c18a2f155e146c08081170ab6292454a85b512d912a606e8aa3001a108c2548a49104e156c7ce8f0b020227f42f581ad274e287a413c4a91492037434e86a3154600342118421152a179c3c18a2f155e146c0a88555153218fc43594cb150246ec54444a981ba003408b8a2e81bb003421186a308421a7441380dd0b023ca206ec4a9153a075c34e86950d462a945518827152a278c4b18957005228bc0808783155e298c06e8aab0e4a1bfc40192a5157209247b59101058e2a241ce90d89573006c4fe838d24a229e206ecaa313b62a544f1896b1132287c4b1928712462584383895f24c6153400d802d0046037455c89fd01663c840438a9f0342060c51c8fef0f2e4a6255cc00d0cca3c1c7b58a81262a2a2206ec14310aa01fc06e89fc956b092420a4a9d8052008c08e8a2e904f2a74531801b0052287c07b86a30d2a1d84ae98826953b1a74351800d0f0653c21edc0f720610e8e1ed83a294df17bc9b549e98c8e27a24c2c0451309292e2ef8a4a94db17c4bb14361819e0d8221ac5ef086929ae12997a294cf1794bd04a5d8be65d7a52cc63f245929561659260890b0944242416b863e05aa526c1472c2528e62f28fce946312cc899482b8f9220aa517cf250019285679d800c81a318b406844b981aa12e21eec65507b9284e7a2800c82131dc40844063883a018a508d6eb2461283e2f6929c941b06c49a74a0b9f4e5982504c58d243d281e29c944694071954b2849ff8bc64b124fac0132bf927b631f8f6093d3178ca7649e78be250ca4f2c64514d503f607880fc93c7179c73649e18bd64bfa4eec6512c69142e42692b70a152766321946893af150cac049d5837e568c99749c797be060c63a49b1907a3e224c2c6bf296a0992434c5ff0c0a21a249dc3fd03ae10123acc6550eb123f688684c72209230e88a88c30f261e5c88948c3a1ce1e3c87248718c06029c0fa47ad912222221e7cd370fbe34e21a5c72f073e0ad2178c6430f59061e078875d0ada5d543de95b502bd03d605b810b10e103763028249289d024632480dd030e088a006d7e51522287c413800d0122287c1009271155d00360068819079e0d2c43f80f5159a0034178809090ff1a8c35380290d2a0fd40b782f31e620edc3fb842d85e63bdc162434b801a02441e78a1f01ea08041a582f1159a49c4585434b93fa0d2c216882787aa29e2216c3f5083e1a8c01494cd02de0bcc93e85a306720edc3eb817d058a2a8c32785f11302473c4b080d9137a2abc16d8837138d0d2e1a587df153d0d2e413801b005a068486486a710321a543fb92a3068609f44fa842d14960d2c96a4827a1923d34413887f07aa2ae243fca4b1f6a2aea413ca0f141a069c4ff47f984fa51523b1c407010110b651c8b0286970e1c56640f58122287c10083cf001a206454e86a30d4e1a7434a80f50fee10b412c968110ba0d2cb0e87810ec63c8c34a86a30ec244523b1cb0d24e246ec6e5442d8d4e1a54006881901ea1fe420f87f71dba05f41e791dd0be61f5c0488a1f0402089454e86a3084200a434e8023023e21743c08763081a104c4ed8107085a2c344139271092a125c6e582a326c110b629c842c8ec7287c04886690402003454e85250ec6158c43f89e313ce27a42f686ff0c2a200cb55487f90fe0214413ca11104e2bda43fcaf91426)))) (q (q (ReplayFast.packedGroup 6 0x36ca607cc11181e3462608d6e919f1303e6c8930096f729941fa92790572466c1fa82f3157e0224a6693610426072c1dd836b23ce484c36495d28e57493c1c1872a923b0b6c16896b92a4d1e0625c85b485ab194442e8259081a381442d85f32d020b5419c8781123a3384347869115b24fac8dd96b91e2a52aa48ec3390fea4614aeb478184b25a042f986511c0a0b5419c885d10b6103479f95d702aa3d34a554339a43a0ce216ac2592d02194442e885b123a10342af8e050be61624331913d17da57ac60782592d0238142f986510f02216c42e913d17da57ac890891d081a157c2c4866316f62ba4a368c11224a0b5425c9253058d304620685251ade35d46bc84c91ae12dee12c840d2d0238142f9865110b6217489e8bed2bd624742af85890cc62dea607c2af16f748747e08ae6923b2174702825910b617ccb408b7b227a5c3c60b47818f02217448e83d519a92fb6aac9422923b217442d87811c460964b40885d0f022fb42f6891c97db09642f9885d0f022fb47a18d8697db0e341c08dcb1f4e2f3248ec3d519591e065f6891d1c221f8412c968110b63814328885d061e44f4890840d0abe1e045f6891d1c221f8412c840d0abe149470285f32d020e341c08c190dfe3044a1d8c0f2e1e39ca60cc803106e39b43b78c190c9621244e08957103e17b4608ce751f4e304260ccc0f2e1e39e25f6c91d1c22200c3f0883704b25a0442d8e0510ba0c3c89e840d0abe17cc3a68c1917da0e047398c1b1cf12fb612c8e05081a157c42e891d1c222fb43c7879d0f0e454260ccfa7181e17c41c6953b0f261e3c8a64c0f900630646078c1b8bda1bfcb55861497db1d343f08837104226b493193f907aa32ca48ece05123a306c3a68bed04b2381418785f31f4e449474883cd1975306e48e91410fc20964b40885b1c0a194442e830f227a4484206855f0be63e9c3c0838d17a11e068a993fd28ca52743c04bed8e9a365a48ed14104b25a0442d8e050ca22174187913d224210342af85f3123a2fb460bd5ff0156070415782ad26662b9a5f6cc1b182e2fb43a686ff070245fa48ec7e1061e17c41c6915328ca52743c093fd0e9a3b5473d8ec10cba20140d886ff08a624728a0c85b1c4d44f632885f3293e2b64670513b906e202c0dc83ed241a27244e589bd11e62124b79950c9c233844702825910b6103429284c91c0d384612c885b081a157c708460fa84a183ca1344c98ede20dc325874d09464da449689bb099120ee1f5883aa26712e431c512584b2216c70291250ca22174b409121081a157c2c4866305a612e42da8414a24b10342af86510be65a042c48663243a55645738edd1f833cfc35087cb1f8144862f9943d2d723382569c5ff049606fc0fa4a2d8ca64b7a514ca2d14520f4c5694a2d878e0f345164e37ace238da88ec7b505552bb63bf931695b72bb456d8b849c6f38dc1e68c64a22b14ecad75113a13a4d8c0b149118bd62442880c00d0cca538286cc625077d432e3e48816a193094ca3350af85fa0efa84ec423213942b6310862501ad42ae21084230a360032854c2f924c929262108423001a158428d9209299e1472322c64514914276210909d0019429e9be8cfa93b314ec4ec50a3a14e428c85850a7a28a428e1918311215d42762b0851c83cf07bcb9a81e697eb007c00981a4830306240c08bf4a1275c5cad4800d265d0cae29e842709990c7eb348db2862f075c1214315862a42ac8a0831f22750c5618b90ad062a44f218bc32b062e42a2840c18317a9416e05890338e460aba818d1a72ada2fea7f7c0152aed3fb60f58049033d279625189e49f9f04f4098903e9f8b1a3c9e64fc195d251b4a104fbf83ee06f45274fb58a9a53648d241418a9a05048d24faf8ca659fa7d1c19b03e536666cc89ca9f3b0094ac84f8d83463e263fd975a9ef7046449f4f71876e53ec1de4f699ed2432c19690969ed30c8419190949ecf17a491a4f61a19a43d418990ee9e9b0b6c16886c90e6e1ee43b04f4584a6027c0f94f3b8382477a79cc2fb0fa93cde32a85f724f93cce33f85fd10c1090e12481bf04864d5a798c70714713ca61fa825308292a063ae975501e215b407e82d7243621bc540491f9e3a247a793c3d119d53c9649d84149e47004c141834e9e2f0934785c1d708293c26057935e9df755ec0f9442f885e535a762c62123f9164e2c988489cdf05f4b6f4e6da7fe4be43d14e0584b2560a6ccd287141a05f45364d818f221e648734d77834612a419e4ce19e7e4aacb21477b8f1e1dea611c0cf0241307e60f8135027a3f8a60fcff7026641ba5dcd0e31ffe04dc8284bb5971e15045c84b0d8caa4b7a583c5f70bb52c1617e89bf26152c0eb368daa91fb23f48284b01976a0b8a57fc7f524fd2bee60f90c90bbe1794611491d9f7e247257cc9db2c02278a57bc5f32a812bd6aa894bc95e7004ca024aef852e0de2576c18903023012575d6b90ec12ba600a93d295cf481cafd437b86d60dea570c5e90fc25a9491a4adb830a32723f1c38d030a1f8c85e4ad98d8a1b0c93e48db8be6236a56ac5f911b52b4603a9538959f1fbcacf4acb85020b44169875f01ed2b262a884ad27ea4d1a563c3c106f108ae1159396958b0c9419189a2957f172c2e68374957b16342c487f6957316342c48ec48ea31adc3c98729098e) (q (ReplayFast.packedGroup 6 0x1934251938727c52deea6092e08ec72f2470b80851c022f945a48763176612142e78cf907aa06b44a08df51b66386c70593371f3205bc6e347639c2e2ecc5f28485010a38042e7876319f20f540d68e1b1b6638445a4894107ea216c33e8b7b1bea116493c82f326c20ae453595cf2dc12dee5bd8eda97672f642e7885b010a38045f28b490a7e12142e78e170e9a303c1fa83d50cfa386c5d98e1910061bfc6d98e6d05e61da49718a6b0a35303e5a48e19064e371a5bdc2010cc219345bd4be58b9e09645ecc4851c3633e499b91bb1b8d2ece70b85b31c152e7e70d8b9f1c1516ce29585b2973f1dbc70b4b7b9c323bb47054af58dfe39b22e7c5cf18ad275e06f89d6935b097420a45cf9792173c57a8c171c29173e5e48b7b10b2173c0428e011c2a26b41fb8d6327f62d242a180df234e25844de892f0bd6193413e8e1b106e385c3a684cf1092185c3eb892516692dee70a8af510be371c70c8d831835018e36f806295eb02142e789ad183247cc12683f70eca2994179889f26763bdc13e88130fee0cec34a8b7a935b2f244d68e15181e386a4d6cc1919f2173c1fa82f314d626b442c92e3010a380470a91a712c226f42f5864d040206b49d38e190202358c20a825d213a585470d88371c1614a4179921322de1f5c19d884902fa1d14bed4a6b8c6618d41dd49ad9832173c1fa927926c2227c6cb885e8c2b0934bec45cf98ae12161e68dd8810b3434329848514d64ce442e80850c2a57142ff8f6b169219fc2e78d491a9a34f42a585510dfe197c40188372e06351a30ac0851a1a29ac24286150b9f217499c885b0ca63b8c7728d4b1d9620dc8f9929326ce3a042e3810110164a3c33f8b490aa2173c76c4615810a3434535885d090a2f94bf38d8326722e7c6a48d4d1a7a3464b9c89ad12ae498c30a93e12d16351a042cd0d14d6217499c885b090a194c5ec95c50bfe2d2433f8551010a331c6648ccb195232f466288371006041c2854085969246ec6108bb304022bd410093371b96021473e4af58bda360c7418edb03722bd25eccd0d14d6217499c885b090a2f645c68cc71992332c65486ff198a4f844e589571f0646ec6404cc58ed21dbc7cb8cbc97b3343442d8e1917ca2f645f28a6b1b0606b470d8201106e3d0c8da4be594d646ec2424a6b9a1a21745354bd997b22f92610cecd266e39da60ec3271be92f6699b8c2097673b9499b8e8094d729ac6cd8d0c94d7343412c8b4904ae12ec78d8a6b17662e348928c81070e104c665883707da3afc7eb813522912ece686825119f229ac1008e051c3529ae62b8d0d090a30641288cf9080e095c128825916920fd49b0927905e64b8c70d82011c2e2f2404082b90cfa29ac6fa80851c1612b48e195cf0239021629c808494d706b470b854b29e6382c14b83690ffd12162428dd8941b040453544859a1a217470b8485295634322e7c76f0a1512162428d0d0ca617fc12b867f10b64ce42928551079a332c6648ca9197a197c40186ff0c2a114ca488f9a890b386c5ec8e2d198a283425d8f1b17b238b466285cf1766121420a4bb384a228365068b9f1de62f92506ca0d1de606b49ae8e80941b34647e08d4b07d236622e7cc1d1dc22bec73f83870b9e4c545d983e90df61bfc4e587d71d9209f477f8a0d015235da662c4bb1e36216c1e68cc49c5b386c72a8e2d082a0fe47274e559a1a38b41288e1b1c9f2f2467c81ad26ba3862716c85b1a1b12ec78d8e1497b344841e584bb1e3639547168e5917b24c5440583e91396273c4ab88c100823434128933910b6393cb9c8e56a2430f2c8905125998a094461c512189763c6c72a8e5917b244844278d0ca24306b49ae885b1cad3f06a8a8d189e37022462b45ad9e36257cb6485af0b5a4b5a236c0ad08d93e9e302883303f20a8c1bc4bab8c862eaa7a6c6230c6613c276ac66910bd3b0614389be9cf704dc86e4089879a315c0448dd89af303cc95a4089811235e255fc6c70da220ca0c3c5230019022670081871ed633e473d8e7507ea5c5c0e18c1905e653349b08abf076e0dd4044836b102621dc43f817d1c3217a48e780d91ac60aec35582890ebe0b6a73dce7503860fd492c8c189ceb39d470d4e798df63bfa73acf6b1c2233e2739c56529cd03f690d80fc9c473dac67c4e11840238169388dc695af03cc56b4d918c860804608cd910a01061e62b81871af1142629a8508830f376460886691c020fd40c391f325ca093460c876505e605bc532933b076e0dc415d8813019e01d421681210fee1b3c36491c110bd061e6088bc91c02306470d8cf91c0a0fd48d3895f16de4eb40d692630cd238649f0885f0ed204041008b6f080e539470594bd169210540c380809c0b0fd4b8b82f306e20edc6cbd25905e603746b182bb057226fc143833d052e49ea60cc3d51b6530467008c191822315c6bcc3d31bd130466088dd89aeb05f494b4c119b8e304462b4cb38a46175c9eb4c11979230446598e1a9ae320141c390f29adf138416d4cb387ee469c4b5889912c64a1c4b089bd12be498c32181b1101620dc42687691836385c50b8e0b1ac653c46fa854727f609f45a48087252e05f41a187d71092087c3c981449837469c4b189570bd6216470c8873070e3e0c3eb94ba98232f246088e1a9833315c5e48c179b8e469c4b192872f6a) (ReplayFast.packedGroup 6 0x4ffa9accded0ede379a5aed1e716b94d4e0be81832dca02129a7d3c3252d4cfe41b88391d41183e29885ef1016183a264c52b0991183e3b784530c1d4cee4549296a667204c180933aa61b22fc4e54f958ab23e54986532f826211f298bc6ff13fd2b562fc81c315aa49fc40987cd06e9090e1fc97170cce090a988c3d31b554bfe1e98df095df0f4c5e04815902a2bba97dc9bf26194be613e82aaa5d70a046cc4e839d061aaa96cc3cd1b514b4e14082da9d8717e476192d2a5af003408b909d145d4b560c882f526f5235e370829311ae1dd207dc0fb0caa55d2966d4b305b54b2613e82a8a58b07ac15752a3802a4a8a960d281243914263b78508a56f03c4b4d51c78162471a95ac6490c9a3802958c2f31c154abeaa78162a54b092cb4452a3896251ba94fc99d04fa0ae41694b5d99ca0ef252ed40714b9275612389d496a314b4be04a0996a22d72353c6a714113db68558f6ca53b1fc4acf529987a259c23bdc6af0ef54a4e29693869e7320f479c4abd8d922af255cc6c315714a3e19a93b886c305341b04a678c92299a64ec08519393f5e2fc8fd69463014cbd646278ab228c2068c62701a13ace2f693c48213042c0844a11ae8a28426edc69b2ed5283e2a58a0e9413156c5044d7b8a4e35ea59bc533166d2ec61c28eb28783198c99c968307811f065d887c10262376a939c33924d752ac930c6510be60b6c169925b819258aa927c1bf25a1491640a8f94a46b1f3456a40cb819658aa0fec2130ca217cc331858905e6072c1fd889f03fa48c641e96a09f2b175440993e895ef00bc08c89aa888319442f986630b12550c57b89b1088208540e381fc86f717c47ca41fd83fa20541bd522d842e12c49505227870a0e2c6d34b51870a0e2c5a8522587aa369a90fc17d2c72132a909c7f5088148260438533028947f61d98638a3f318e42698f3ea3bf0be49bd51dd84aa49ca41dcad90e491d660ce875887730ee441d51db8326578a8e8ca2d08c20bf28e5c2f3267512163be82bb09094616332881524b545fe3ac82fca2a712c41f984390aca064cba55121894644820c3c4210846061a247c117091d45360e6829506ed07f68f381fd0d5545160d481da90eb095443a5141815e4a7a78dc6050fe6066cb17948903e63ec478d5125801a158485551218a4e4ed272dc3d51cb538be1ea8e2e9faf06643ac4e2f9c5e4cdc72d4fc187aa33aa5cec5e717391cae1f1872a9f673c748d94fa78bee1fccbc64f45abb25c7278dd59b10653bb68f393b29dcb4b7c41f91e7250a496a563c8110bee162490a8ac69dc71624b5c92489dc31c344194edb805e064c7d94c1d8e3e30744194ed98a3a0032766c425236d38563ab9308936f159c4db408981123852765c5c70479352e6a5867e8a0f1784293850681fb5d5499c80fc99f3194c67c4ec98cba5202702ce0506790a6e15d82b90d5600bc40a829a840f08041038d2e975f180c5d74ec3af764cc2741c2bb05a53a060cb8287067539fe99b8dc89cfb203c406899c9cef4cdc5de4e7590221814b7c4e6d81ba00ba60ec80f183925de3b8877312ed396699f8a4a9caf21ac6de4e55880e0f8c32c8cec9c9f2044bb74e2d9022070c7d34e239016534a70dc049069d2f6e0c4818317b5350e0be88d88127070404981fa9a7f350c6c98d3e9c33348c2138d2496af2d5c6854e178a964a62564c6531591384621396569c1709f477b8e05a5f60cea6fac5510ffd37666bb834296bf4e2c3d34b2d96be4cdc5964dc78312271a208c1cd137e0bf42084db3852e0aa26cdc1010c3924d62ff8255126926a62f089a88eef1d7c3bb4d998d1e1c549f5499f88a6149c4cf4d97832e5e1a6c8c5910fce4b626c1c6531ac715449a34d4da6c60a9a5d9c52d176534662c88d189a7b1a6c69e4d4b8c4a08f26a4c1892a1d351e94b854b03a534f635087849a33062418f4d0da962046c0174cf98ad25b32610c67d0f7930661e38dd898230f4c2e7c0851bd112162598742810b315c04285cf1c4612125cfc7b51dfd02165cf8c210b9e12140428e01183219341008c111c3530660e188591e522d2406f85432e8605f460c83f505e621dc663c81306e933169a982d0993f180c056965a9843306424285cf1ed633e464f8c21173d327e24285cf173e19a40e183f524b2217a610cd911c35307638f827d27d5306e3a6913a973f2e7c2e78e750909305e058834e981f09f4ae9897f92fe0b4a5f2c1c103f52f26b3e8162973f12141fa84150b9e095c70a4af5832e3d12121cf070485282e3498724926b09f45054763900615143a688370c9624d22e7cc570b9e21743b14a1580265e5a3b1ce17179202147008a151692151406f8763090a173c12883f7235a07242eb936715ea2e7c31086752a7e4c4428d836903c61b9c871910d17b31e748854b9f890a173c3b1936704a20fdc8d681c9142a02147008b4901be2bd442d97b11f32371c60e8e1895eb2e7c3c392af20ad285670b85cf010a12143b1885b042618645cf8a1504a20fdc8d685d70b8e4d9c08097b11c022f943118675193e4cbc70d8af50146125c029816495eb2f6473e8ec31db21d34405853d15e92f662958bd897cb173c04284850ec6216c30c8b9f04a20fdc8d685c726ce040470091f90cfe386c2928e0b17b3540449e89cd0b664f847654bb381be))) (q (ReplayFast.packedGroup 6 0x469c4b192872b5e17ac0a08d6b1b9e06c4b6a8d61868658c47624141a34e258c943895f24c62584ad785eb106e57a42a68fb50362202c50b93ff0ed205040ed929700fe3b146ae8d6126be5e546af4ec587ee09f4af14d619ac253c46ae4141ab5e05f41a1827d1ac256bc0be821f03064d4c0a08085232204047624fb59aae3ed403f80871b821c8c77f4fb58a9a0fdc8d3896b1132258c94385eb1f6a55fc0808dc327ae4d4c8a255e987ee469c4b192870bd62cc45a081b104fa0d0c0be81db00fe578e1a796192b855766ad795cfa55a576455681b1234e258c94385eb0c86573c436827d06860cf4ac6817d0fa24a5c9058dd2abb30f346de55cf96864e8c5a041439e2e217c0e9804307ee190c5d38b11177a2f442a68bab101620dc4af896112d6498c4978899142e21345e387692b9232cc080811b028601fc13e834eab93128425692b31789570e0e493d683a70fe43b295b3255a0f348d38963250e248cad785eb1022190c5a1854d04fa48bc90a83431ba605f49ea808703b63bfc48886fb03a556ce3b28042ab5f1f5c3f98a4b0109029e30180a688d7160c0c18a67129e11ac0ed53a3a7464c52731d3371cc534ee62083d31a7556a60e192589e47028479152dd8c4a4b72936d26d25ae4b0aad1c3f915ea424aa9bcc931cca4cdc69753f18bd62df25dacbb517114bb613881ab13553b363f985f725151fae3f593f09a1b17dc9768f3688ff11fc76681da90e306fc9bd88711a193ace2c18647125106be11281ae941f152c043895712464a1c7598a0ea8b70f4c6df494998e631a4633969d18e1029e0e18197014e07e2499c9490c2e24ca195c0df0e9a0caa1bed45b16fe0df45c0545b87060e24630541f8b220f4c0c1945aa17b575ca9b4763986e1d8c6204ca183d65d825f4c81103860dda092c66103722014092944a8c27114c2f686610372201430993ca97b73044664460f906e183a59bcbdb17d242f240dc4530a6619742f881ad020e507c59b93cb1036184a64dcc9b19414f3ea0793ceab3301c48e254fb8c8e53ea9f4d597016537d641693e89ac7358c3d58df4ab2f01b403891f6ab231da49718df49d933b244a155819de630faabdc94528165082abbc8571bdd55d62f2818303b555ae1e98c4caaaf1944bc24d339a6e0f4c61c4b2b96560f4c58a4b659a660f4c6194b1f96ca0f4c58f54dd98ea2e540d187e2a91f17fca474bdd9e5a20e464a461d97c62f72114c2010c3a08a41ec94dca9b7536c533444581e61112a27c5ff289d554661583811859553e63a838d1729553666b8c9307d630fa9acd3591be1413e09b813d20cd39ee7fd8e7b209d36460808ebe830b31cc5c981851b2154ee1f583ed18ed4bee91c92faaa6f3cfc15782a709161bb45b643b9877250aa9a1c805268539a61e98e68aa4b2de47798b82a79b0f4c9e6551b87a6316aa8ac4b101da33e29d4c3ed2751543632c82012369542642b94f2a8073fdc870847521c9417e32f880b28063e0280ad15520be04e480a550187a630a2a7fd11121d604f480354fb8c9638027ecc13502763f6281dc139207553ce1e98c5ca9db0f9461454e78a42147c2e186210cfd53860478cf0a9b30f4c62854d38fbe529a820d4cf208204e484754cf826604ac83554c1835a17ac9d352238e62144491151e18596478292bc73124ad52d60a397469a330c7c68c818516f94aa60e292a89db310842118ed8928b00744a2519d85c22394470920f242e46728fac7c9240d00e648a80388f631ec48fa48d78e52235aa55c1532a0513de06482c909ed27662f389d8a92318e42da80d30f1116062328580a3eb1b9c8fa5481968a51e61e98b16a8d31e4c0c651d980da4762925c6232495516e56d8bd6a8a71894a3c54479bd60f4c62c47398e721e0a921d423248550ee25695ce931326243bd4b078b122c1aa19cb95010e32c2a13c6e706d103fe25c878101fd509632a8ad8a847199cbd25421a7360912377c6ef0f15506eaf9873d10de5bea379c2a90de64faa9c5d38b055d50163e583b1213548ee4df837681d34f1461440e581ca000c074450f8cca143c2da972e9bf3485c6fc418da47606322bdc4650af5500635c9750889711942254f13aa4a3c4a9d2c129023923b647693a52b9123b601e88ec874b0b241d253fd891648729fac0751845329e2608ca6a33b1ab4001919c9e1f1e3c78740e7807e039c21951f58a2247d29f4c80f27d5326e64d8ca4a7a7313c9e6cc4d07be317a442c88518bd4e1e9c38e20a793023c5c953c5962e38660838c549a5338646944cc199a61dbc66053c39976109c65853b998ba2df41c38c4aa76b1cdc43780ff81fe0b1a929c03516450836106962c999b21bc9294cb7999a32da9d9cf3f09be103284dc73f1081207684b909f103a426a9cec4a3273922864508d34a757128c3b7939d8a564e729a7c0870bde248c943934ea74306c40ed929700fe4d7c754532b8bfe4caa9cec65f125224e44e497750a094e163308929117624e49c2532b837e4caa0cfc19f28da56629c5c047247d4e260cf89bf2f8d4e1e3b78e0ca6fb09348f9537982ea55c29b8d5432a82071cbb9536b8b6a0b5a506c0d9141948d62fc9234a6d3540c157536785fa00bc8f39388a46b48d493f535d87da516a065c5890195181e303876f297a281c2dd893d139a) (q (ReplayFast.packedGroup 6 0x1dc40ac89170eca1dcc04087dd0eca27f63f985f718391f76a2d89fd091f469c4b1928712c21c1c4af85eb0cb60f4c6f48a4b0fae1f720acc9170ee602041e9848f151a1d948d3895f24c617ac1e98dbf25ae37c46f69513101620dc50b83d927fe379c3b4811702b1123e48b87650ee6469c4b1928712c21c1c4af85eb0102196c247945a93fb06c48d38963250e17ac1e989fd1d75123e0d8926307a637c46f68de9106e202c50b846b27fe379c6f18769091d0d0613e834093fb292c0c187d703b601fcb03827d13f756241a749f7aeaa10e45404977829a098a4a2d21d2599245e04088e987a65ad2472c0f102851f761e98dbf1bd206c4405818314ce11ac0ed84252dde378a3ecc0812fc11dce0408aee8ee3020448b4749a5620afc04246d781ba4b9a344c2f7198d161634882890a071d6c78a4141828221243bd881e82831f743ec89768103020436b88730b0a373c040868907ee05048d389610e0e1b5c96580850a0609f44b1895710b24fec2f591cb24f25934a6692e526c20bcc90488010fae4fd4ae8801b103e1bec774923e8b0b020434483f70282469c4b087070dae4b2c04288730a0625ac44c895f24c64fec1cc878d044a4edc9f085850ed23b1403f874907a62d041f78dc3120a51ac916474987ee227c1098a03001a1dca36bc14110b2389c0a086890102140c13e83f7234e25ac44c8963250e25844de870712ce21649fd85eb113e084c3c6864307a620dc2c28ec51b3201fc3b888e50362202ca8981db03c203745a68aa9154e05f41a387730686381c3eb87ed245a21244ac8b5d05c21d243a786d711d1239642c8dcc8ee70fdc44f82130eba5064ae980ed01e652d4a10477184fa02147b28a891c15161641b81410d12020428183f7234e25844de870712be498c42c93fb0bd6227c1098643239649e4b2692e526c2482495888010fae4fd400d8085109a21243b487451406303a281c85914ca45146b4408197a22f3c34483f7082a5a3c4b5889912c224bc4af926327f617a40a08859113e1e341e9880327c21da44fe9209010227ec4fb8b11128a2f142a180df174e3b1403f813f028a040417093d711ca171c0d485d70392140c5e38f7b19664bbc97386212ec1140e06f85430c86196cbc787730ee2128c28184cf129e1adc2c28970928b1a241fb93fb113e084c0a09419174e3b143ae95d31bb62514b8880f3284102061e985cf263a05f4040827d1b323d925e7c14110b22f3a904c68907ee227c1e98a652c9a0afc99987d70b9e5bfc43b428385060d0a10dd68f12c6255c4b089bd0bd2190c32d87df263a212440f821b23e21dea8a9c3cd1d411a260218141079a1a2442c91529bb709f416995d3019239cc39095031dfd1a26956827d271e05041fc88590c2a072c40a9717068a010c1e691a712d622644b1895712c226f4383895f24c617ac3c682250c860f4c06e8ddf1bc24b2c41b93e1276e200c042876907de2424482868911c20b8490487d70fda212440f899d0df6376cae984652715482606e827d0c2a0fe40e588152e2e0d0c19e9359033a0bdc6eb899d2ba6303c06c85a12412374a9c7c61523a14d6613e861507f2072c40a971706860cf40ca819d05ee267460782d329ca046c97653438d361a849f587b51e2948b62a1957ea3a30f345a15191a7aa0d3a8a9cddf10e636f28a2c8731aad424e39e873105a521ce8d385eb100a21cc3eb8f829ae306c46b849258fae24927c1c96312ae0e1ca5d8f82828319a40a050338a565d9a650c5f91941358e3298d629faf1e349ac4fbf871a59ca68cc5911a3135762118d5c9f6b3b64a9a4f0f849a568a1bec3d306f93b961c3934297c7598c5f1461dae3e18726edc6af1e1d121641f8484936f18044db49f9849a27e26d1c24b289d34ce0428d32853709c414d41078cca3b9207ac10701e90dee1c2837a9acf009c9164d61884247426afc8d91f7d35767eb915283cf01240f34b31901e376a07ed58301f927e61fc909291b7194446d489d9e722d1c4194893913a224a142c2870686013c1684159a7ae32cc0e48621096a3e9a0a1c77705b505060a1885f13f205046b591a712c64a1c2f583cd2daa37844d987651b9e3b140d8938e82833c5c4fc885f028205648d38963250e56bc2f58819044a190c1e9830f2b9e0e6413e8ec5136601fc0ed89110b7606c41c997712f3623da0acd1a712c64a1c49195af07f21d941e688111686153413e9215245e26cc1a18dd327aa021c94b8d61055d050678b885f13f205041e992ad14ca0fdc1098415010217dcad792ad113e469c4b1928712c224bc4af92630bd603745988d570a9a202c0d893ff0f26357414296f502b24a042d38d5f084a037c2664d5d93664a5c0ed8d5d00fe40ca4fccbd10282217c78b8ba72b660f3441b864303ae037458889f9177e2ef42a68bab1016257c4b09263125e26f413e8ec5142e4ffc5e387690f2657244248cb30fae01ac08c833d06864b9c54449b382fa060c1a181d38fe602120a0c1410287217c5e685eb234e56bc4b1928703a6368c0a18dcb036209f41a1817d079a076c74f807f1d89050e3b2814283a7469c4b192872b5e17ac32189b31b9606c49d18d6703a637724d9c7651365358637d96c282870f3474f41419e2e217c0a0814296f7037c5bd41d384fa35820a0c1d32bb2) (ReplayFast.packedGroup 6 0x34c45fe8201035a4eb40c18a4b14ce5e4c0ed81011086036403f890d02be12fc2aa8e9080bf02148e880f5079a35645f58963250e2584383895f16de13ec2ef85830c86196c41b8bbf030656bc533843304024eb48e7890d00be02dc01f84bf090910ce0158beb12c21c1c5df8a67084a10cc25d8f091a5110ce0158d2d17d625843838bbf14ce10940c184fb1a4a155407884f30e8a1d5c085821d0866348c2a3904304fa0b445578d76886753c44db87828217292c3f28beb12c21c1c5338183106e25944cd8963250e22cc4af92630bbe160c321865b121a5e4c01f80bb01c622344448915095646ac219876b27fe1e8c2dd847503b503d604283cd021603d401585df0b06161c6988bfd0402292c42195668b0f177c2c1802b036a20dc69682012acd042e0158beb12c21c1c2ef865b0f5a2fcc74b8d271d26060c5338201106e150451289a681eb02141e68d59021600ac5f589610e0e22cc4af8b6f07a634c45fe8ae315ca080498093ad035a060c5339793166600fc07a97210b0e22241a382ed920a0fc2085c02b17d6258438388b312be2dbc187810b17f22b7c56e8d2d0306292c5338201295e4eb40d695f10fb600fc07a97210b0e0bb4446410b906e2fac4b2899b12c64a1c4b089bd1166257c93185df0c861dbc29a93df2b4a4ffc05f841d094e16ec404880713a6042c0c18a4b03b6211c03f8e790f45042e0158a011736042c4a9888f141657c47bc803f01c5274e3f293c68f5b177c0158beb12be25844b18b6f0e0e4a1c1e68bf31a4e060c53393ad239e02dc02f803f090b038c3d6810c82d72674242816a92d30f545aa49518bf225a46cb95788507065c14146a394d2118498744458ebe4fdc2224537831251ca08cc69d0d461e0c855402b83ae0f4c546866903ae00ac43140fb94c203ea015c02b03ae2992015ca89005629d44a8811903ae4bfa08cc02b037e04640cd9659140504665538765005638ac30281d7037e19a41e980dd1bd236fc2ef951307b2274c08085371bce046c08c8d97005d14de0eb83d31bd22fac4b08707005606fc29b8ab503ae00ac1e987650c0a30746ad4ab58fae367c10f8aa982fa5e042174aa787a6075cb5a4a898056075ca408a758c0a4b5c97840fb8c06159432a84390b42357427896792f0603ea505c17f1815280e0cd87f3291258bc9b949fd82fa1fe49f549d784e64c0a4bfc97f05b525460eb97e092170f24b9d490990b237ca483cf43276d21b61ea8e2890ab36ec5708dce904b4d0c3fb958c83af075c55a802a8fbb1e3c8b146b1899a432c40b87d106791426139869704da1aa43fb833c899b1a6c7e2958c88af0374ad843ef84925f62185c24907f25444b8b82431ed606fc8c98f0f24da27e4bde81fb03e6013c02a9493055e059418587bb141500ae1e9802b07de1f748d384570bd627f222bc66910da00ac13191f315120fbe0158a0286bf014407b42e19ae20a34772416b85021aaa0a0c89f16ba2674a0c871505024da416d40818bee0fdc44f862f0a1100ae1ea802b010236ea01cc2b91ee100ae1ea8aa7159e00ac01c878d07321f748d38963250e255c4b0870712be498c47885eb010236e440192cb27c202140a095731b4e541c41294c90362115c35886d921e61c0c146897906be23ac0b54141a34e257c93193e1276e200c53a8a7301ba29dc3c6883704260e644b1895712c226f42f582250c860f4c1a292e507de0404483890b120a25bc47082e11b5e50640a08db085c30f4c17089d680732a9c5678ed500570f5442c80390bee20dc1fb82130fba469c4b089bd125e257c93185eb0102199c3218db701ba29d46aa85091b4e202c50b93ff1b621da401587d70fde1fa4417882910922d743a6845f1b5e2c1c7bd865517da4e6a015c54d0bee21b40408643005636bc06f874d099e133430b8425236e2cd2284c5f70b120fdc1098667039620441bc933306d62aa201cc7dd010202148d389610e0e299c2128a4b0fae060c4b1928712be17ac32d8db70072369c0d8880b08d6076cb778dac8073153453a8a7301ba469c4b0870714ce292c0c1881907ee0e644b2899b12d622644b19287124624bc459895f24c6089432183d3068a072c97297731022040417f83790a1201d46d88119005e00c44238b7b0a9a10643ed87e50bd600e43b6876b12a253144bd80871c2e495442a4039906e4ffc42887a30b760fbc0ed803912112b3e1ea886d01022cfa554cacf16b92a9e1ea808125b129a62c48b0c930f26044b1895712c226f42f486431f0a1f7c534881f1092086c1a386d90d661ca44c387c712e100ae2fb8655154e00acaa04aa78bee1624109865507ba3c84aa081c5020e3eca544c3d3243127f64b1928713f921b6436808114cb0f549884a0381024c42436c081049a1f7443697e7234e258c94385eb16720f245018dbc90db02043ee8a03049a5f9c4368dba94070f549be92d893fb2ce46df49178b924b7a436cda710da36a23eec0810fb30f545dd477387a60f345f7477187a60f34745448f87a60f3474441598b4e10947cf40818cd2020443187d9122e19a4040815904c647cc3b9877107a6123c7388b670fba27f475d448f8fb2245c334808102b2098c8f987730ee227f424747dda34e258c94389610e0e17ac1e98a4b0306299c3eb842527410566334808110c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x53c42918cf50202037c3a689ed085e2124212807f0fae4d7a20bc05f0a92190c01580850bbe19bc4b08707045226f4497895f24c624dc6768d0119fa105c66c8cf70d1a21de0158643094212b49598cf48d1b33b4a2f83d9082a20dc405884d0ed2037430289150252382c13e82fb0f5a1c3c38c8b47105e1a345ae82bb198a581a3d6c27d1dfe4b240f58099066a588c15c811c8d1b0374417882d09ff227494e875705765bd4b86410b879a042c6d44143aa6e3a82085c08502160f342ef8643097a050c0858085068a0f346f082010bbe190c337896312ae25844af8ddf150e2a0c0bf4485845637820a1c10b0086050c32180850bbe121425ece571bc1121604285df0c8619bc4af8b6f2626512c6e74335868640241694143810a017c1e68d59000a3c1c0e188110c0a080432185df0cde25843838915137a257c9318b6f0cb6378441b822b1d660f64727868906f20cd40be92210666473c59a928b01b237543768142866b393c17a80051e0e070ca2c8e2d00de1f5c19a9463109212f43a28dd505b635e4477446ba51a082a021c46b0086190c04285df00be19a4015812904ba2fac24291bb17a221ac5de404388d602142ef805f17d6121402144bf8b764e9a242c963250e2584459895f16de08040c181ad275a3ae4bc9446b821619a4015805f025209748dd80850056177c02f86430cde257c93186690252097420a83d91a02082ea2f8cec821700ac1e68cee80bf0f5402f810b167d038e5f5896312ae25844af82010bbe3e445588ab302fd017e02f8d490109017e02f80850216038c436820a8727397c7c88e3285db03bc0758b051f79082e085805f010a599c071d6451345017e0428d4900be0214105810b0bbe02ee6dd8f911b4d017e1a2805f010a082c5f589610e0e257c5b7820102160e642ef85830c86196c1e98433034602ec6e38bdf239e268c2cb9301275a210c01f8929097e5c84176888881770d1440c8beb12c2177cb3391cf0c861c1c2ef8597007e08042c1865b07a620dc49484bf0176038c446888f11f6239c1c982df2161082e042810b00563524675410b810a017c085820b0f5a121427f868d169e177c235468d87ea070c344932d10ed13fe085820b16991216242820b8216017c042820b17d6257c5b785df09fe26dc105808517d62584383864312aa1a349658bd08d1b2fac4b087070bbe3e4434649b7841602142ef864312aa261e713896d9f223732464d3b7106e200c2ef86430cde261c4b6420b810a00ac32183c9136e2bd41298e2b1e52142420a83d9276e297c68f87df100a02ac864817d119227fc29286fb1792058c10582ac936f0f24042802b0fbe292c5cc4955810a129e2ef84a68f5b1eb45f5896112c61c1c9438b4d12aa50d45884955a5962c4a3d6c669005609748dd44ff84a6080427f476f805644aa346d2cb177908a6179822889ff432420a817d07b2473c506822c8957012c0248342894f0bcc5f589610e0e08a670280dd22dd042e42c808500be042c5a784850c86177c5f5822908d73e445a0421b87ea56a2085c21b00be042c1298643010a177c5f5822912be0804235841507b24d6c6e7446ba4c62dbc1008f430455042e042821b17d6017c2ef86430452042c6e5886b1c49042e042810b17a256bcb6a876e82172fac4b089bd0e0e22cc4af8b6f0402177c2c186430cb63e4441b8a7f14f62ef44e9890d035a292c9d6979314ce1f6c423803f097e042cb9084ff094e2234255894e84532584383895f16de0bcc40882291c0a0404517916e8437017c042821b08d6094c302925d00561a34680802b19fa094c0498af50bbe1eb248ac27304da38123d6c80b106e00ac3218a4501ba00bc20a83d91b3a568429a8cf3247233da235c0850bbe190c02f821b0cde258c94389610e0e257c0158b992b5e1eb42358f2319d2382c13e84a9068511ae0d88a67084a177c015865b101611ac7848cf28f5b017c10d868d805633b210dc0850bbe00ac32182f307ea5c5c1db92592b5219bc4b087071c0a086c1fa881126c253341508e58843727bc5cb82b91d81017e1e6805f010a26dc4f087ad168505fe40192630bbe160c321865b0fbe4c749f08f85106e207c0bf86d90d66243410d872d130623ac34682eb12a91eb65f5895f24c62dbc10087ad04a610541ec822b122a3a823d6cbeb12c21c1c3d68837267e4b2c5fe47ad97d62584383895f0402177c2c186430cb624344f98f8523e24b2c2128bf12eaa1eb24f9c963250e258438388b312be2dbc1008bfb030606b49d6979314ce076c08080d9097e01fc4f98e8e94030f649808bbe93c300ac5948d310056177c42c8d2f0fbe200c5258b9b04a64d2c20a49b790b2017a4a9c3d51b51245698e886d82fa43223d6cd8b25962eb23d1c02b19d51dbe7918dd8890b00ac59343c9805633fa02fced500be0f24242876f0f460f5471f47a3810a177c7c8886d08661e0e1ea8b528edf0f2402f802b0b0f0f5468244858792017c042848517d6258c9438bbf030627845628da8895720244b8448580562fac4b08707173609e468244338c0a5c3a1e4c05f07924c4c55043c980560f24675405f810a017c1e68b431bc2177c07a8f910c0a5c3c6de40f5805633ba02fc085005603d41e68beb12c64a1c4b087071166257c5b791d10bbe160c321865b00be) (q (ReplayFast.packedGroup 6 0x375c00681b512be498c6ef81b72e2e010c01586691ab2105412e82270fda0bdc77b4227840214a46f088372e0209f411395d30f6a267415486f70df1089e06c815702a65d0c7dc81d51e0106de3b493e11bc106d63219030821b020c76a40b781b63752041c3cd010602dc0864159939e259c88a410d805633bc1ea810a81eb1f5c05f40b781060f3406d8043005602dc78d948910b2094c212810d02b24cdc6928d2d01ea2ca20acce911d3e03d45b1410d9cc2372c5ad80f58a821d345d580df1e1902de42c8083079a036c0158643016e34946988d17173634b441b880b0bd615049468d9c816f0f34041820103664a4405b8de0817f24bc0be8158816f00ac9464083879a254c1e68de1036e0f3407a80432b3a28040158669135a036c0218dd510b256745df81291d9a1fcc6ee91a712ca266c4b192871246258449785eb035a4e9c32186fb0bee0f4c2a0874d036a1e9c6e9847f05be020c4708891021a02fc05b84ce836f010c3918ecc82ff1a24355410b9c7e4cdc71440db87aa042c06d8da88217242c06dc17f01b6042c3218227079a24240db80db021605fc02189091302258c491895712c226f44af9263044e08042f485f90caa16943eb819b079a168c21281d1061e12ec32183d3068a4cc403f82290a9211eca4385b72b56208c1c888f711f224144b783f1106e4f843bd8848845305fc021819b07e60f346e942278086066c32a85f90b4610941f985a50fae00ac42c83cd1a5e348c4c0854912c6521c37d8cdf04fa1d7416d82d301da13843c487bc82ff036c11383cd0cd200ac0bf42278cd200ac06d812904ba042c42c83cd1a5e00ac20a8f1f1a61042e06d8043021658bc1e68ddf1bba26044b180430bf2066c32a85a507e6168c21287d70a9a569c6e9410b8cd2042c42f4143828606de2f484bc83672ff499b8be0821700ac06d80430fe61684bce817d1e6e10941e6810b0cd205fe094825d14021052085cb9b1a5a348c8d2854d269e258a06dc0db079a2d0c02189f71ab1036e06d88191da9038e1ea8bd481b7036c42c915301b6216407141038bce4e8a06dc0db22a6036c071c3c92626377a06dc0e31bc2010c07180db0caa5e1454b40db81c6036c0218103079a2d8c5fe80f10bd606b48d383d5274e258c71f8101250e1fcc79b935303b601fc0af84df2ba5040e01583cd1a61038e07181032626254a082c5f726e1040e07193131bba010cbce817d0fe6168432180e3262612ec6e985e70cd6151c8e7895f12c6248c0818d0d102212f2081d2630bce20dc10086430cb616e42d885b708a611549d3890d109a02dc086872d1125038e06d80430caa00ac1e68b2901c65e142c340e3805634b40218b9b0bd6469c4af896324c6248c23583d51a0a1fcc2d08d230a8e17dc3f98759000a294c52888111a1a11442298b071a4e3bd44df40db9b1a036c9898d5881b700ac1e68cde8123190ca22405f84fa3cec60b4043810a352404285df0656010c114810b0732216402f839301c6215202fc3451b7608042ef86430cde258c4ab896112be29dc539817f1b71010e1ad80850bbe190c114866f12c20cac4b18957137a257c93180bb1b6e010c6dc87df298636ea021c04302160fd4114805f010a08041a8854d038613ec2ef86430cde25944cd896312c226f44af926316de160c32d8a7714e636ec6d78837045612b40488101020a040c113942d0b7a2024403884b01b6268c8e788472afa1e9206dc9d302fa282c716874723dd02462ef86430cde257c100865b0b0620dc48683510a9a2584459809124c64e9c2dd81b703664ffc396841701b6517220bc5df1552269a1adc05f04520cac1008db11b6e181c6dd432b8f4608a61ad820106561e3402f80850bbe160c321865b0cde257c4b18b6f12ae2164114886b03724e9ca5e8e27020a1f7c7c28805103e253c3598469083508a6042832b06b60804114885902160e642ef86430cde258c4ab896112be373c53d8dcd14fe05fa114c0850bbe190c33789610e0e08a4085435b8656042c0428643094e2164217432b882e042c20e832a86a315342ef86430cde258449783508657389432180850bbe017c33789610e0e08a4497895f16de08042a6832b1b9e06e49d394bd0202384c8e48e0906a3037c3a686090b250cae04285df0c8619bc4b189570656261c6e788052ad237f2195c05f040202142ef86430cde257c5b784bf0a9a25846b58963125e160c32d8dcf03724d6c9d38dfd065638241a896d50de61c3c4c7836905a50d46256810112464ca4291962308a216f41ad8351226a44dc3cb932e897f373c0dc9704883b010c0858417010a017c10088370c86177c33789610e0e08a44358dcb0b26160c32d8929094210744af8b6f126e281c931822b12c6255c1cc8a7b1aae37140bf896d09fe37046e194f123921da408084bf1099164e2ef86430cde25844de80df0e9a27b42c98b3489ff181406e805f07b220dc32180850bbe19bc4b08707122a26f4497812900560cac6e18e0b04fa0bec20a87ad105e20b45a3909309fd105e021810b0c8602142ef866f12c21c1c1148417085f00ac6768d011486291c4648cfe882f190c01580850bbe017c33789610e0e08a420b8cf30bbe190c3378961137a24bc4af9263005633b46808cfd106e202c2a68a17109a33dc3b4887708b2) (ReplayFast.packedGroup 6 0x245661d8c831de63342485cc951926323c63b8ce7185d242614380150be6194448441b383662e6a484c75908d11e0e1e68782920b0f344a948fb804e00641368271298e03dc3ae82d291f30f2c63a48ef99ae560464248e587d60fa461648e199264fbc64a48c99112312a449cc6116fe31d42f593a29123324c63b8ae118c5223663b83cb18c1222eb058c4c911331341f48c5e90ff323c1e58c6e90ef0f541e68e38909b18d431284f1059e13ba425c51d0a3e117c1b4482397be0f545ca45dd8bc61772404c1ad1eea389a3d6ce511cba394cb4e8e5e8f47137c6b74631942a0e4a10bcc7327de31d201cc217007118a6314863107751dbe3318f99226500e601280388b3317942cc4747803e0c223a1c80313cd1cb60dc83ed176e4a6a346cc8718ea2b8466b466f9852317c62596e916f9196e1009271244918268d38963250e33acbda8cec8b772e9468f8b3b1a2916e61f68c4a8b6317a46c345a9990e31d466b8cb11976201429d96748b4b4cdc6a7459d87aa345227fc80309fd164e7178d0e8b0f01240cf45858b0a387a014c029003a005401284168b0b010c62e453595363142291c3d518b113feb5289e689c312fc2f484bd035a2b8496d8c86897f33446418d89171d12f65ca93a91701129ea1c8a6c890b427c10f905888ff550c932954088d358ac48e42ed9aca3b8a05dc0b705da075405d8669005602dc02a841504ba216444f81d50086037423483752bbe11fc16d80ef02a60bf4157871522d911fe1ba95df113e1d6c3da916d1d4a0aba1bac89f050209fc94791f5292a10441ba4469913e26c4234846b05b6054c23dc2af0e2a1072235c7b51b662672234c9b1113e0a0413f846915d251b44df881516b911a614089b108d611543ae82cb08d111ae07882c908d354fc2d4441d913e1eec3d787b50e1642ac3558b5d23ce106e15d9326817708041ea80ba85db0f641fa822882ff4a3c3e68a1080ab02dc015866900aa09748dd841a80ab106c3348043016e07541fa91bb113e054442f85f702fe2ba402a882f0b3a2fb49c4417f902248bc44f82ed083a1f5c3f487ef08aa1d141c88643106e21244e18967234e59dc9c08bcd0bce14d45e1817f178d115644f82d705b60ae415d827f0d5610be4df8814883b20442fb85a725024854acf921d0725106e1ea81d5040202ee05d85eb17a649c45ef4055902217dc1fa81051066188c32a953f033e0aec02a804f2e2a0b6a1c8c3d51b75075605b8043030e089c0ea876f065707540cd912310fe0afa113c227030e010c0cd9123016e17e42c48005036e0cac20d960704fa5b6c3f682e707220f641d482d105a61d7450a834f2a0600a494f870b055254e40d494ad16de257cb47841c8723010c0cd96070fae09f400285f90b12105420e85e92d1e258c4ab8391100a207c37d92c91dfe4fac0f4836a87235a3c4b1895712c226f44af926312ce17a4021819b2c0e1f5c0e8830f0c860f4c6e78a7b14fe20dc40193ff299221244ac881f07221abc39486d912e510766e693371c4d0cce715819b0bf216947078343067e188c20f828706663cec20b441b85e65b6a195c0430336080432182532e7e4b4420a81a907b21404a568b6f12be5a3cb3b85e71d9d089e02181871daa07560cd87f3140659642ec920a836f066c3f98f1b2f0a0d0c19f8413036e54fa0c3c1d5030e089a0eac32b030e075442c876e83ab0804015866903aa097420d41d58656061c10080b725223d0c1008643252253041ec8101113e42740ea807f02a60d440be8f2304fa5b6c04a82d105f25db20ead4c102024274100929107b2227c21781d5083a363a0eac5eb03aa473c77f80d90f6a574a217c3d9113e190c1a8841d82fa09f477f96db1b321ed438582fb1d050cae0c382270cd200ac195825d0402106e20a83d92521105e44f918c87e329340aa8ed91f790f262f581ad249a54aa195c6690656217a1c9c2d105b60aec3b043518bd606b4944952a86670ccc96085a68657061c195818700861fcc05b841502a20d4477b839286a30bec1a88392876720b4376829d00f201ec58343939aae0d6e99b8d6a86a309f46fa827d0fe6275c2fb889d2b3e482c34c82bb11ca54fc99e432b87b208a61009291044f39dc5e84151945e054408c41b785760ecc17d87f313ae17dc199828705120b24b7285a7128a107c5ae92851dc1061e0c380b6836b0fd444f82bf213a44940a487ab2ba5061e02183f5113e037415f414394920afa086c4ef03c613c207ac3f505e60dc43f994f51d99036e05894ee816f0f3405b409181be150c497864301b6024205bc02b19de0f344a983cd016e020c01586430285036e4de892f0c1247bc05f40b7879a010c086932104a6080404180db016e37546ef968f12be2dbc9318d5901ba161424283d903861a24b47895f24c6066c2fc933100fe448c2c48b431bc222549f08dd70ed246147ca899d0d565d8425986230c4a1d0c44582bd12a102de05b810d008617e499082530106377cb47896312ae25844de88b312be498c2f482010c8637745a18de10a821d3497080f5298505fe2ad84591f0e4bea086c3cd010600ac3218143010606d44af926316de00ac3348a012e2e04346ef81b7177e4eb41138d590202061c20a858504ba15844c68aed0a3e175c259817e844f020c05b8a01021a))) (q (ReplayFast.packedGroup 6 0xcec1d482d30e8a1d7467f80918bd226049db8961165e02446a2414181b6105442f822701b60204021808510be09f49758f6502fa07ac77f86fb02821612113c415000a16242fc83330fea1fb420e8eff259202640f495388283193c3ef8d7f13fd036e040895901b602041fa885f2e2e05040eb82131ed6072c99992e5102a0f5455d8b5d133a1c54140814b13ea0abc9c58ec7296a4f64bae82ff259d050606d91bb10be020412e974107ea010c1ea8db923b6008c0a08199044e20f4409922f082d089e2f482271f81008e210842300460032113c1c3102a5c5c4ce814102fa473c06c814ba5a611520a0c5f923b64cc456a96c5014a188c20b40db8102036cba0413fa8be272c4ab928711e60b8206dc08100560f5406d8e350cb6340a06dc02b19d64cdc42a82268103020442c8c590282020406d8249057e052c1f781cb07f21a245be895518ba59dc4b5889912c6248c4af9263057e20dc47d827d27c21da458b80dd08d6574c1698ddb01b24e2c4378c510df615240438b4b08fa04fcb848c5487df097448389928297020406d8141057e09241f7814b1851106e13e841526420f640428503148e5a9a15fc8fb04fa0fd4179964d299a5b6c3eb817d134602140cd82bf246257443fa819d001a0fa620e8ee924a1092647d827d164a290466b8249192a140c4fb8c4103960fe41f78689102a11ac355968f2ba60b4c4b1896b01b21cf449188991bb650cc658938b0a921bec3dd813f16960404a988cc284930bcc15f96db265a02120a0c0db04fa0504124841b19a2333c6478c83171e53dc1f4931503620e1c66d89cb0fae23cc95d833c883712fc124c14101b60204124890b122a050404080db049219042dc841a849309f4124924f0a0620922dcc993121623947ae441b8282020406d8c8719ae20142dc841b249e294a2dcc2490835050662c8141097f036c3208c5d2ada17a4625831716f9050662c8f6b18be040e62e93b70b7230a206dc08110b23164445810301b60fe4b8b81cb102a020499992e504263dac0a08c5d18923dacb47896312ae1d0c5be4141948231d466b8b9516ba26747df87150502021416989f505720504611410381b612fc3468249037e11ec3208415260a0f649db8c851926040c657468d8c82224c44844bf9ed61a3462e8c492d1e2b844b18b8112ae1d0a06dc08110b2036a20dca431881036e62c80db083511ee47c8c9488371d2c53940db81b602048dd825d18ba46ecb478961137a257c93183f50386205447d864118be20dc9f080dd18921da43f0847b10920a041ba874523ce26c4355841b16b911ee0e1847b0ff6476c25f82af014a02640f584170c462b5225fc71510565f2c20e447b9362276c0f5847a81b702044448c83187633446678c6f25360fb49d484bf0702272c2f688f319564bdc39080da8b6330fcaa885b091133174625864115c217a463a886b18551f1e13e834302fa4f6c042819d0b5b09f4ac685a12762303a19ac34302ea0cf218bc80512c653ac7c1408198b22c5c18b80810b5a217c62d81cb07f2204491797730486190440a971718be03745be8837234a25844de888b04fa1a2417a87c70fae488442483350e9a4bb45348c528f8f09f45be91a512c64a1c491881124160d0c628817d27aa021c4888e791a8d16b658b8c590c8216b466a8c3d299632422d6cc2918be16b4626474b93ee3132040c31710be1d2c3b28f6b0102021462c8beb04f325843838c4904f22df23a5d1bb04ba31641fa8811245e2a740e188151c9e0bfc27e905b2b52227c3208b1714ee25844de8c5f189220dc3a587d7105e21241578745014a5db4169474b87ea393c17f81c3102a1814408922f113e38b4acf817d23ce543c20b8199010913f644f828104fe4d9a18bcc59162e280442f8c4b0e96222462f831709f91db60098e1a8e97316c7b58a4912c64a1c4b089bd125e257c93183990c82101c2a68b7d18be287450c81b10bd620dc405945f27fe285c3b4876b0eda31545378c491d8a09f403f91a303b60d1c0be83430fae21243e383d70e965282537c5eb036215341bf892b277629bc0ee808500fe31442fb872308b253c424d8c53084a0cc4a0a4a019852317c5008b1694ef5bf49c0854d1959294e042864714a529d60cd8d5e94a709f404284cd0fbe4fac37d8a530ff1224e1e5889294e730ac536c3cb185d29a63bb8d7894cb0fdc44f91e716ba0beca8e4a61965a2dda52fc1d72e81294e0be89fe94a333fc1f6822694970f54719495396362c944a98b2294934e04b3b854d0bd62e42523c17d1ec9052e320814a948b0fac6264a43990e3254a258b6f12be5a3c42c89929457388402a8d009423309402a8ba4941b0f345fb4a0b9c420fb467d4a079d0e27ce73f8d1a845308a44f94a039b9233ec10092711c410c5e06e8a1b062d280662c8c4b2906316a4c9cccf192630fc4c98cd693ef1904a658c5e93e74edc68f42279dce089c72f49ef8b72317a3b1cc3d186a1d8c58a49ed8402200c4f0c8372369274e40187df2d5a4e624dbc4ad2c29269e6a880431881266eaea833c8a071a441408502931b2d8474a86071d410ba66428b9305d2335a4c3c3cb145525ce6e597c51ccd06060c0908092df34ac7318e9a92db0f3474c4965816e022a4acc0b710ed25562f585f1199d254e58789a51629) (q (ReplayFast.packedGroup 6 0x86ea6e8cd6836f0a04136801b082a0fdc42e8a9d26721c448f381b70ff62ae4947865103ab1dbc1df41b780364ce437d841507b205bc2c486510ede086a0b7c08518ba53742f189d2818f0d3c04093d5293e05ba040c2a3267202a48d8871112fe0e4cb8a8737276203dc06386a52b1e47a2011c01b0cc6095c2ff8f6b082a21741ec8a9d046207540db83d5004648ac040828104fe0bf4121824926723e4c05893050b3636e43c385cd0cea49246dd9399139e23044618dcb295e3442121d49d04861fea124c01b004648ac12b85ff04623dac42e8a9d03aa020413f82fd050206dc1ea841507b20924ae09643035206f4042844d005e0ae418b82d72eba36e43d689ed0fbe2d5c884424984ae3dac42e8a9d082a0f640be81e7010a064c670802f2eba4eccb1d41e79b765a9c6dc4081a456095c2ff823110ba198c1a782a927d6029437a86f703ce57040de802f05720b4c168975d2a31008e12b885d1ed62a742ff823103aa008c136828104fe0a9417e81f303f606f401781a50572086ca4e95bf23d1008e33182570bfe21740118f6b153a08c40ea834f010202c40de8f7f0d3e3bec15c82d305a25d74a9041d584fa38acb19834f01621a7c01782b905a60b44bae95212a324faa0dbc01b04ae17fc1188f6b10ba2a740db81d5245652743fd93eb050209fc121d28f044d08c604c8be4844f0bf48f482b91db5075600d81b724563dac12b885d153a1054113828104fe08c412e8243038206f401782b9049207cc0d28ce12eba0752124c01b1ed6095c42e8a9d036e48ac20a8227050209fc118825d048607040de802f05720bf42eb82490bfe198c0f39643010a0c5c1708c3d19a631c46e585e327510c5e15c82cf062e4ec4a8c830923d10c5e32996832546135409180d685c30b5cbae89490fce4af488d424384ae10541ec85ff0cc657040fd817d2e6a026412182bf84525a9c4058c8484bb33546438c7519ae32c41c087e10dfe4602118d22b153a0f6433193391f2602c4bb293050b36535462e876305fa06a42e685250cea1094a7b93c50f02572c16b80d918be4e5c4e489cf125e2304118860b0c2e132c629424984ae10541ec86630bb2172c4008fb10b8a4c140be80990452090e042840d0ca23cfc67081932eba4ecc269936a845308a49cb96a7139231cc65787070fce5ee2114c647190e31d466b83810fce50ba113c66305524fac15786f50dee079c0b741b79ed6095c42e8a9d082a198c0db9629293a1feca32949f15721b0c8f386510d564ce47cc9765078a1f343c090ae836f3dac12b885d153a17fc0db826d04fe0a940f981fb038206f401781a50572086e2068f3f14624ff40ead3b305ad06de33182570bfe2174011808103820d3c7bf816f93b63122040c25710ba17fc33195c1260a07ec024809903ce1bac23185d12d0625fa011c5d90b9655bc98286932c35006e04089650046006c8dd816f04361d9412e416f8046006c8dd808102de297c12e416f90b20fd41218a9d02de010cba0416f83862054408922f1c9e0bfc27e8605113e05bc1578833014a1fbc9b3416f9c9e0bfc44f8719105e479c7168199082d05060d88f0481b709f41a1833d09564f542d684a8804702044b2801b10b2036c13e80230036020432781411ed60fdc762889f036e20dc0b781d50fae20bc3f9938b010a574c60a87451de226cc5e541d5868612ac9ea940b2b8505be03f8f6b0c9e180439193eb0d321a74407889d1b922f2c4d981b102dd06de1fb8ec500fe227c7b5821304fa2c2c7438c25136606c40b78ef7068612ac254957b04fa1c8c2d093eb2a32303a0b7c7d70fe63c1404241418046280c04040db80465d04040402380360204021802b0b12008c002827d036e1fcc12e8ef710b20d0c20a83a907560eb44cd82d109ba2854a8c834f27d61c8c9ea40918b7633ac1bf8d1e80bf01547e0402381020e4432d802b1f81006e040896501b6008c7b583f710be017c9b094cd24f24ccc97282950572048404886950036107c1f4409187ee49e415c9361052a4b94090829705e65b6c999964d02de227c109827d08d62994ae986cf0ea6466a02fc0230102075c70f80db0046217c04081d71afe3b1403f92eb1ed6084c13e8dc900be03745e58a6503620e1c43c87d70e16229c77b82a911e252e202fcf8b1795008e06d805f07ea46ec17993612e2e49e442f825d1d020a5415c80232f9d017e06d808100be097420a83d901220afc5038e211cfe04fc5d04091830e02446e68ba314fa354a048c5e9130208a418b8b9880bf036c040814101220afc04080db0282089c04883d904fa193c02f88fb25d607540cd960706761f5c3f683a905a60b443a2875d277a28545bb8b0b06660d3cb02899d0efe540c22f893e83ab291c124405f81b609f400281d50b1217e40cd960700be1fd4aeb809903d254e4b0d92c883ab036c13e808105c2092434789fc81230f6413e8005008607542c485f90336017c19d83a907560eb416982d10e8a13740488dcd1aa60d646a0422782820f6406d8e2b04fa0204327885f2c6623ec975822705c2066c7d1960706761f5c1d482d305a21d143ae87b90f5629347b68a6106664ef41f7ce7f1a9d0cce6a88ed717663b7a170cf6502fa092415fce850b4a3b9a124c0852d4e3882113c3d904fa010c0ea85f90336) (ReplayFast.packedGroup 6 0x19442f9955514ae03fc5748af328da4e6cba440ff8ca217cc2c4866311b6590c35087cb276203fc06582d6836f19442f981b7002a11a20c0c41507b202147c68211079a060471e96a71c7d0846446821716fe0e1c639413f8036008c12b8f248073006c01180390422042e42d8243021604fc63a4243879637ea108c2511e1507569f587250ba20b0a085c3cd0216341201cc65310b6217433182570bfe4ba499c867f2d0608c49958da3037e1a7c00680a52e6a00e40c9802f0422075425886990d363cba0eac6530cc6118c2ed95ef102e1f3c8fc4039923e220c0d240238036216c00d80230072217413e81d5048617cc328890924a220ec37486ed27d20a9a121c27d04863bfc4fa938b27aa51c4ae9424384fa1fe4ac4919083ab09f42fd819f0ca224240db93390ac616841f984390826542c1fb41b78ca2198c93082ed1239067e13e819f1dfe02a49f581a18d1e3f146bb8f64833f09f43fc9589069e1c442fd8663090e02a46bb81a11572432c0b885da8073006c42e803882df021472f88231a2a54cc4044081a43613bc167946e8073020420981b7003602040b780230cee19f4121828104fe00e4aa2824914d60edca4a82c90596067c27a95ea8073006c011816f036e020433b867d048619ec1288a9d0d3e02143fd81a324360e441ea8db90fbe2cdc01c87ad2f8a1f6201cc27f0072198c42683f72de2075400f8f7105920b2c27941d5805e02cc0bb81d484874fac15789f5247e4e2c347869b281e0ccc1c941b782de006c040825100461beca4f81b707b20b8414087250dd21bac12e808507220f5412142e1836e05bca4f86fb003602041288023075e194c17085f307d10b861ec80850346276c121c2e1048636e20dbc16f293e1bec00d808104a2008c33180390cf619dc33e83e9010a068c1c883170502486c39286e7061229ac1db83f72e4a0b2c0db8b6b078a211c7e443098e4a1a6cb78830902ee586a1fbca6b021a0eda18bc317075d0fa633185892a8e590c56c961b003e4d1218bc1a3062d0ebea90831f05b6004cbcc834e862f198c18b869b0dd21bac37682a72b6a0ccc059801f00da0c243148da48667005c023830914d613c218bc5d10e4a2db4349844509de0ccc3a38a6a85c3191c72f89c72c2e5cf44ff413f98c22dfc639813f18c20fb4615416f8102104c0b741b787aa36ec6dc9399139e23043ec813f29c6340a0b7c1b7003617ec0b7865117da008caa28589245602041288a9d0cc600e453583b70cfa0da417e811d0776470c41e88db02fa4d14a9c82a9055a0b2c03f971305c20f546dc8db72ae63e3a170cc5d162e2df43b182e10be253e40ed8e1918be3f1c45341b78102104c18b827f050202140b7922b003602041288a9d0bf6008c33e839107aa0da41d7845b093a01fc0db94fd0fb10da604e93ae862f008c0d187fb010a05bc915801b01020aa49f582af13ea276c03f80a91892104c1288a9d0bf6198c01c802f0b1e0dac0d481b79b724db43ec416f8102104c00d8023010206dc38d871104a22a742fd86512aaa479c0b7827f2a8a1bec1d7847f14d60edc1dd819f0cfa11743eb95ef06d207fc1f991f7291a06a41e2831718ba1d8ca7b89e118bd0f1617083178c9e0f546dd87d91b7220dcb9e85f1103e26bc4de88492c7e36da170cc5d13de1d8a0b7c65104a22a742fd8413007205bc2348af307e506de0db82a504fe09b401180850e361c4437d801b010209441c883d5062e0b846dc43af8072031a18bc251153a17ec1ec80390cfa0c5c063d1e705fa031c017439183461fec62e8c490bc61f8c25e8b78836f006c0118081010a068c3fd89db0e361bec1c8809d08ba18c42fd8563036d0e461288a9d082605ba18bc45d036f125c2128db90c8e5cf4a69416f8e361c4444f91e7069e02a420b82fd018f0eec1818b5c8103008c00d885d0102031c13f816f06b206dc1ea83590ff60c5a1acc5890be60924a4e95ef06662bccacb95eb055a01e41e0433381664812124c5f30b12198caa39643003e05c4a0381d5aa720ab20dbc7fb034606da0b7c01b00460204063827f050248ac20a83f710ba2a741ec933902de075410a83af1aca551ca1e82d682df02143fd81a302de0f546dc8d191039075699c85fb0cc6162420686512a8a3b8c2ab878123d20b5ca4e80f7004a551a0b7c0850ff6086c62e8d192d4d031e42e82a927d60abca4e86f50dee09740d189db018e4e2c1248c48818f4ce4054951912fd020600d885d0046020400f8af3018e05bca4f9547036e0f5418b41b7aeb631220b7caf30df6006c20a83d9267228540b783d51b725d5c170416f80364ce42fd86fb082a0f6442e81b70c4a0ebc33f82d7091650f479f816e818f008c0408af3003e006c20a83d910ba031ca4f954713b60754042431faa4225fa0eacdbb1b720c7cb5340c7a6721c6c3184081803610541fb885d153a0f6401180c707aa0204136828104fe0a9417e81d5240a527c37486eb04ba0c5e6dc95732c8a43f20eac26d0df62a7499c87111b72479c17085890ca255140ea42e1810a178c4e98dba81032a741a78081281e4f54a4f80b31e7e011c124d6450909031e00d841507ee217454e83d90046031c136827f054a0bf40db9205293e1ba4375824904bb551cb21817123ed0926042821b1a320afa121cc1313a5)))) (q (q (ReplayFast.packedGroup 6 0x24d4791819f03424fac8d785d11335061664a8b952e9e31020b7c87319d9010600d885f04b210540c280411cbe344c6398201079a38f41fa92711495010642f801b04b20b54042841507b206140ea83cd03ce05bc1fa80411c7e5f1471d416f8036217c16a808504b210541ec818503ce068c3ef81d50c92178c3fd8b3702de274c9de879d21d5079e00d828b2b8a1eb443696a683ab178c6388c750c8e1f7c4e993bd0dfe1d346338ed318d1061600d885f04b210540ea83d500360b540428cd719a620dc3f381e703462e4c0c283cb06fe324c1fa8c8483cf006c16a80850c8e0a2cae28caf19721d3499a864483ab0f5400d82d5010a178c12c841507b21fec0ea821b1b0e0c8cb5341d580360b540428259082a0f64bbd94f700360a2c4368228836f42d41908323062242820d9d0b7062242e20d2c28104fe13420c0d5592a5a0b6a0bfcec72c3105de2f8817682f322e4b6e40d78572035a0bbc38d1b0d03fe34b826d04e21a943b082d281c71d34b8340db8c8a2494a3940398d361c3c40787fc80470aa459893ea8037036c13e801b0046213c01c85f30b12198c42e885b121206dc909817707ea104c07f8a9d081a4ce4071869f247e26fcb0d4177a426216c42e827d0ca217cc2c48663082a095c33e817702f248fc41d961b052e07340598fc282f3168421c833706e24b8c24b82a3092905de2c4834307e6575c91f80b3039a586a06dc01b0046213c06d413f999a0b1a06dc01b10ba2a7406d810b920a222a071c01b10ba00e432885890cc606dc07687a305a20b6c79f94052769036e00d885b10ba00e401183f52376227c12b867d01b62ba457980e3036e0a0413f842f018d038e44f8651088251942cf967907ee161c0bf40db913e17cc46d96430d26204c1ba916d245e45fc0db40398036217400d8023109e00e400d885b0a1209f408580230cc62a7406d80e30cee104c0928fc5282251ec78a947126ea2af43bb958b276a1a2456b89be824b09f41a183352b1635dcb588285294a574a071c03904fa042c011801b082a038ca088f1528e24dd4ac4933927aa575a071c343067a35dc1b3836506c6012472240db803600e442d827d0216021401182571ee610540be83d901c60aa406d8aad2d4e37ca071c257082a070c2ff885b06de0d8c19e94111e2a4dd455e83c081b7006c12b841507b2008c7b9817d175200e40c885ff046258cc0e18a9d10b6142413e810b010a198c18f96832eba1e1c09195d30e8a1d7cb0d80db2d4e330459183ff1e79036e5ee8cd68073006c42e803880830f3407140398036216c020825704a200e2020c01b10b61fec0858085004610541ec83f9024a04fc1ea87d90f060f3402080db1bbd04fe0d1821b2eb6318c5bf8c2b134a31ca092c85b0ff60214323948f1ee6070c5d480a502fa06940f381750fce0f544f1829f06ee200409293972d4e272465787072f71049666b8cd5262e32c2085c02300360fd48dd97b110ba216c44f86770cfa042c17993612c9a49e454e96db052e0a5415c81252ba64dd436483f700ae031a092c89f009e466c06386cf07ed042e011801b2376095c42d885d2f6200e63fd808500720f543ec8041167e36e406dc7df2f8a22dc68840419cbe34544898b588073068c5be8c490fc63172011c01b004600e413e804101fe17cc2c4866310ba216c48481b72426042c06d8251081a4ce485e92512c3601b49ea40db8036008c01c8041024a1f5c33185f304fa03fc42e885b121206dc909810b02fa036c1e681b31bbe33746de40db98ba036ca7b94f923a605e41c38c87134a30b2092c85d1212216c13e80ff1e7e56342d6869b16da4942085c58904fa0cec52783f302ee586c92840ff8be6095c53a40db970254945ca4041807209f4011801b10ba216c266804104a207549f593390ff21db407f4041824a0f3400d8023010a216c0858125027e217402087d71472250c5b780db040e3a8469791a91cc9036e48c89728083006c011803904fa021442d810b25d20104092813f2b124d1433d885d0cc60cf406d958d1aee0b9cb498eff054e1a4c02b86fb2c360a34b208181040e3a744c68d2e830317044b9413f879a06ca092c0410046006c01c810b2b160864ac4934502fa4ba433d867704fa216c358885d010a191c2c18663024a1f5ca08947b027e53e42cc8f051fc2250c03f92631dfe575c55c93410c7212840bc88391f5230dc61f8c3d27f231020bccc77070e324a09fcb93172a04fcb5341258036008c01c810b008256249a2817d25d219ec13e885b0d6221740428663067a0cd406d958d2d265ac477f86930bb6574cb0d84510e8a04940bc88391e5a23ba0bcc01b10b6217401c802318ee324c1c387c68083006c01180390216198c13e885b0d624ba433d81cf0cee2174042864706760d0c5278f652d261f5ca08817f003e005c0bc81772c06176c03f80b30c72114422c84a100820f340d981831e0a06b40d88d168083191c2c18953030204941088839008230dc61f8c3d188214e47cd40418cc20834020421198ee324c1c388e0824b160c5c98b7917062e042f181248303553409f8f8b190e30b44d28c76827f2de45c183e71701042e12b92e881ff09f460793b126ea563201cc01b10b621740118039027e042c1288415030210340db827f01fe155c89e835881ff) (q (ReplayFast.packedGroup 6 0x1fa404187450295046600d825300aa182207fc055173100b621c8567228100a600d800d04b2316400d800d04a601040168b7d0bd6195479085f7003603c4a6386412cee25844de80d707ea04143eb882f0fd22fb40a587450eee212440a8835005226fa06bcc290486317a016c01b001a094c042802d17d5030e320816c8107190c00d825300aa086c41b88491386259c8d38b9d2ced00b613c8084801b00b4002800d0186010400d841501061014408827d09f206142c485f7032a1fcc766929d13ae0cf438782f706c64efc153842107e24b9c35582bd05a102463f98f3681070244041841507ea00341ec804110b608a2048c01b01ae03fc041841507ea00b4002800d0186010402185f7032a1fcc13e809081af020c20a83f5001a0f64020885b0452006c0788083082a00b402080430fe654f2048cef713360ea4a8c82d127d603ac41683b3039e3532016c041001a10541ec885b0122008c06b4017802e00b40ba923a81af049462c40939c2a0b6a048c41507ea010442d80830b26020c20a83f5001a0f64020885b00aa095c02a80911421020e020885b18b2003420a83f50cdd008e0418876801b003400d8415008210cc202400d8082181400d8093018610541ec885b07ea008c0cd81930332035c08c8e5b001a03fc327818715fa296c55d8acd18362c22006ce5b0b12181404980f10caa0f74a6396a902f215540a7800d024e07ec17e82b90962174c31c82d7106a5bd43a287d70c9e3d1c10c41198332064c0cd801b082a0fd4020860501260f640f380ff030e003408c8a2f0ab6067a0f3c0f108da531c0bc819f833e20dc0dd8cfd106e06ec321820b139e259c3358cf28377190c3e1419f8202340417883d51b41035e0618023003610541fa80410c0a024c42d819f01ae31620cfc19b0036101c07f81871476290451981bb1442289c60d8a3c830f06640c9819b005e3ef415c82d105ae0a04a8c93b1233e089a06bc0c3004606640c9801b082a0fd40208605012603c4a63817918be006c236841507b2190441b8207189620dc6c840238036010442d8605012610541fa80230086061c92e8e2115ea0214061817d07b208644e4870703ce03fc32b819f1a7e08644e788c1139220dc32f86490b06080449484a11b3628bc0178fbd05fa035a0f3c9cf118203c4a6381790202372467d82012d5d05e6078817902b5061e0118043082a0fd4020885b0b25008e020885b18b2006c020860501261054011925d15ea021431e8c5f07ea0f6442d818701fe195c0cf81e70a4a3af408c9393255d067e00292c7193e173400687811f7a0bf416882d7051249220c3c01b0082181404984150046497457a80850c7a317c2ef83f507b203c423694c703ce14940cf8119255e00bc08882108047021400d841507ea030c0be83d90082216c0118cd1187631bc641864704321f9c89d89c9196e1c1c23697b91955008e04285df0c7a160c00d841507ea030c0be83d90082216c0c3825d004608340f3819f28be528c4e487070b2e37dc233425d8036030c0be8085030e18f420a83f507b203c40f385252d51067e6e5854718f5061e2ef863d18ea33546fb870712c255943358cbb08da32c2061c4150082216c06185f7030e067c0418877000a5e743f985a7067e0d0c90e82510b12204476683650905067e0cf81870082105442d8c5907b204963208124830f010420a83d910b60fd40cf818718b208a65e58a2b043207564e788c129c633ea0c3c19f082a0fd402083d910b60754114818704ae28aa114c0550452095e5cc8257234d08a602a8a111a3e2a4c68a421b80aa16720eac41507ea010406183d910b6067c32081d527e208a20eac3f32dca5e74417864103aa20dc10d82432a56095e934820a84372e445c08f4b170d07563208c87172a31d466a8c412a560dfc343970721ee1e7486e4185882a0f64020885b030a022c020885b082a0f6462c8185810a02dc10d41258aee0612061c1250082216c0ea80c284a30f344b74249879a3a6a0eac1d5024a021420a80b707b2086e0c2863d0aed07560928415008249bc20241258082216c09280ff0cae075400d841504fa5b6c10d834305f20eac1d680eb105e44049b18efe8453317c614883718965ba44058bb51b39079e04285df106e36744058c4a83ab006c020885b024a10541fa83d9033e008c0f381d529f6164c6378cd1190632dc89d41d5810a010c65a822903aa090eb748c4a83ab2e240ea874d172108a66438b95125631d2011c601015e1c8c1568023093e5992092c01b082a03c410d8124841b021432389a7106e083210dc27d23065b6a10cd45f1b91084641b880b0a6a36720bcc0f1145e4b0c17e82b92da10496092841507ea0f64020885b02f2079e04289a70c8e20dc0f3820d8086081e61e8c2d1e9630ca0bcc04110b6067c20a83f507b2081c080817883ab2dfc5ca913b170105e6042864703aa010c5be81792a55081e0cf801b01e205842928041082a216c1fa81d5010a010c13c94d683cf164c61d41d58b2631620cfd46700350496769801a8083010400d885f04b20b5420a819f07ea0754092801a83ab217c0208935003506869cc83cd139e34ac46094e2824b09f409294111e2a51c49ba958b01e24c220cfc19f0036217c12c92e8833f006c42f8259082a0b5402083f504fa) (ReplayFast.packedGroup 6 0x10a045c2d31ab5021674583d31925020e1388ce480bf511c0158c4880ab01548af91670f2245a202ac0550f361e548b540558fba4582021cf2b0f321e7c8cc40418f2e1e848ca402f805e04b409a9064805f422409d903c805b17e4020401b8036010c01740298fbe1f9c639401b800a00b402a801b0c2a00a41fa9279113e050a00dc0050036075c621401b80aa1904002866900360fd419589ac805b00b476a401b816e311400d8c26805b00b402ac02f000a0f546aa40418332597a017c005188500b62fb88110b121fcc76689d7005a199c1fc81cb0c5e5dcc1bc85db05ea01ec1508ac70686067457b402d81ea00a605b80c28037532c6234005800a216400d805f005a00a401780550c2a429c0208a0d010606844b6408380be0922020c0050052006c020805f005a015401782530492106c70f4055803601040148615000a00bc016805f07ea3ca48dd971726c249e40da82b918222bec5e5818300aa20dc27c964d052e1f5c77887452ba603bc0a981491dfe427438a80c680ab010402f80051aa23b9c10081ad23ae4db406c807f173e574a014c05500523c5c00d4029805200bc016805f04a100a6017802d00be00a40418e2107de021450589f2810b20dc0ea93c0810700a4017802d00be022c041405590b20012017c0bf005b006c016824d2fb200a4017402d800a216406b80b7010a015405d802d276d02ee05b8c5e810b001405d801b01ae02dc320804104a60a2c9908415150202141ec85df01fe335c61f8c93195e038c65c9473084e258c29d817d1246437c0f985b7272103fe2ef86410fbe03fc41b880313a64e649de8d9d13921c1c2ca8471194d03fe6588a591975035e320804100be006c00280bb1e5246ec17981b5010a2bec5f589610e0e382a05dc0410116035c07f80bb020605bc5cc410381760104187805f174634742f58a512a2503fe08180d798be02ec680408b8082006c002825304fa02ac157961912010106020805f1b6a010402f85228083022c02080d7005602ec67540d79892022e00288590036001404580b701ae29b412680ff13f203bc050827f1e9d03fe020808b016e11ec08288c901fd04161748c9281ff17a41e58d87071a2e0a06bc08b016e0104112847b00aa29147e68b7c8117001442c83d5005201040458b79188213fc61f408b8082022c62e96d716f9022e02f86410082335c5ca954f147e290427087e12a560f241fa896300fe255c4f3882110021bec91782af055a09fc1408297018e009427e40418036094c00280ab256e0104320885905165d14864817d011602dc631847b18ce288463480d728e60f641f5808513aa30aa045c01b000a094c0558859082a0f647b58f2900824adc320828b01ae010c2fc95ff035203fc6898d152ab6342c68485e9011503fe32d8e5113b2394a06bcc7318ce31d463485e91006022e41b91288083006c002885901ae02dc23d90c902fa0104185970f0bf202141e58c93185e2914b5340418036001412980ab10b24adc14580d7016e11ec4c380ff1192006c0028253015621641459745219205f402082bf0116021207fc47b106e1904a9d80fe81af006c002825310b210541ec8f291ed6035c1ea804081af0f54320801b000a094c055885905164adc794841507b2035c41b80ff8232041407f4119990a31ec63e85e929ee44a2082c837070248346578159197103fe41b920d0e5a272c4e7831d12ae259c7b380e3995e445465c40d799ae321c1c085a8817f017c62c408b837e522a02fc85d000901565c9954d187e5d3c6494041985616c4620402f92764fea016ca450af230ba014c5f50035001600d8f170009008e38388b32f262894533400d840250dca7140058046001400d800d04b2022c01440238036003412c800519f6003400d8259000a38740148201005a0104006801b04b20014011864f00aa20dc0828e0301ea00bc04293871c1a160c9ce4055801a006c12c80051c4100be00d83f505e649e49b092e314d65b9ca42402d801a006c12c80292e8200160208029008602dc011801b001a094c02a802d005e03d467a8cfd0fe600148d38963250e25842f585f70a821d3405f8ced0362076c03f827d054e0ecc77f402f8052006c006825300bd00b6014801b001a094c07f40298052006c006825918b100a6061800d0052190400d825302a22df42f5967712c21c1c06b83f52e2e1d22014c01b001a008c1298b7d18be30a441b85eb2cee316c62980e31891008e0068029005a008c00d82590115008e014804100360034011815101e2531c12c825302320fd417980f524b249e404281cd038e0ae401782871af20cf419d87450fae20bc0be804900ae535460a8ef1106e28aa08cc00d005a00a400d82591405041610081048107020c5d04105a6ba3722041cbe7266e3092016c0290046006c078800d04a6010405b80430b1217dc3f98f210caa0f7479b8005298e09f4ae98ef72dea0b4439a91fc8053006c006825918b2030c320801b001a008c07894c704a601040a88b7d0bd659dc4b0870704fa574c1688757057200a419e8e0503a500a613e82fb05f24d8cb7540238036003412c80410052008c43f801b001a096402080290046030a014c029001a00b400d82592e8100b6020800d0036094c01480430caa00b407f8f2101e204641fa81050fae))) (q (ReplayFast.packedGroup 6 0x1034a3e81fb0f7a57cc28c80ef048608942c785670bfe06f4715867f03ea176c3fd862326f21b5417480c08acf53ec2c341fb87c20bec0678d6d01de50a42ae83e105f6033c6b68149081a215c08a8a4d03c6161408081510ace18ec2c385ff037a07ea2c3c3d3080e0fdca8081ad011e08bc65c8caf17b622ec2f784270e0e441c42385948acf0f8417d80cf1ada052442b855d081a159c33f44cb87a602ec6298b172b8a2df21f0c3d307c2317a25fc4bf1fc900b60cd802d2bd50f8617d858510ae0f8422f845908c2175c2e183d3080e09c462e8c2901764e6401a83d116fa272458182550e0e365c13e8677099653941fa873d058e38ac73644cb98a2314c20883db06e20afc62b87ed099516161e994ed18bd15de13f82da87c315748e2851d0c4212d429085770f561ebc1f0457996fe095458c43e18cfe0f4c1e88c4904fa0abca5582da81770f4c6148c5f18ba02ec1f0457790ae0bec2f985678bfe15561e983e116f90fde9e48b7887c30f4c62e8c5f18ae5ca461442fb90ae0f4c203855d07ee17fc12581bf254a352c33f840d0c4a4d5c1ec94f305f630642a383e085f70f6412585ff07a609c499283a918ae0f4ca7b81bf0a8e321c1c293db13d205f417d93c28a8f4c64b5343f787a631741e9969707ee2ec4297c52f0a6b0f4c62b8c5f18960f8c9f7452f87a619442f98c5f16fa02de05b8c4a87ef157413892e5019e046c1fb966f0a4709743fa81fc87ef0fec1e9840713be39a4291880307a217744f48b030ed2109417992cf14d60fdcbd98d848a4739a41e98b951f7e4afc63a850982fa006a0eac1d51961140e7f38135202512f609981311f9504ae09584bc89ff1fb498d44fd8e161be2217c42f1939130e8319023098645da0c6c009231244e48aa92990319130e261917489f309c44378789058e147c28d941128ca01dc36b8edc89eb031403a8e6c89c308941df44d589aa3f3c00444d59f9e3f620d2c6e70349006e179801a87130f4c1c583891725134e26893cf01651346035959886273d447ac83131ead13366f88dbf266e33c2265c5f92bca4aac93f44a98fa6210216cc1a105b212a203dc01d00f60bc225fc135025e3f72095c133025512f681f813d207512a63e49548893f51fc0f344878f9a5c8a096d0e320a204b483c448387a6321a23fc1931cd900e6347803888f705ec736446d88a24e0a235c005160511a63b98b8488cf00dc1a9412b9f9e40fc095906086ff119c8aa437d86fa2e14632837f18f1119e3cd915688ab0524082405581e20fe2021c7a72b2a19ca020c05500821e7402144458f7a1c7c4314441989a0f1c62744338e165882217cca303a63292211c1ad1e09108655f87f10679107e93c82b90451107630281ab2516512200dd6db003506060c0801a81bb037400d40838106006a049c0930035031e063801a88374bac00d4417909a006a040c0810035105647d801a88274e7c00d416b82d6006a18ec31d003510464bf801a880b1e8c00d43098612006a1a0c34100350ffe4a2801a87f3574c00d43f5aa2a006a1f9d2f900350fc6740801a87df4ac400d429b8536006a16cc2d900350b5e16b801a87d3593400d42d585aa006a07ec0fd00350f9e67c801a87bb581c00d43c99596006a1e2c7f900350afe15f801a87833c5400d43b3ad9e006a1d7d46100350e4e7e1801a8487090c00d43918eae006a167c2cf003509fe13f801a850f0a1c00d42c98592006a079c0f300350b2e165801a85770aec00d40ed81da006a13ec27d00350e063aa801a86eb1d7400d42db85b6006a1b9c75f00350a06140801a86e31d6c00d42898512006a168c2d1003503ae075801a81df03bc00d42b98572006a1b7ce0b00350d96a948a3886b7247400d43598e0e536a078c0f100350cfea8d80051bd90cdeb138e6c86670b14419432ba46637e20d2c73d03cd037606e81a48107037404140c781ba031a0b5c0dd02d50c7e06e86a2863b0374bae431781ba558a185c0dd12a10c2606e841685fb037497642fb81ba21c217cc0dd24850bc606e942285db037477642e981ba4912170c0dd1acd07f606e81fc8537037414d42d981ba39f216bc0dd0eed0b5606e841085a703747d3410781ba041a162c0dd25090b0e06e852e857f03744ce42bd81ba4e4a145c0dd2e310a1606e939a84f30374ba5425d81ba5cb212cc0dd2da5095e06e96f484a70374950425181ba5132126c0dd2831092606e84d0848703747de422981ba26fa113c0dd1df1089606e82fc84370374ab0421981ba478a108c0dd24f5083606e91e6841703744d5420781ba47a20f3c0dd0d55075e9cc8ce31dc907569f78cae83a7191cb2441cf8f6a05e20e6c0f505b60b120dccd3507a630d20dac13b2b8d06ae30288328343067c1e98a1a833f0014546418784e209cc1ec83b707be2a120c2d4c7003505e6169801a800b001400d416f84e209cc1db8a8482db1a3caa941598c46547a0a8c0dd04e206aa0a7d3e102973fa41ed4143804622ea092c8370c55046641b872a820b0b5c00d410386220c7487e40ffa2e20c448bb40f585b2006a071c4af248e13ba06bc3d92f9902fe05f884880370dcc621802b19b2310c1e98d5b0036355c1ad8c42818706e41f689ec817f1f5c4238b5e8177593c9f689cb0fae4a1cb5b9642816f4c347c040418082) (q (ReplayFast.packedGroup 6 0x68c72085cf0aba078c27b89db1c96200c06b421580ce157402c802f0ff621743b3817302e20324a8194fe82e34164888813b21d504be30e90fc81f30b2c06bcc651c962f5ca0f864913fe4b2c37d894324c65a8c3de402f8186157433182710b1219442f9885701ae03e4097802f0396176c17496b924d647d43698f3e805f0164061885d0aba194442b812f02e603e49f385f301ae496c206824b0b12198c30e9545005e046cac2972f047208ec0b885db07761dfc8f5417392d22c720b8c51b0a4208ec535412f8aba03e49f385f30ca2030c06b925b081a215c2c4866304e204bc067811b2e5e08e436b825d0a46176c8ef8edd0fda54e418b956f009a0fca097c55d0a421dfca0d92e50aba215c138817104fa0432017c02f20ba420c097914a82e310342f985890cc614847bd82390bb6432c08d825c821b1eac16d40f98be6194406180d724b61574206824b10ba016413885d70baa118422c845f01f218cc3a08515096a21bc9eb92e507520a7408686d716422bfc0f3410d94ba0ab40b882a681f3117c23085d70be61944061855d081a1624331827101f2043410985b50c72091410685192d722b64610414b87aa325a086c2c70f121cfcac3851e81f3116406180d70aba103412586510be609c400a8025019e390c7b68ae90f560ce420840d78aba10343288271095a0434adb95b90886035c18f873f041a0fd416340d78aba12b4adc8271238a4f9c067811b2e5e08ec06340c38aba035c256885d0186103412d80f9003a1344230943b2e4a358c3d784f7055503e62ae84ad0296194c08684432b6e56e41388a130a3e1cf43d581e71b0603247368789032608540b940c380b2313c2ae80d70ca612b4086842510ae016432780c31a7634e41e78d330bc616544a1926327c21da4a7283f52f5d030e32780d70aba194c256810d084a215c02c82011bd237bc6f880c30fbe0f542f183cd1b7e2c0c2ca8dd112860bcc5b7926304564f841ec959081af016442e80d71bd2016442e8c4f00b2217407c8cf083eb0f5468340f98ca2016442e80f90bfe37c499b83cd1b7e37440e1890f2d82066c9188aff0105035e06b885d00b255da06bc0f910ba01646f88803106e2d1467880d7189e06a40e1950c81af20dc32f87df0bc620642c88de5189e0f541e680c304022c0c6e88dbf23e2475417988bb139205f4a6f80d70455052e2eb81c114261472098c06b02a103e602c885d04b6215c2ae840d01f22d1409880cf2d2a583c1f987fb0ece53fa098c11d2a0a04b60968131207204ec8374131826a5d4a08ecc1f21c641e40988ffe81f3217407c811d21821ed4208411d8aba04743d78520823b1ebc2eb85c301f21ed4208801505b6540c027855d29ce07e412d40f981f2033c08e8073029503e607c80590aba05c639082a504fa05c44b4812b8256002426a84be82e3326464b8b1d18ca04ac29f8328829703e402c855d04e2033c08e960f00ee4f9cb9794990e161c7c13e816b02e217cc2ff814b0ff62fd412d975b18c905c62c6811d00ee4304b0786c70cc60be48fa82c30fa233842018bf5259e07e412d867e829717cc2ff87fb17ea1d9c12d848480b3052c39083e102e201642ae80cf05f6052c3d797af0c6a18cc121811d00ee4f9c86084110d8e215cb9780732d2a583c0fa82590e16020a12cd0c107fe16141e9840704fa0af44d8840304b2130c5048b22857b4a3c8fa857c8297090c1f082fb019e05c402c90c12c1e07d42c29011057a1944224885706da194480883d30aba19dc0a58cb9074e32ba0a5c3d3080e00d469d81b918722d940a59398874f14fc47e436d880e0f4c59588570cee494a15ec3e1019e0bec0b880592c1e4044121855d023a01dc9f3972f218207d42c283d30cc609c420887bd0efe145c140816b041a1634a488b1704b30f4c80a904f18a25acc629424387c2033c17d817100b25a54b0782cb223905c60fa84ad07cd01660fa855d00b20954b54405990ae01640b841cd84223ce20b9c30302f505c617d855480b3073402c81f507c20bec203855d10ae1ed42f9865115b23384067827103020b6c15e83ff1c860ce4150928f23ea05cc0b884f9292a15f20e6c05907c204540fa80cf0aba09c41b683a70ca217cc20685a323ba3cfc42b814d0dae13e4a328243039a56b40c086d10a2e0894128424387c21574328885728ca527417d840704e20b2c1b882432a960b6410686350a2a29ac060825923ed0e9e1b6805903ea0bec2c283e10202215c1d382550aa90e9e2ae96a907a6101c1d383f70be217bc65741d583aa32a21d3c3d3080e05941fb807f2a0206b48de822f197232bc5ed88bd084e4a1c870840f03c10db602c81f5243a0db416d85f32cb90db602c921d03ea0ffc16d965d0ca22fb212cc36d0555090e1b895b904a20afc0ff87ed07a20f4c63a8b7f185631cc1d38c6680b30f8408a81f5019e0bec203855d04e217ec313972f00b205342068f990c425ecc3d787ab1dd2515c0e640598c4e17ec80896410d8a0964384824300b21ed416d4243818e1a9c20141f587c20bec2ae8a4d03ea17ec22c90112c82014c0fd974d2cb60524b4041fb8f5e53c20fac3e105f62934067855d03ea12b4078969509ee5c943d782aa83eb0f8417d8a4d03c616140678101080e157433182711efa35b40a4811510ae) (ReplayFast.packedGroup 6 0x10540fd83f5050a00bc03892e527ae0f6406e83d31b7e37bc6f88bc110f24f44a2f40dd989e4ee42978c5c80e32174474844080130dd40bc8129014e0fd40fd812f005e215c42e92a50ad20f2413e80ff01ba01c4004813525ca187425e908880e309f433d8129014e10540fd83f5050a0dd4097885710ba4a942b480b3054a01c4a038c2101c64fa48fa964281ff04a4053841506ea07ec097802f10ae21749528569095a05cc8e2851f1f6a2b2418f87690efa0f6411b824d106a59e425481351c6e4a64b21846902fa390442889cb250e08540ec40dd86ea05e442b80a710ba4a94017812f03f60fd40948415079204cc13e828501fe46cc10593d72a8e47d490895970c3a037207fc37502f215a442b80a710ba4a94017812f03f60fd40948415079204cc2c4827d0cf604143298663046e007c07f80b30d321a84a3282ed2a8604d471b8503042b0c94188902081ff15a442b80a710ba4a941ba810502f209f411b801f0b1207ec1fa8129079204bc20a867b050a198c10a822b0f7a36940f3846323ee48a440987cf09c20ff200fc5890ca6198c00f8af301fe2adc76e422b88661e2a10ac2a527d21bbc610413384fa19ec09480a7082a07ec1fa828506ea04bc017885710ba4a942b487fb034604cc05982a500e2038c6104133842a4b9430e8503027a04ca10ac1351c6e140c19283231fe107ee1ba818c8297052c5814133a106404c099914a83673044646412f87ea0dd401791c90bf6029c09486530ad2198c3908369082a06347398e6d050a163c107873b0f161bbc9a6402f814e215c09486530ad208e411a837507ea10540c6802f0bf61c841b48e731cda163c78e877f23824d0496f843b05d247aa017c0a7047608d411c802e81c7194c3318ac9010218b425786ef0bb500be071827d005d038e42b80a710ba4a940948375031a502c1fa82db054e07ec9c5402f90ae029c42e92a502520dd40c6940b082a194c2b48281005e0ecc06e861d102a038c5648f1d025e5832071c857014e2174952812906ea0634a0584150ca615a433185890be6038c39d86f10f160ba48fb40dd826a06ca017c28106ea06341fa8857014e217495281290ad2037401782c91e3a0f9c2798a6b089a4a3caa340dd8ca60ef41db8633107a20fc06e919f11b602020d9d0232026102c58183d5189d04d694c8134831b03cc2bb413588d2021c2478c9681c715a41ba87bd0e2a1c2c094841507ea215c053885d254a194c3c6866303f6085408281790d7a03cc13e81350366007c03b82f11056551cbac815901c60ef4161818c836704a409080c7095a146c2ea8379031b18740d9818d027a45220d9cb0307aa4f4a09ac37507ea04a420a85690f7a085408280f30d7a215c053885d254a194c58181350242031c2568ac90a3659ec2ea967906f2550c30e81b2826b194c331801f00ee2bcc178882b2a8e5d640ac80e3077a079c16187d10c3a407409a8314842b029c094865310ae15a4331802f0242004c03b821509de11342c491f723da18e439f82c2842b18b4257886f05e2079c3e88a6a83f71c54150807502f20484017c02f159106ce80e900f026b402c1ab902281ff59e4aa340a790ba029c0fd84ad0252194c42b8569042a17fc03380c306ea0fd41f380f3082a47040bc822b2e4a486c3d7822d238a1754230831d0326590c91a967909c2100416683a31c6e06cc07f90a3064604d4843422d8b1217fc331851913e20be427a91f52d96590a115c1fb0ad212b4adc865306ea0fd48e081792e4a1b4c90d877d09fe079a0fac3d303e908562b4865310ba08541159346842b217410a91c50b86096c0334215818a21742b481fb095a194cbd790c10f56030c12d821502f107ee2b485fb239211640fd849d149a358a115c7ab04b63e5a10ac40d010105ce256865309a503ee0589498814f029c07d826a824709f404c95da81f7215c09480a707a616140748c5d02e60fd46149399139e23044e6893d13921c1c41b83d307a2264475f822d045e182c0d485af01f628d46358c8b18fe38ac179830b06de32f207dc22d0c2e0dd428697910ed239cc62840a790ba215c6f7812910ba1f140b9812319e2313c42e8df10c9e17fc09488570ad2198c4c88803266e2a346df8dd101f637a43ef83d51606029c71583f51cda09e44be809b084a127437d94a6824721746f1885d02521f146278de70c9e05cc2ff81230ca615a42998f35079a0f541ba908d108e2114848822b1a762bc47468e4d0402184c71593851ce2128410a422b90ba04a43e28c4f1bce14cc2b4812306ea42344239091108a0f541e68f350c9e05cc2ff865319e2080499b9385151a2c0c6df8dd1094238ac10ac3e709de29e418e41738252217442b856904b6103499c812904b6048c096811d01e602ccac4806f02e609f41e282a882e7096c3fd975b1605052e4ed8edd0ff504be78e84f481f30ed484d40d790ae00bc3fd80c300b2157442e876701ae170c2e385ff0cf64f9ca5882c723e604ba06bc05910ba05cc01787670ff6030c2ae82150496173c0d18e4101ae052c07c8adb218a411409d90b281f3392c40180f8829721743fd8e410b9e1d9c2ae82db0e8a0dd41b887b5167a111c0a58c651c96507c41b8f2c8297068c56d814b218a431c23890be81af00bc3fd805910ba1d9c10a80c30496))))) (q (q (q (ReplayFast.packedGroup 6 0xe345c24215803e2c920fdc5512be9034e069920283c31f5c1ee41df81be19344d48d93084e24ca0eec2d1276a0b6a0ecc26d04e205e20ebc40f1fa106de0db833b08d503f6ac680fd08d507560ea8f49065a3dba0eac31b06323d020e6c3c103831cf43988178836b0f2c1ea8c888367070ca2c82f326460a7c5f441a9813239b20d2c173066a05d44f1846a8347066ca214173868605ca0c5c3ad075613720c3cf6908d505ce4ed846a82d3544418b8218829759b463241438402050ca7141358fae3c12099d2e512ee47ca097c1a104ad03fe35481cc804b06841994017804a005a07ec30f15f103a609480e881f7161462740f98e1e36ca071c7990369037629389e481970014a1f40bb8fa603e205bc1492825026e022827a811709bc27a408184e20692033c2730f9a079a01ac6511a6500b62e48d608053221419f401f8012007c0148035263601c40cd840d224600b4a4d819b09fe19442ff8339194257ac19d9331061900b6033864b106e007c014803500e21034125931b0fae19442c485ff10ae0024331802d1caa0204aac952d011627244de88490e8a03d41f8805909724f72045c3d327323e046424081803e00a401a86630012215c2ff865109fe01c4715808103362bfc2c48e43044a39b4045845b01f5022e10684b703cd00b6328931b0012070ca4d802c8103066c009801d1c8625f404d9517266254ba02ac62321b100d6a848067003e00a401a808107a61e3442b805518ad02061ec8187051500d62c28029003e019c42b840700121e3402a8d33287e00d413e96d908221ed4962947080ab20dc9cc89c9139a225c4e5870710060c3c2ff81d10cbe0f4c20385830bc601543ef93ef03a6274c8f883db2bc205f4207874f02d210c426084c7031622944ae87030db616f40d4977d03f2095403f8145075e2c7a014c01f0bfe019c42b83d32a120f1c040966b005201541e8817d18c6021461583e52c9e085c4e492270e0e4cc40588a1f2bc102162ff824b037e1b941ec8546810354240408129003e17fc42b80090cc61624328808b006a19fc2ae87b90ade029c0cc808524d63cfc57391f5293a1f2c79380cb037e176c237846300ee1f02053c651030257aa045c6512a12019c325801f0bfe092c04596431dba1f5c79383e507a24ef43a28181014d022e00f824b0b0a198c42b801f0bfe019c32595090b12092c0f2808b016e0664328808102520f4c004939907a22734615893d293610446338ae729521f2c63580cb00b2041205bc7d70e8a552c16c93bd0bb60f649718e548117007c0c98fed0332092c33e9509010217fc03383d300123cfc1e88c2b014e593c3da94b3139a404424e893d0115029e00f824b2a120204094806707a60024615964f139a24f4208921d175e03ec045cc6b08a2591a042c0090ade48742084081803e215c1e9808107a231ca040c5ff03a20f4c1e88579163200d42ba91dd185619fc63681bf0c4a151c1ec9356803f59bc00f969080e317cc32880090aea1ee42b79272803f3eb400f808501020fec038408590ae02ea040c01f0be6194442b83d3016e3172038c1fd25ca49e434887f5019e10b200fc85700e202044ef94f3080e01540be801b003d0206038885707a602046648b8d1902200c5d89399106e17c40d881d7139618441468957250e23cc37d972706ba1f5c173834102fa077c03f83f28103215c038808107a632145c9880b070606c4a2f89d111ea0d7417389cb250e272438385e50b06417c228806703ba07840be807f06821f5ca4c864503a902065d893ee80e30f4c1f18c4b07a6315c42b83d318ba4f34284805480cf0f4c0048c5280ab5a9c2048d948013002402a806710ba2d1202ac85d00ce313c42e806707aa36ac1ba805480cf0024a3c885701fa093c00484bb099500be73681c10615002642b80a710ba4a940178bc1005e002403385c30b7e4ce42b4840d014e2174329866306ea01c425691c51ac64f9c8e08ac90236486c34b831d01160f042da951080e321740178c4f0ad200242068857014e2174952802f00ce171c2e7933900e2021c1e6808129a2021473891f31d19020699c81290ee23ad47af853301023ffa042c5cf03065a9c1ec91ad2d6901c62068ea71d523a8c64b8183091e525cb53402f90ae029c42e92a5001215a420680670b8e01c4017408182e65c42038c3d3235a0fec62e8bb10a6900be017800900ce171c99c8569081a029c42e865314524a641ba8071047e544431a9453063a13bc079806b00ea5d641f94071801215a42068857014e217495283d9003f0f1c00f402f8012019c2e393390ad2103442b80a710ba4a9432992a91ebe08f431a929906ea0f9c07984ef2d620204a3b8342803f0f4c0d98c95010a2e0c1c793ee801304bc01780a710ae217495281290ca615a40fd837507ea1054142800900e2037410993d70762038c00f89172389038e09582da803f00242b48857014e2174952802f025e0dd41fa80710cf60374094841503f60a14164801f1842579c155401f85924f5c15d92e504264a94329866301c618b426d8da5003e03fc4fd945481ff068c0a5401fa84a3cfc0f387c90fda47dc00f846281c713bc2da85892eb103763c494e511d2313c1e38c5d18aa31346288c5f16fa4b94229880306f6312a038c12910ae029c42e92a500fe) (q (ReplayFast.packedGroup 6 0x3cca1d1c005074510be0028a98885b0014434441f800a4e5220ac0050ecd102e00292f2880f00145614403800a3bba03ec00500f91006002865884c3001413043ff800a2a3a1fec0051515097e002825e84b7001412d43f7800a28121fac0051ce10fce0028ac087df001475643ed800a3aaa1f5c0051cd50f9e0028eae87c7001475b43e1800a300a1edc0051d610eee0028eba874b00146024381800a30021b4c00518190d860028c9886bf00146524339800a2182184c00510c90c06002840085d300146d5426b800a379212cc0051bd509460028bc0848700146184229800a34da0dac00519e105c60028402819700146f84067802e01542ae87bd0efa04ac136828104fe019c28e824304a1019e00281b50256005c02a855d0f7a1dfc136816b0b1a0a04106827f04fa1df442b80090cc618d425a8513019601641d280670ff61d9c4d884030776031c18187d10452176c33d911302e20852114c06d00f20ab2033c00504da33848fa806723ee08a453541b5800a005c80880af1f32471c12d412b800a09f40da40178aba002400b80a7096a096410a82a506be04aa12cc005002e029c25986350c660024363855d04da186457682a502be3df40f3827d019606d2053c55d0f5e147a00bc0a7002e093613e80d6818342a418440a7814e015408240a7802e0024047c0512ab9005e00287210df6157442b80090c32005c0a4840d075a023c0dc8d3b2a0230c41e78d33114219345ff4017800a01542ae81150c3209b442b872105420024363810500b20fe415281650cf60954385824d2ab233840538151292a47d4a32806708ae005c060972e849b0eb423585cf1f7e0f8202ac7b500a906de15281730e3e0a9490081b683bf14fc0ef40cb800a0efc1de83010805015600280090aba032c80882590f56215c1d680550c6618d413582cb05d21a6c22f852104fa13f423581b515ce0efc1de919f080618646d1823b17c60932174c26b0aba032c12c86cd0596015425a8635030a1eac15f82ad04fa00140da8207060609fc73680751ed901560028259030a1eac2ae95b90a3e0dc402a820d036a09f420940558aba56e412c81850f56147c15f851b08c217542e1885704d60b2c002827d04fe06d402a822506020c0c1de8317080501563ea84e100aa55643fd426b81960aba12cc0cb059e0aba065c55d0012032c02387ab01aa3b1c7ce84151ed903560a3815329cd032e06a82cb00961eac1b880cb0aba002412c826b167a02cca0584610a4109ae00486510be609ac19c8a5c84d700142ae840d04b64bbcbd98a9f046a18cc13e83bd0369096606a804b030a1eac42b855d00120964206865103d207ac65096431e765ecc9478635096a11ea12cc0d510ae0dc4065874504fa11ac1e8855d030a09f41d6821504d6092c002855d08d60a7c1ea842f04b20f64174961084d7001413e8e470ff605c206ac1850f56215c1b880cb0aba002416880d5081a539c59e806b23fe284c06b826b1c56029418b426ba7aa51c206ac2d1030a1eac42b83710702032c33d867701aa01248f2947101ad03562ae80d500d60d84ac291ff02a2094431990a901ad03562ae92ef0a42147c230886f01665ddc06140cb81aa1b340c287ab0702032c0fac01f04d5032e0028857075a012c30c855d03ea032c047814d15da147c0f384b507b60af413e83e283eb001430c8c3104fa07d206ac0050f56215c30c82d100b21cdc1b883ad01aa0534a7040d590ae0b4402c81850c3215741b48aed0a3e09540f380d510de02841edc005075a157428f86350c66148423085d50bae01fc7b680c706060f640bd817d07b60f8e2358e4102ef00141ea817717090f6e1d68b210b9e5a9c00283db1a750f8600283d517090f6e0028ca5181a06b49b643c983b213ac0c243b7800a218a1dac0051bcd0cc61da90cf066242521dac32f065a427a056c0ad063d037606e94bf0f1e267a1d9c499063d0ebe00284cc845308a420140b181620c7a1d6d4f306b90eae99c831e874f084c1fd927686170014185439b895a0e36a46831e8713001400486531e650dee06f9293084e24b4b294379800a023a1b7d02d0736407a1b6cfe320ee11d483d4369a6fe0b6a0bfc17f08250d961cc8fad04590d760028dee86af0014ab58dd086ab041416886cd0ec10b56002948085370d0417983b10fd60b5414d4341883e4962199c5e50c8e0fba13cc27903cd0c7ea6c831e824b50ac1f5812486531984a7181431176210c798431f800a378a18ac71f061f09f4157430d8bd2190420488ac8617007c4304263800a098a182c64f125a250c1b241df8306077a17dc65100e259fa116c00504590be6023804b05b500ee002803a80071ad492a897912f6485c46386ad00060c1217bc0051b7d0bb616692412d7d0b6600294468473001443341ed800a313a020c041047107960f696cb03ca0daa166c4ad2dd90b0e16884e502f10af69e68354851b0cb41919126851723441eb4215800a2d141e98214835338ac0d441b59c6e4a640da427ba8a2445213cc21105ee0cf2139c6970d4a1d840ec40bf932a26ec05f425d9e72079a12ccca518f20fb46184257833217e4118424d9cf61fec58887a91e222d22121c461044908e63de833e845f2e140158c06845b37ac0158c4e8333066423f422b8156540a10bc3891946) (ReplayFast.packedGroup 6 0x25e04b831e88bb117418f445b88b60c7a22cc601063d115e0d081e687d70fac1e98c7c87c30f841e98b8a87df0fbc1e98cba87eb120c1fa43f387e60f4c511442187fa0f4c50c43f787ee0f4c4f543ff87fe0f4c50e43cf811a4dda0b5c26d02d50ba6b4385eb03620e0c92640d78036035c1f441af84ae5c6a0cfc3d3075e19a40cf8239033e0eb4b478963250e11cc33483d307aa0ba417983cf04a206bc98094c1035a0b541ec810108ae29aca0e831f1aea006a1e7c669079d067e23983d3033e08043218475019614041ec80c30bee2044179834108b21fcc21092cf0eb24cf223ac6690611071e0e3930a88e70f4c0da4297844a0a5c10344718e460c7a22cc71d1d99115618f857105a908763a6852b0946193441b93ab206608749f144418ade0c7a055c0ab05a910ce2b1831e866f0cdc87444238f3e1e448a8415f82be0b52014c029067d0cde802813720ad0a3614683370642429219bc28d217508de198846a82733fdc5dc8139209508ce24c831f046608dc19b9018846f11c423b90168467126411b831e841708cc1054237a2be406c239915c841708d411b820a882314c415e412b893204aa201c45505a90d660c1864929c6003445d80d906b10f8e03f815a87b74d5408243cf833610ca1e0c557063d095612a82d4876b401c9f290ea86d309f41e0425d8c060c7a108c211058a097213cc3d308f60da4be183ee8007438c887910b21ae000c866426f8dda09bc16882db0e6e1b0413c4381905e0cd21bcd10d221e1e4c8714361881e43d20d4c20d0805029605281a886bf1e4c46b4337a2b611d48af42bd98aa0f4c1da402980520f4c23142bb89360c7a126c3db07a632fa124d23d024d090e2b2831e847f1abc0308b69042b20641db41b985b61b2407b412d82c204b416a415b82b61f0416a41a5881e43e20bbc573063d053e0c18422826b4aa419b412b88ea0c7a07bc2db2a4e0b4204ec09d063d035e0be813481ab116418f40d18df61bfc7c9831e81870f5423540b78bf60c7a059c5250a7a0e32054c2bb05720922053c3750671023e1e5846a8113066c99840598cd24cc40be819b263a022202acb8907a60e02028ccc307a60f8a01ad69904d5005e004855d00aa005c01a8051042a05e402c82db028e03540a9876910ae0eb4047851d0c420af2047c3ad081a186422c831f06f206e423d8d33079e04ac322405180a20c7c0948035002e015400480a90821019e42b83ac80a304a401a801700aa002402880a50821014623281292f320b6a01ac017006a1ebc157403580ce014400b855d001200d406b8857011e0c7c2fd9641206e1c4c92f8f64811f014405b80670aba215c02c80350186046c2e783ad042a015400480a7100653ec3ef80b3011d02de02880350186035c10a806700b209c402a855d00121884312851b0a3e5ecc2e185d708c2033c18f867710ae0d7411f83d9016e031e569902f032e39b205bc5ed0b9e029c4e980b38df61ef2053c35f06d2077c704408fa94e27fc213838103060d8201ac08f0cee023c31097b30c761864033805100b201540048857075a0de423d803508820f3c40194a70df656b2047c01700aa1574047863300aa0144ad686fb10ae0eb430c806700b200240538f9906f2173c23d8441079e53ec5ff40a780aa15740288017011e0b6c07795ad10de18d442b861900ce0164138800904aa05242e785211eda175c0d287fb240242a40bd83d902fa0eb4b53835f06d23824194847a811f146c28f85c30cfe052416d4067802e01542ae8009081a17cc0339641206e1ebc97782db0292557a033c01700aa0b6c2ae865110ae17cc206805100b209c400480c92a5a277405b919b075a2bb443a80670f5e2b6405385211eda21bc2308195018e11ac23f83d902ed019e00b82ae80a3005c02a8178802f019c02880170aba19dc0b2805100aa0934082406780a2005c312862100aa1574033851d0bae19dc11e810502c2030a033c04b00a2157400b86212b721944136805500d6215c15287bd020a1df4140827d019e57cc0f380d70ff6031c30c89b102e1014600480170ca2515c3108051283a3b1cb2040518012157400b8621063e019c763851f0ed2014430c815310ae0eb41bc81b908f6053c01a40518aba005c310800900a2019c763851d08c2175c2e1865101ee02cc13e8fef0cee07da033c0670c32023c0a48857075a0de423d801f048609f47e0408f80ce157400b867702c5019e004805101ee03142ae8017042a19dc08e40178012019c242808f002e01542ae80d10f79046e125967e81a3121403380550942046c082800900ce03443bf877d090a198caf9848f01ad128602a80c30209121603380170aba215c13680550012198c08a95ad0ed21df43bf80d1075a0af40a481052be60a0413f8484891f09b41448287090b089412942bd8c3210347cc8379063e06e423d814f1a6504ae7f493e080cf04ac03382130c32005c02a855d0f7a1dfc3be826d0012198c140827d04fe094c06b84b501ee0412002c0050579017e002805e842f001410b422f800a08ba099c0050265052e002814a88ff001472041b9800a06e2222c00508890df6002837c81f7001407d447b800a34ea234c005193506be00281ae88c700147eb4457800a1f12220c00511410f3e00283ce886700147614431800a))) (q (ReplayFast.packedGroup 6 0x196001813b027204f40b2404f866205d46b94047815e0592009c54905b1000e871800300260e241844037879a07b2009c361017a00dc8668065220a004c13288c5242e435c023910f0656234c43e834b0d06434c83c90ff21de0e641b1817e808f00dc00982d1219a0a3c001817900ca070405a8685008e5c5402740b5806e004c16890cd21ae007405a80c50dc641e41ce839f089e43fc55290d2817b00dc8668065220a40341324003806e433403291050d7e004c86b878d21c605e413288c512b602f488587ab221e000c39786d9233a20641858774817b00dc00981ce80cb00dc0098065015305e427582d080cb00dc009817900ca1b1401b801301520b44029844b091102a60328013006e0b440298493281a103411c4065802600dc866910b21c605e416886cb09d6014c22580651e32443c3d595ba80cb00dc866832f065a44441609098809f442c7ff812b220900de01b8559059e44347ff827f04fa004c86b90f5009e0a84869806108d60c9419183112222426487792212a160e641a28826809f43d42ac811d055a022c235832306224e3484c403784fe09f4136801321ae0a7c15290d3221643d436e846b064a0c8c1889111213243bc0ba92212a160e641a282b3016a02f4736806b20f1004e0098037009e0194871878d219a1cdc0968559019e414405488c711c604348858797221e5b9c154410d80d61b0487a840f0ec20b7c9d28389045902a601e828f06a5019601b804f00260b6a027c0130596438c2ac910d054a155201bc013025a438c067833f0026156403580372be6013c090877f0f560b6c17c827d02d604c487a846b06060c44877404f80261564050804f04fa0a0487a846b064a0c44191911121de4264054950a809f043419f403780261564067833f04e2443c03290cd05b606bc8828265118e238c17180130ab201940678037221e01ac027406585960a94020404f8026156413882db08ee06bc29a40378ab241440249099043e0d840f640138192019487182c903c643348868037002600c4077818d009e011c02991a1051e42647ff91051196233c451887b02424e9413b833f08d6005cb1982a3221e153ca008087084e08bc1e9818e854757cc3bf87af23e6548a13bc2dd054500de177827721c6078c88682c9219a1ae403280c91d8e1a147ff803706c20b92177d0e303c644343c68379284e1552151c74d04d509de87181e3221a0b2486684bb051e09dc467887b2802443c0e082a324ce1552151d0e3219a12ec1478277119e21eca00910f12ba1ae419f868100121ebc88582150e01019603282c9219a0a3e19090f480cb032483c90e3023a0b240f190cd221a09dc46288c72466238c15190d300ca3bac147910f21ea0d241a690ef269243fa151c2a321ea15541774477825211dc067812c88ef0744866905104e239b40b38477213205d40c88f6108d511de01e832d043e3b420d7c12d0ab201ac86690510d9601342ab81af067e0dd4acd844b2b9a442a0d7c04d1cda1e343cb910b2b6a11dc2068129035e08e22abc559009a1b2c2ab80af06ea113420683088ab32ee40b2455782ca02bc050844a8aab1e7c5ec454f86f201042a3c489067d14d686691050f6a1eac13286bf22163c4c887439fa1ae0e7c877437986f23604874879f223104ee7ed8ff702ca04ec7ff452f8f760cfa09cc13902c9148e064868483ef06440de81f6823b04740b144b7896e0cfa290c7b9067d147e06a848f092d146e242833e88ff11fc269449d81b2127227ec0b7086619fa265c4ad098111260268448887f02dc265419d897213f202dd52d033a4794aac843f00b5145e004833e8a070354247852088f3114418f42f588f21bec187426f84fa0e4c14a830f1c0a09bc17a8502862b0c5419f451582ee0eca289d11f0a1b0c848a5450982ee0cfa044c5f90111140e07780eb1cd91406403810889fb03c40b244f984aa12e47d744f786ea0cfa27ac10f0269137642b833e85130a2421d86d489ab02b40b144d388b61252266c0d50a41132e22a867e898b116406a831e89870c7c51b84968983035428e412982525eaa25fc1290af51196094858085ab04a4232411f8252047a090c12902410986094826084c704a4131425b8252096a0b2c16505a905760ae82d482c3058416a416382c60b52247c48f05a9028e05182d482ef05dc16a40af815e0b5204bc09705a902b605682d481e303c416a44bd8ada0b5225cc56b05a912de2b082d48953157c16a415782ae0b520a4c14905a912862ba82d482ab055416a40a181420b52127c24f05a9025604a82d4828f051c16a411382260b5208ac11505a9045e08b82d4821f043c16a40eb81d60b52077c0ef05a9054e0a982d4848f091c16a409f813e0b52088c11105a905360a682d4893b192ca0b40a9875202a21bdc64d06f50d0644f8340828719840a1449b907e1312185c30b076d03fe40680fe833f00ac0cf446588ca15fa223c465088d1136232844c88931194224431f893a0c7a24ac495063d125e24b831e887f10fc18f44998a9e0c7a248c559063d122e245831e891b123418f443988720c7a21ec43d063d123e2ad831e8147028c18f448189020c7a244c721063d121638e831e815f02bc18f443b88760c7a241c71b063d11fe386831e88f71c5c18f447789220c7a23ac489063d) (q (ReplayFast.packedGroup 6 0x220417b80cb0362202c32f81db129e01fc23c411d80ce04361e98250813f019c1e9825100760f4c04f410b875a0164033803b01cf0f4c128832705ed02d61e9825105ee0af41e9860f0195019e02c878d007600041e985ff04960bdc0338faf08665a0c15e80cb081600a440588370202142a033c3d304d6037c02c85450c9a06fc000824b00ce0af4251889b125a51040654067834206fc000824b0bfe52c4b19823103ee39b202cc33f0002016412582fb07a6173c033808580020f4c1e680cb010a0d5a02cc001067e002400b803b07a601641d680b501ce590c79f817d084a094413582f7057a14b425340e78c9e00ec3eb80010ca217cc004801707a6094413582f7057a06c429680df09460e1c40288bf23a624c490f40b5875a00ec1e98c1104a2027e48c82f68033009c00c86850309016626e8000807700ec3b280bc8077193c1d6803b07a609442f8800100b2173c0c183cd25961f7c1ab89430e0e251c8f983a724c626bc4e080cb106a4f84a61884910061da419f874513fe1bec61040598002027c3fa8058813f0f34044c3e906ad01660fe80bc808719fc001854b016d00ee0009325017900ae92e8e6d032e027c0f9400187a60964073805907a608b41d783d304b208b40da804317d62584459802b04a2000406c803b1a8657c2000c3d304b208b4000826b00862fac4b087070bbe190c01582510156098446c817d1346165cb4687d7084a0eb473a83088087010c02cc3d300560944302821506b9010e1e98259045a06d401582510002190c1ea846b01960ebca658837037601641ab83d92b520eb2000c02b07a6094411681b504b2000429285430a8214ec29480ad067e097415e80d5092e0c7c212848506ba26040448f850b9d00061e9825901ce0f4c11681b504020964321867112c222cc38384bb005609442ef8001008611ac13e8e0501b60b9c12e80b1203e02d40be822325c203641878177090603da021c18925ea14dc97083ad015a042a000c3d304b2190c33889610e0e00ac128807f0002010c235810b8c0a177c32181890a6e268c2cb84710fae10940d585d50575010e1e9800100fe0964321867112c21c1c13e80db08e20c3a000c07f07a609642ef8643045a19c44b08707116606d4100802b04a20d740d3846b04fa036c12e80b502fa088c9708597061e000426386fb0912221c19f88e705be010a05ac27d266259540fc408992be2dbc1e9819f06ae512c17b8089011d00ae16c81d10056097c1e981b5016a039e2e7819f017b0f341ab40b58402469c4b088b303065e4c06c864329820d4408083e280d306cc1ab4065871e0eb2030c5250a96133429c82bc806f0f1c01b405f8a920932019c45b063d007e004833880170194005806900be02d419b8033017a0a0413f801f00c21104004844b0f76500a030c0bd00ca002c02f80b5066e00cc00f90e721a21e343dd823f21c9007e3c6813720aa411c030946906be007c3dd812a817b00cc3dc8064806701a419f803301ce295405e823881cf00cc11c800b016a0cdc19f811d21ce230c417884721d500ce19f80b5066e01a400580650a4a00cc05e82cb118604744178fd1108e3f4a05ec819016a0cdc02f800b01ce04dc16e80bd2092411c238882f065639ec043905911ee0c941cb40338016019433a833f021602d419b805f00d214940ad8185021a041446180cf04fa0a0413f811d1ea643448258fd104ce1b840198729023e4dbc87084c70d6e04b4a6288470f7e481c875412d9ea6149425f95930d3252742878fd324fa3d6c20a411f8cc63e5c21995930dd61ba4178923d023d047609b879320a9043619f86cd14aa09f413f80e7026e0b7405e811d021a50f4a4e95930865043682c8f3f0829042e0328679016a042c086833f118620c411c412b847e414a086c06500be1eec156410b80ca1ee4032867900be08e441882ac81cf435486882b7209502d60328aa302b5017e032815b00be14443d9928307b5017e0ad80690542002c0328337016a478436687b9067e09f413f80bd1eaa3d4c87290d5209602e4086810b21c21acc09584bb093210cc073805d07aa017a095c0690542002c19b8065016a1ee419f80bd02b609f48258e7b025a04ac86d831108d504b67ad826b01be07b2095c07506c6546414e410ba3c201d40c284df08ea12041aa93b102161ccc2708225077a56f49df8ad0821b500c062c4df089502f609b879720a502d60ad807500d20a840058065030a041446180cf050209fc19f8e6d02424e942a984912a220714107844b2806183405a817a80d3056c16880cf054e01d420993a523e60d3a005c00b054e056c00582d1019e0b6c7fb8065250601d419b8413274a47cc03490010f2e1482005c0bd018a3f6c7fb80bd05963fd405c826904fe09f403282a11cf63fcc207810d066e1b8439786ad11ba2354149829100160d148df811d1ffa04ac3df87cd12e21aec803412b860e467c1cc8feb064623fa08ec4df26dd04363db922302b502f680181051fee01940ad80bd0f621eec19b8793067d02f6082827f04fa11ac05e82ac818b40047fb806502b61ee419f879715460cda05ec15b019e061403a8e7b02424e9418881690c1a3fe205ace7b00ca056c16d827d026e415420780b5055a01d40a8846b02ea0c4482640b585421ec4823946920ad) (ReplayFast.packedGroup 6 0xa9c18786ed057e564a03bc6510be617bc03f8153014211f416d89272d722204225963680cf00041e980630b9e19442f9805b04d619340d0827d0022003c9b28153012a028416d82d10e8a5ae439b844b15d63b7479f88570dae1f5c06583ad057200149de4063803a0f4c02d826b0a4e0004008825504a2003c2298183084e267c03b86fb00fe0c3a02dc0010022095400e800900b6018c1ab833f0a6203c425c84fb001e0f4c0da82510f0e00a406581ad20d6388c110821f05ee430c03385cf2b165624093815f00fe035a033c00100120ce4000940902fa0244212801d00b6114c004833f0a62004412a800f00ce01fc03bc3d3036a09440d685ef115e076a033c091084a000400e805b08a6002419f853101e212e40088255001e0f4c0af8101036a09440d693cb0bde248c17a40638002002419f801d00220954007806280b70004004833f003a004412a800f00b60d5c031c3d3036a09441dc80ca80b702bc0008653016e03c400484b9003a13ec0088255001e0f4c02d8425087a10e40da82510052032c2e78e2314ce0bdc4a1885307b20d0419c405b892e3d3427883b308b60ce431a84af08f601263bc8210807712b49a3837309e20134226401d8002004412a83d304a2003c1e9801d057a06d401d83cd06ae1fcc1e980cb266e0fa417b403b8002005c19c402b80120fb2011c0b701aa130a00ec011001e00041e981a1036a0af42e784a90c92060c2f2801d020205240a68115275a22ec3838a67084a008c6c9826b04fa0d3c1378653014e4d1a011c0b70a3d0076000801707a6003c0da820101960f3441b927106ae0bdc00e83d9028609ac32984ad06b10076179927914d6212a00ac00f08e50046000801109720f4c13580010022128422a84a900b50046007800107a6103400892b5036a09ac2e7801500460cfc00e843f014602b404b862304a20ca41e683d901820d5a011c07f00020f4c42b83ad0fbe053c0558250802b0f4c007801104d6000420685cf002a0eb40b280d901d603bc011833f002e0af40b18d7b024e02dc03b84c280470f4c000840d0b9e09acb4e80b70986035415e852b0005007629e8002802b0f4c000840d0b9e160c00781b504021984008826b03424ad442b80cb067e20dc9d582bd002a05740808111022a00ac128802311764eb200ac1630022000442b80ef01d60f4c00781b5040210342e78583256a0cfc065826b106e4eac15e81150002215c1398e6d04fa0e041574011801e000420680090ca619fc2fe8c11075a170c19f84fd09f20f4c0da8251000614c415e91c502024eb45b892ca801f0004007824f00c60e240078063002a0124000824f00760f4c00880ef003a0cfc0d0828500ce09440c180851ebe02f2042c3d304d603bc06c80490c920004127840d0202045c0a382bd0a56128c06e80b7098611444dc4067849e17fc6a58113028e031a00ec0490002215c1d683d305ee021448c8250802300441fc40158002093c00e8015004e043c07584f50b8e19fc85682b90179018e00780010972128422a84a907a6018a02dc2bd067e0f4c02d40118002003c1e980110972128422a84a900c70cfc15e826b00b716cc0654011801e0044024c001049e10346084011801e0044000858300920eb42fe885700b20af419f83d304d608740654059849e19fc31081170a3a175c6a54049801e0044000824f07a60124a8882410202045c089810f034209ac15e8e6d01de059403f8507014501263a283d307b2074c06540118002093c25c8388801f003c1e9826b00b200440008049016e003c3c68663079a0d5c1098c110ca2016c7718067032a018c319800107a6068406584c9057a0f0406a83170a39018e00086510b12084c3a680df0a8a198c1e986390196132415e83c1096a018a033c00128120ce2031c68520d1004600780350092016401d83d3023a0ffc1fe82f70362032c405865f0bca060c06f85450c92160c3a688371de21f6c3f280630c2e080c10283051136498c4a7893127fe1b7c943876b002255d2031c8370cbe179432485832f26008c45888a91392246c486957500c64ffa024c00f00ce012404fc3d304a2173c0ef826a809301243eb80590a96003c033803b000217cc328927f1e7e05f421283d304a20bdc13581b127e64cea024c0bd001e019c02c803b042601241e9826b000219442f9854b0f1a198c771874d01ce00043f991970cfa446a024c00f00ce00ec95a8048801f027c00080ff001e193c033803b016a5024024c3d304a2173c0c18048816b00ec033864f013e003c0be83cd06ae041c024c3d304a20bdc2e780870281003e05e805900ce027c0f087d70076041c2a5800107a609f46ec804904a202d40438551001d041e02c800101fe17f404f8067007616243ac9213042600042fe8653034202d42a884ad0436041a07fc10b013d039e07383ac813f000408f812b01fe0eb404f8c1081ff000408f812b086602dc02c803b07a6304407f8425087a10ec05e811d14ce250c93181a105ee032c405945f27fe0f6409790a908c60c5c26540ff823e02f41098001086602dc23f8653025a0e441b980ff08ad04b60ac84ef0ef212bc108847b051104ae21c8f3e823f047c02c878d07a6173c3f98338823f1f5c0008433016e00ec1e98583013e0eb4417811d030628e42f28943129a)))) (q (q (ReplayFast.packedGroup 6 0xdcc1c881850cc6194c1d580b709e2093c05a84b1025a049c085408d815e0eca023c0f1021e0dd40238653016e023409b84f10c6a12b41e7813b09a5023602380b701e2043c1ba808d152204ec0578032811b03c408784d9087a018c02380b70756194c1ba808d06e60e440c284cb01aa04540a68413063e08943738252808f03c40878375027a132c06a8117008e0974056898f063d011e12f8046827b03c409d80af0766018c69080a8827705b469e86e701022a44082413984ba02b424b41378c3e18b427841319aee05ca096d1d9247a057a095cfa11f4a1e547d5411380420134089844c824b4764094411f84a60c0208ec2610005044e05a9596821702bc0af40ff813e0e0c05340c9a3e60d5a033c28500cd014e029848b091a015e03182ae80a7018c02b8053080a03fc031805700a6055c08e405380c6101402980c908ca111c1b8810a80a70324031811300a6110c08e8464818b199c2da93d680af018c20280c500c6015c029811d8f720b6a02bc05700c6112c3678172818b03140648238818b015c031811d018a1b3c22387f3030d031602b806307ba08da02bc057018a042c02b811d26de031403182db02aa0aba08ec0630809044e062810b80c61014085410f80c60b6a062c6cb018904361d883008193032419f84a10012018c3dc810b85b605e40298522820f033c035c06b024103263c68063080a041c36586c505b605e402980c90d0a12a407f815505564d5446141078896014c07b40ff82ae0b6c36580f681cf021c04f40e380d604a2065c225040d031e1308667041618e205ec3d10459018e13e806281730f1c12881b5018e049406540b5858a0ce2038c54d0a720932018c031204e40ac809807101c63f7a038d013056201c407381491ff501c68158031204e1e645804031a05603fc80982b11fbe0b4408280b90d9a1ab446f888f017a02d4018803f097640949fe844b205205dc03840ff82ae3fea07dc98f04ea0412074c7af067d039e7f3900f11a640aa072c02702410006000828a81c3000447640df80020df206ec00101d1035e00080fa818f000423440c380022622060c00107ad02f600080e0816b000407240a78002312a051c0011901027e0008b7c812f000466540918002317a042c00118ad01de0008c2880e7121424884c480e31e5c19f406780e64e92031c00102960f440f6405f8a66017a007c001001d016e8bd842322fa452a02ad08f21161e3c846402f8a9600ae1318002803b00040a5973503a9006601487871df90056000814b0252085c1318af30019004600081ec801f0b740f6400da1da0c6c84b40018186003400780110002005432984fd04b6005c00884710002007c00ac01500220074244801781620c3a00ac33f003a003400c8001002202dc058827d07260abc3768483002e00ac0f384ff005e008c00a402f85061f341f8402b803a000400880b70382005406a96bc802f004400e80b1067e000405b83c1002b003400783d3036a09ac15e8b511cde2502008c01500220f4c00b801d002a0004a0483ad00560cfcb2187d71dba1094006854b2b4e27041e68357126250542f9827d07a638ac0d0826b0eb202a415c802e8057005400096430fda3b742f9865115fe09f40068009089600640c091e5057e1c2c15740178336094200ac00f07a606d400a8011001a00041e9802b002e002402a805b02fa018c7008b5107cd018e0008009001a08041e989a904d501560008009002e0f4c1d2805506f60f8202dc27d078a51c415782db02f20324115402b802a0ce200ec0110219005600a8011003a00042fe83d304a20bdc0e188111b2e4a741e683571c560bcc14d8be9229a0a5a00ec3d3080e0fda00ac3d3266e032a008c00d03a2004425d8015013e0f4c00781b5002a003400880df0c9a000410081ad003a50240be88ab252d0076006800f03a2096c00086510be6004400a81df0a7e000c043801d00560cfc25d83ad141e22d413e92e102fa2bfc76e835b00a6112a015c00107a6005c03883e6803b12ec006800f00020f4c27d8895097e01c41144015801a004406f864d0976003c0e8825b0002005415e852d0946000c220833f04f2226c41b90331259005600b83c1067e15140014011801a003c0e8825b00020f4c008801d075a003400083d3002a206c02d833f002e00aa02dc01d075a003400a881b001e074412d800107a6152c00182bd0aa209aa00ec00d001e074412d800107a617f400e803500125a0c19f82bd036a000400683d3040210d4303817d030650241dd401d801a003c0e8825b00020f4c008c3ab04d500361e9805b04d60034008833f00c6122418740118002004400e84c907a6032a008c001002209540338c1107a6094400781b50402016c13583ad256a00740658583259620dc764406780b64ad4000801d0cba004412a800f07a606d4128826b0b9e032c10084a30652160c2f288370802186c1ec800505e6251c1a082871c09018e057800d84fa0074229805b0002004412a800f07a606840da825104d606b42f7864d0946149c03185cf0be619440338077010a0b6c0bc818101b2055c075800d0fea2b6488b8847231d00361e9826b0c9a003c0da81a104fa00042258edd1e7e05f436b87ed054e003414a829901060e8a042c6510be609f43a296b91242109479f87ed0fe6) (q (ReplayFast.packedGroup 6 0x211c04d8045296e4594466882f0d862dcc0d584370b223f12000c01508d601f4003801909d2136c36280a9001e3e84000914a802b1bec0038019021e1d14360801508d601f404682d10072003c7d0906122961e9c01e89970e0e01348ad84e709b200060c58157228e0cf4ae89155068e20bc3fb84090f7e0002026c007229612ec35f809b296e232c466890316e6030421b84090c8e17848aa80e11c09005600a80630073001c00c800f223d00560038019001e1432006c0070976447c4c2915a801302dc24a40078012012c00384e501da006409381d900ea003400a803908d607cc12b8bf52ae206f48dc83ad0ff61f8409083b48073005401c82af022210ba01cc00705920a0407984e503b203b400c8261050a199c00a800d00ea11ac54a842f022251640f2803917ea4de40264039855a001c07984e503b203b414294590c0a014c79b8199105201ea00ac00d000e01d427281d909ae138c07980ed00a6006404c8e6d0b1e005413081eb03e2031ca21937b030602ec3e981792dee0a041db8177025d0056006800701da13940798075024e138c02981d9013239b4235801505020b2401c83ad0fc2013ca218f88809f095c0ba87fb020643c201cc1d91cda06f4235860524ea095c0ba8039009b0f2c06540158b1e013c7b4825703de05d43fd831310520132006c00700ea069c27180f300a6006403c812900de0294094806d15e601bc131846b05025d6c2439723001a0054406837701bd01e6003801904c601d423581a709ca12ec0d782c90a5e04541e8808f04a2021c7fa9001200a400c4ba8b750ef501d600384e503b2069c09380f301da014c00c827d0106031429780751cda048413192a901ba0db203ac2ab04c601d403c836d01ba0d9409d40c5800e006404180f304fa069c094806f014b14bc154408384fa0b0c03e800709ca076427180f301da006407882610106029404c8e6d0416163c09f4083800e03cc27281d901da00640788261050a138c02981a304fa0b0c26b82af07260c54072810528aa0644736808b024603f4041858d018903f613e818f0d42504407e40f184fa06bc00380ed01e613940ec827d0586138c02981a3014a0264736833524ba504407841af8a5e0aba024c78d0091042e085833e818b03141ab40cb81960d5a05ac78d016901ce039833e835306a41ab40298f1a00a20d5c78d2b25069e121833e833f145419f419da5fa0d5a0cac49b06ad064e3c681b8831f0e641b44005873200120c6c1f5067d03de3c680f683174f741ab40a5814a0d5a07ec39901f906263c68738830f0ccc1ab4183836e0cfa0c0c18b06ad04fe1cc813e82ff0e640e6413382660d5a00dc01b06ad05ee0e3835682ef0e6420e416d888a0cfa041c08306ad05ae20d833e82d326dc19f415f85c20d5a016c02d06ad05763c6843082b31e3453141578b6a0d5a0a8c78d0859053e3c6971482974f5c1ab4149a6c20d5a097c12f06ad050e3c6951882831e3439a413d844e0d5a09dcf5f06ad04de9728356825b08341ab41278aa60cfa08ac7b3067d044e3be833e82231c7c19f410d84260d5a082c70b067d03e63c6878481e30e6416340e58e2a0cfa070c3a906ad030e1798356817b0bfc1ab40b9a35a0d5a049c78d0671012e3c68308807f0e64180400b87f60d5a003c007048602e2003c0bd0096024c0048053003212ec02e80dd05aa41dc81c83750f661eec01f82db20fa002c837907f20f61d44061829f1306001c83692332bf1012e02580bd8aa602e6004830880970024184809300a60064121837525ba0b6c082800b020e012c538823d039204a2049c0090612002400c826106ea0b6c13e80bd08d5008601080e4809b06f4b8d81930bb600e42374049804202d48ec400980120cfc00c800f0cfa15440fd802921d1011e37e80e08033006425e84b90611007693c8356803303c4086813b0ca610c408780190f0e495c4c782ed00c605341554019803203c409d8653021e1364365810d0862198c0c28339003a5afc3ff8111029a172422f806305a2024c157873727ba0834417849e803b0064078813b021e1b2c0938663021a061400e804902be0e8422685890722018c05a82d1019e011a024c0f1021a04ec27c812701720d5c01483390032043c06b801d0d960134226858909b2194c33181850722018c08982d105724f742da82d322e644bc18c846a80330434184801901e2043419f801d0ca6049c27880d7095a1e1c014841122050066078813b024e05c408684f31e9a04b433181370ca6077416881150c6a12b41d4801901f20ce200cc37307220ce4024801908d504ee0868308825b043418480f1021a105c2798a551e9a049c1808171077e0d9c17f80f10ca613c4258810d082e3d3409b8a2d0862049c33181850cf6011c096804b1cd9049e1278388821b03c4085c375021d023613e846a808f03c40ce815f0cf6092200ec0f1030a043c1b98375008e0e6c0468063015210f427384d90216198c1d5824f021a00a419c80d7024e0c0408a81710752163c14d801c824f049c19f410d82160eac12780f1021e023403180a9008e0e6c1ba833f00520ce406b810d024f45648c487a108e2462a08ac5b52769042e078810f06ea08e403180af08e20aba046c0f1021e0dd4046810b08e208e2085c0f1026e011c1cd810f06ea) (ReplayFast.packedGroup 6 0x1c15e401580023b1c2a38056800f004400780070042040400c818502b6009404f80a1012a04d40e58014804b0084080800f00320584284815b00fe179c88a89631246302421584190a524c1c35984530946257c49b850524c62dbc00380270021006601080070a52128c31f8011001e036400c8509222a114c4af896116de24dc931892f0a0a473420c842908560094013c5850122027c03b84211c624a542804025894618fc29480d9001e0044003802102020064284911512c224bc267874503b2055404f802501920052012c00f00224aa407780eb04320a14736841f052a0e4c1e140218a52003c0108026800f14a431f800f004a04040108509015a059406c802b0cda16ac2f49383075a24e4003892f286100ae01085290c7e257c4b08937125e4e0c8e68451084a04e2012c529094618fc008800f005644544b0892f004a00bc8e684cf084e00b40aa8037006606fc1e3813a806f003c0158025002214a488a895f12c224bc31f802f239a128c016815508a624dc282842b0852106401085e70122498c1f292b927323c0c95383ad0412201c9a883f3021100ce3a281d9001e34cc7db85f901de03ac5f28e6c805f003c06c802d8156056a012c5e702c20364012402b801e142426a40278a12000a012d11512c6248c4b0892f12be24dc29d863f09460084a3a84cf02021da43a28163094a0102010c27b224100662948002801f0044006800f0cd20eda007c00f013e0004012800d048e035c0b8802700420fbc02884b7003214ec8aa840f22ed00861238077004a029c006864110d6179c01040278002190404880350a5219c403b94e9014d009601b800d001e007c04f80212cde01a4ace817d28e60212010c0ad0a36015a00fc001006900660568072801f000401a800d001e005401b800d0cd2074412f8137022e0af200ad6870027257c9318012801f0034334968712be498c49b803703a2097c0079121020204dc009c0a71f020242007c00d0cd25a1c4af8937006e074412f850908b2146c0078013063e00cc031845d2a45004e03f82e9014d003e334813702660404236831e801b0044005c18d05b1001e28d819e800b2ec4128838705ed0006000800b02150006000800f0096001c00987ff08be0e6cb5f84ad0cca002c3298d8302360dcc1c8804500c6009c06680cf02be047c002800c801f00040038019001e017402586530235003e02580070032004c030800f0ca6046c0274001802a004c0058001000e0064031802f0cc6194c1c4867b004a0e6c18f85c908ba007c07a924b01a6048403080550052533c81a401f802a004c0178039000e0e24012839b0042000433d831f0b9217542eb83b30066194c331800b0032136431c801f047600a403090412069008601b810c803f001c01c83890cf6000400c8637048a008416b87cb1066007a012c007002600bc01c8389001600642a580251b065afc3ff8373046a08ec2e4845f145a00ac073836e805705bc09640258032152c00980070052039c81a4015804a018c00c800f0026002c0008007021e061409582d106e60e4400a802f016a194c1c4867b23b200ac08380610052458a015c00b000e0064256839b007613c42218128804b018c00980b10096001c329811b004a3ebc0f581a103d2054400a80190a96003c000828d02e611ac19d87cd05ae04ac1b582a8804b004c0058d830099004e02595dd0016360c0318001072a0aa2006c00b0002001c00c84bb0a96461c8339143008e44b2005c00100ae002c28b8019001e194c006876901da03cc06c8001000e01fc009854b2bba051426888990252268408d87a5274a035c91582cd238a00f4021803f0059004e031800b016e145c00680ed01e6000400380190382004ca5a851900120f2421d80b500a5004e00681c10016145c000800709962aac07c400b876e002c00c801300be00ac076806b009613dc0ec8001103202c4131809d063a059c95480dd01ae41ec83a870502e200fc4bc8345017a23ac839907106220baa009c02b00160064012801301610096003804b09ee00341db81130cca00ac0ec80ed01e6006402480251052014c0b484cb0b920492029c66500ce162c4c540498032170c22c80e302d10096000928b02d60092015c00100ad002e0038001009613dc006802b00320474024800b00c61bca015c0070032047402584f7005603b407981d9050a00340008049029602e4086805305920aa415786f3011607ac0bd405380c605e2024c00d00c605fa006c053000e000402084eb09ee00640078233025600541c882cf06e603cc01783890cf60124094839b296a0184006402f800e0064017802b073601c2029c0070002010427b804b000e000402084eb09ee0064007823309da046c526973700c2013e06e9084809b0004003801900ba03740308054808b0064b9b8461274900e628b8653000e00e400c40438312145a01ec001000e0dfa01cc25b0085000601b8000802b198c02540018002005428b800709ee05b200ac0e900030064000854b08e2024a000c00700320004031800f0a250006235827d002a1bec00c8001007205e4007874508d601f400384bb1f42447c8a5915b0f4e1afc04d8045296e265c46588cd0e0e240c5b980c1086e102432385e122aa06047024039800e006425d81e32262003c88f916122b6))) (q (q (ReplayFast.packedGroup 5 0x12a42fe80030085009e00880210e6e1a9401c800107a20f1c0d4846a800700441e8846b078e1c9c0078663004e103c0018fbb227e09f433b82b5224e01140ca88dd0082483c2338030802f00440d290e68003007c0088025001e00cc000824f002e00ac01491188067004401c800f0002093c00b91fb006600a487d40338022003c000824f002e00e48fd80290022103c874402d891e147c0a384c08047007c00c80130a4a1a842598047098200b40408402802f045c00b86350952392402c40178952045c7658058802b007c00c801d002a0af400382d8801b123c1c6400980020042003c0d500110006b37827d000e007c0128013001e009c000800d03823f4401e8020801b00cc8b1400184fa00a400686fb0096005c15783ad2aae00047088084801b09f4012800d078e26544cb92630e0e008c3eb849d0091008e01483dd05064c6c044817d014e3e0404b8d9301620f04011401b8d9600dc016838c800f027c048802700361bec003966f003e0f1c3258025023220dc00785fd00a2013c3eb88491386252c026404fa5160f74419880f009d014676680a6809f09f409895890956548a026c0a7030e0212019c67d21d1001e1d6838f000e003c0138fca8037001c0078027078e027c02683ad071e17c4b37804f001a00cc4cc880512ae35f4410817d0fae1f7c00d9643014501360038027009a0034027c025003d0136b3789970e0e013404f83c70112061c3f98084809b003c013800701fe3f2a002c15d0009012e068800480030004224402980520012011c0010045012600280010325011e0598004808b001400080f6808702fc0024041800252aa01fd3ab000900f60ac8004807700040a78004807300140008142806f0504002403580b60012019cfd5000900be7c78004805b00140008dfe80575774002402785ba0012012c74d00090086000868b000900762958004803314f400240158a820012009c5450009003e0258004801b1e9c002400ba46e0012003c0050a8a007a002c011001600040028007006a3d140484005814e59bc00283ad078e030c13e819d06761f5c3f9817d13460212002c091000a003c1c5846b071e4edc1ec83df07ca007409e8149018601dc14a833b013e072c96a819705f90016000800f071611ac1c28007000a0fac1fa971d12c21c1c13e800d01b6028c0cd8343276e1f5c186400f800e003c4da89672e3a007a007c00f000e007c009971c801f003c00087d7000e024401a85431eee1f84044846a801f17a4a648090801b151c00b4007801a000401a800f000e12dc00a8163000614ec0574015800e12dc00780030a7602bc00a8164800f) (ReplayFast.packedGroup 3 0x140a680090036140c4c780068013007c000801d057900160018063008a1b041574003803e003c000801304aa00740a98003059e0abc360803b00460af2001c011000214941e8846b0006103c01a802f04fa07049334003803e00948a7801f0022000400c83d108d60c3c04f847100c90006000801f0022009400781d71389000601c80010e62002a000c0110072000436686c90d820f4423582af05520f1c04491788003007c01381ff0c4a00240108737001e192c0008005012212a441b82bd00523d8c01f4001803e00440008077001e192c0128255013e06b42c28091263e20dc8da972b16de20044018029075a)) (q (ReplayFast.packedGroup 1 0x112002c00f0002000c00f8019002610fc31080b70a4a007415e8015001a00b407d40038022000c00283d107f211aa002c01f000200640098525001e) (ReplayFast.packedGroup 0 0x7c00780010a4a000c2068025002e001403186cb0926)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41266 : (runProg 6 (evenMask 217) (s41266,get4 s41266 0) p41266).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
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
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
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
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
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
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5894 := (m.poolC false [17] [40, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [40, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6281 := (m.poolC false [15, 54] [40] 0 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6285 := (m.poolC false [15, 57] [40] 0 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 51] [40] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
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
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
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
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h22 h23 h30 h62 h64 h78 h84 h87 h88 h92 h126 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s41266 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2999,(R Z6774 u16 16),(R u1 Z3 1)⟩,⟨(R u45 Z622 45),Z4077,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R Z1622 u87 87) u127 127),Z5013,(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u107 Z2276 107),(R (R Z5560 u23 23) u87 87),(R u107 Z2276 107),(R u107 Z2276 107)⟩⟩,⟨⟨Z146,Z3339,(R Z7066 u16 16),Z146⟩,⟨(R u84 Z922 84),(R (R Z4376 u23 23) u87 87),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1864,(R Z5132 u78 78),Z1864,Z1864⟩,⟨(R u49 Z2490 49),Z5695,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z300,Z3601,(R Z7372 u16 16),Z300⟩,⟨Z1293,(R Z4648 u127 127),Z1293,Z1293⟩,⟨Z2012,(R (R (R Z5234 u23 23) u87 87) u127 127),Z2012,Z2012⟩,⟨(R Z2650 u20 20),Z6005,(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨Z471,Z3800,(R Z7761 u92 92),Z471⟩,⟨Z1417,(R Z4909 u78 78),Z1417,Z1417⟩,⟨Z2101,(R Z5451 u22 22),Z2101,Z2101⟩,⟨(R Z2834 u127 127),Z6376,(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3074 u64 64),Z6837,(R u65 Z26 65)⟩,⟨(R u30 Z691 30),(R Z4140 u78 78),(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5046 u127 127),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 Z2315 109),(R (R (R Z5580 u23 23) u87 87) u127 127),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u84 Z179 84),Z3415,Z7191,(R u84 Z179 84)⟩,⟨(R u84 Z1019 84),(R (R Z4402 u23 23) u87 87),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1890,(R Z5153 u78 78),Z1890,Z1890⟩,⟨(R u113 Z2515 113),(R Z5751 u127 127),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z349 u87 87),Z3653,(R Z7434 u92 92),(R Z349 u87 87)⟩,⟨(R u30 Z1318 30),(R Z4762 u78 78),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2047,Z5258,Z2047,Z2047⟩,⟨(R u84 Z2673 84),Z6084,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R Z507 u78 78),Z3832,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u30 Z1475 30),Z4932,(R u30 Z1475 30),(R u30 Z1475 30)⟩,⟨Z2202,(R Z5503 u22 22),Z2202,Z2202⟩,⟨Z2859,(R Z6470 u88 88),Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3153 u126 126) u127 127),Z6898,(R u1 Z43 1)⟩,⟨Z774,(R (R Z4188 u78 78) u127 127),Z774,Z774⟩,⟨Z1774,(R (R Z5072 u78 78) u127 127),Z1774,Z1774⟩,⟨(R u62 (R u45 Z2332 45) 62),Z5608,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨(R u1 Z211 1),Z3465,Z7279,(R u1 Z211 1)⟩,⟨(R Z1089 u87 87),Z4473,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1955,(R Z5175 u78 78),Z1955,Z1955⟩,⟨(R u113 Z2549 113),(R Z5795 u127 127),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3688,(R Z7595 u92 92),(R Z377 u16 16)⟩,⟨(R Z1358 u94 94),(R (R Z4814 u23 23) u87 87),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2063,Z5282,Z2063,Z2063⟩,⟨(R u113 Z2726 113),Z6174,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u107 Z547 107),Z3876,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1518,(R (R Z4969 u23 23) u87 87),Z1518,Z1518⟩,⟨(R u107 Z2227 107),(R (R Z5523 u23 23) u87 87),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u49 Z2902 49),(R Z6552 u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u128 (R (R Z3312 u126 126) u127 127) 128),(R Z6976 u88 88),(R u1 Z91 1)⟩,⟨(R Z827 u78 78),(R (R (R Z4314 u22 22) u23 23) u87 87),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u107 Z1828 107),(R Z5115 u78 78),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5655,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R Z268 u22 22),Z3545,(R (R Z7336 u16 16) u88 88),(R Z268 u22 22)⟩,⟨(R (R (R Z1223 u20 20) u22 22) u23 23),Z4540,(R (R (R Z1223 u20 20) u22 22) u23 23),(R (R (R Z1223 u20 20) u22 22) u23 23)⟩,⟨Z1982,(R Z5213 u22 22),Z1982,Z1982⟩,⟨(R u49 Z2588 49),Z5854,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z403 u88 88),Z3759,(R Z7674 u88 88),(R Z403 u88 88)⟩,⟨Z1385,Z4856,Z1385,Z1385⟩,⟨Z2085,(R (R (R Z5424 u22 22) u23 23) u87 87),Z2085,Z2085⟩,⟨(R Z2781 u126 126),(R Z6280 u16 16),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R Z590 u16 16),Z4012,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1578,Z4991,Z1578,Z1578⟩,⟨(R u43 Z2244 43),(R (R (R Z5541 u23 23) u87 87) u127 127),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u62 Z2959 62),Z6725,(R u62 Z2959 62),(R u62 Z2959 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u43 Z3016 43),Z6787,(R u1 Z9 1)⟩,⟨(R u45 Z631 45),Z4088,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u30 Z1626 30),Z5017,(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u45 Z2300 45),(R (R (R Z5565 u23 23) u87 87) u127 127),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R Z162 u20 20),Z3372,(R Z7131 u92 92),(R Z162 u20 20)⟩,⟨Z927,(R (R Z4380 u23 23) u87 87),Z927,Z927⟩,⟨Z1874,(R Z5138 u78 78),Z1874,Z1874⟩,⟨(R u49 Z2496 49),Z5708,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z315,Z3609,(R Z7381 u16 16),Z315⟩,⟨Z1304,Z4696,Z1304,Z1304⟩,⟨Z2020,Z5238,Z2020,Z2020⟩,⟨Z2660,Z6012,Z2660,Z2660⟩⟩,⟨⟨Z478,Z3816,Z7805,Z478⟩,⟨Z1425,(R Z4913 u78 78),Z1425,Z1425⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5460 u22 22),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R (R Z2838 u87 87) u127 127),(R Z6404 u88 88),(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u128 Z3079 128),(R Z6843 u92 92),(R u65 Z30 65)⟩,⟨(R Z746 u16 16),(R Z4146 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1743,(R (R (R Z5059 u23 23) u78 78) u87 87),Z1743,Z1743⟩,⟨(R u109 Z2320 109),Z5587,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u84 Z183 84),Z3433,Z7216,(R u84 Z183 84)⟩,⟨(R (R (R u84 Z1037 84) u88 88) u92 92),(R (R Z4411 u23 23) u87 87),(R (R (R u84 Z1037 84) u88 88) u92 92),(R (R (R u84 Z1037 84) u88 88) u92 92)⟩,⟨(R u45 Z1905 45),(R Z5159 u78 78),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2519 113),(R Z5760 u127 127),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z353,Z3661,(R Z7450 u92 92),Z353⟩,⟨Z1322,Z4773,Z1322,Z1322⟩,⟨Z2051,Z5262,Z2051,Z2051⟩,⟨(R u49 Z2682 49),Z6112,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z512,Z3840,Z512,Z512⟩,⟨Z1503,(R Z4953 u22 22),Z1503,Z1503⟩,⟨Z2206,(R (R Z5510 u23 23) u87 87),Z2206,Z2206⟩,⟨Z2867,(R Z6480 u88 88),Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R u62 Z3179 62) u64 64),(R Z6919 u16 16),(R u65 Z63 65)⟩,⟨Z809,(R (R Z4200 u23 23) u87 87),Z809,Z809⟩,⟨Z1779,(R (R (R Z5102 u23 23) u78 78) u87 87),Z1779,Z1779⟩,⟨(R u45 Z2336 45),Z5613,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3491,(R Z7296 u16 16),(R u65 Z226 65)⟩,⟨Z1127,Z4484,Z1127,Z1127⟩,⟨Z1964,(R Z5180 u78 78),Z1964,Z1964⟩,⟨(R u113 Z2553 113),Z5802,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z381,Z3712,(R (R Z7644 u88 88) u92 92),Z381⟩,⟨Z1362,(R (R Z4820 u23 23) u87 87),Z1362,Z1362⟩,⟨Z2067,Z5299,Z2067,Z2067⟩,⟨(R u62 Z2742 62),Z6190,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u107 Z556 107),Z3882,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u30 Z1525 30),(R (R Z4973 u23 23) u87 87),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u107 Z2232 107),(R (R Z5527 u23 23) u87 87),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u113 Z2921 113),Z6648,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u128 (R Z3316 u126 126) 128),Z7023,(R u1 Z102 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4325 u22 22),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1840,(R Z5119 u78 78),Z1840,Z1840⟩,⟨Z2435,Z5663,Z2435,Z2435⟩⟩,⟨⟨(R Z273 u22 22),Z3551,(R (R Z7340 u16 16) u88 88),(R Z273 u22 22)⟩,⟨Z1255,Z4556,Z1255,Z1255⟩,⟨Z1987,(R (R Z5221 u22 22) u127 127),Z1987,Z1987⟩,⟨(R u113 Z2603 113),Z5894,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z411 1),Z3763,(R Z7679 u88 88),(R u1 Z411 1)⟩,⟨Z1400,Z4868,Z1400,Z1400⟩,⟨Z2089,(R (R (R Z5428 u22 22) u23 23) u87 87),Z2089,Z2089⟩,⟨Z2787,Z6296,Z2787,Z2787⟩⟩,⟨⟨Z596,(R Z4048 u127 127),Z596,Z596⟩,⟨Z1585,Z4998,Z1585,Z1585⟩,⟨(R u43 Z2248 43),(R (R Z5545 u23 23) u87 87),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2975,Z6742,Z2975,Z2975⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u107 Z3035 107),Z6812,(R u1 Z18 1)⟩,⟨(R u109 Z659 109),Z4108,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5022,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u45 Z2307 45),(R (R Z5569 u23 23) u87 87),(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨(R Z167 u20 20),Z3382,Z7161,(R Z167 u20 20)⟩,⟨(R (R Z958 u20 20) u23 23),(R (R Z4384 u23 23) u87 87),(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨Z1879,(R Z5144 u78 78),Z1879,Z1879⟩,⟨(R u113 Z2507 113),(R Z5731 u127 127),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z330,Z3620,(R Z7386 u16 16),Z330⟩,⟨(R u30 Z1308 30),(R (R Z4737 u23 23) u87 87),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2032,Z5243,Z2032,Z2032⟩,⟨(R u84 Z2664 84),Z6032,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z488,Z3823,Z7834,Z488⟩,⟨(R Z1434 u20 20),(R Z4917 u78 78),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨Z2155,(R Z5477 u22 22),Z2155,Z2155⟩,⟨Z2843,Z6432,Z2843,Z2843⟩⟩⟩,⟨⟨⟨Z35,(R u128 Z3095 128),Z6869,Z35⟩,⟨Z750,(R Z4156 u78 78),Z750,Z750⟩,⟨Z1749,(R Z5063 u78 78),Z1749,Z1749⟩,⟨(R u109 Z2324 109),Z5594,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u84 Z187 84),Z3451,(R (R Z7228 u88 88) u92 92),(R u84 Z187 84)⟩,⟨Z1042,Z4421,Z1042,Z1042⟩,⟨(R u109 Z1925 109),(R (R Z5164 u78 78) u127 127),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2524 49),Z5769,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z359,Z3674,Z7468,Z359⟩,⟨(R u30 Z1326 30),(R (R (R Z4799 u22 22) u23 23) u87 87),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2055,(R Z5267 u127 127),Z2055,Z2055⟩,⟨(R u113 Z2708 113),Z6140,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u43 Z522 43),Z3860,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1507,(R Z4960 u22 22),Z1507,Z1507⟩,⟨(R u43 Z2216 43),(R (R Z5514 u23 23) u87 87),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2872,Z6508,Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3235 u64 64),(R Z6926 u16 16),(R u65 Z67 65)⟩,⟨Z813,Z4210,Z813,Z813⟩,⟨Z1784,(R (R (R Z5106 u23 23) u78 78) u87 87),Z1784,Z1784⟩,⟨(R u109 Z2356 109),(R Z5624 u127 127),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3498,(R (R Z7308 u16 16) u88 88),(R u65 Z233 65)⟩,⟨(R (R Z1142 u88 88) u94 94),(R Z4512 u127 127),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z1969,(R (R Z5186 u78 78) u127 127),Z1969,Z1969⟩,⟨(R u113 Z2557 113),Z5818,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z388,Z3718,(R (R Z7649 u88 88) u92 92),Z388⟩,⟨Z1367,Z4826,Z1367,Z1367⟩,⟨Z2077,(R Z5306 u127 127),Z2077,Z2077⟩,⟨(R Z2757 u22 22),(R Z6236 u16 16),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨Z565,Z3886,Z565,Z565⟩,⟨(R u62 (R u30 Z1532 30) 62),(R (R (R Z4978 u23 23) u87 87) u127 127),(R u62 (R u30 Z1532 30) 62),(R u62 (R u30 Z1532 30) 62)⟩,⟨(R u107 Z2236 107),(R (R Z5532 u23 23) u87 87),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u113 Z2934 113),Z6680,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3321,(R Z7057 u16 16),(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4359 u22 22),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1849,(R Z5123 u78 78),Z1849,Z1849⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5671 u127 127),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z289,Z3572,(R Z7351 u16 16),Z289⟩,⟨Z1279,(R Z4586 u127 127),Z1279,Z1279⟩,⟨Z1991,(R (R Z5225 u23 23) u87 87),Z1991,Z1991⟩,⟨(R u113 Z2613 113),Z5964,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3769,Z7706,(R u65 Z434 65)⟩,⟨(R Z1407 u92 92),Z4879,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2093,(R Z5436 u22 22),Z2093,Z2093⟩,⟨Z2801,(R Z6312 u92 92),Z2801,Z2801⟩⟩,⟨⟨Z609,(R Z4061 u22 22),Z609,Z609⟩,⟨(R Z1594 u23 23),Z5004,(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u43 Z2252 43),(R (R (R Z5550 u23 23) u87 87) u127 127),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2987,Z6762,Z2987,Z2987⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3052,(R Z6823 u88 88),(R u65 Z22 65)⟩,⟨(R Z665 u78 78),(R (R (R Z4133 u23 23) u78 78) u87 87),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5029,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 Z2311 45),(R (R Z5574 u23 23) u87 87),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R u84 Z175 84),Z3399,(R Z7182 u16 16),(R u84 Z175 84)⟩,⟨(R u84 Z972 84),(R (R Z4392 u23 23) u87 87),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1886,(R Z5149 u78 78),Z1886,Z1886⟩,⟨(R u113 Z2511 113),Z5744,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z341,Z3641,(R Z7392 u16 16),Z341⟩,⟨(R u30 Z1312 30),(R Z4755 u78 78),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2041,Z5252,Z2041,Z2041⟩,⟨(R u84 Z2669 84),(R Z6056 u88 88),(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨Z500,Z3828,Z7843,Z500⟩,⟨Z1466,(R (R Z4923 u23 23) u87 87),Z1466,Z1466⟩,⟨Z2178,(R Z5494 u22 22),Z2178,Z2178⟩,⟨Z2850,(R (R Z6456 u88 88) u92 92),Z2850,Z2850⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u62 (R u45 Z3115 45) 62),(R Z6885 u16 16),(R u1 Z39 1)⟩,⟨Z755,(R Z4168 u78 78),Z755,Z755⟩,⟨Z1768,(R Z5067 u78 78),Z1768,Z1768⟩,⟨(R u109 Z2328 109),Z5603,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3460,(R Z7249 u92 92),(R u1 Z200 1)⟩,⟨Z1076,Z4448,Z1076,Z1076⟩,⟨Z1939,(R Z5169 u78 78),Z1939,Z1939⟩,⟨(R u49 Z2529 49),Z5776,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z366,Z3682,Z7540,Z366⟩,⟨Z1353,(R Z4809 u22 22),Z1353,Z1353⟩,⟨Z2059,Z5274,Z2059,Z2059⟩,⟨(R u113 Z2718 113),Z6152,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u43 Z531 43),Z3868,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1514 u94 94),(R (R Z4965 u22 22) u127 127),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u43 Z2223 43),(R (R Z5518 u23 23) u87 87),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u128 Z2880 128),(R Z6545 u92 92),(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u128 Z3308 128),(R Z6930 u16 16),(R u65 Z71 65)⟩,⟨Z823,Z4232,Z823,Z823⟩,⟨(R u107 Z1815 107),(R (R (R Z5110 u23 23) u78 78) u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2382,(R Z5642 u127 127),Z2382,Z2382⟩⟩,⟨⟨Z247,Z3517,(R Z7327 u16 16),Z247⟩,⟨(R Z1146 u94 94),Z4532,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1975,(R (R (R Z5208 u22 22) u23 23) u87 87),Z1975,Z1975⟩,⟨(R u49 Z2576 49),Z5840,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z397,Z3735,(R Z7664 u88 88),Z397⟩,⟨Z1372,(R Z4837 u127 127),Z1372,Z1372⟩,⟨Z2081,(R (R (R Z5420 u22 22) u23 23) u87 87),Z2081,Z2081⟩,⟨Z2772,(R (R Z6256 u16 16) u92 92),Z2772,Z2772⟩⟩,⟨⟨(R Z586 u16 16),(R Z3980 u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1572,Z4985,Z1572,Z1572⟩,⟨(R u107 Z2240 107),(R (R Z5536 u23 23) u87 87),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u62 Z2947 62),Z6713,(R u62 Z2947 62),(R u62 Z2947 62)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3327,(R Z7062 u16 16),(R u65 Z128 65)⟩,⟨(R (R Z906 u20 20) u22 22),(R (R Z4372 u23 23) u87 87),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨Z1858,(R Z5128 u78 78),Z1858,Z1858⟩,⟨(R u128 Z2478 128),Z5680,(R u128 Z2478 128),(R u128 Z2478 128)⟩⟩,⟨⟨Z296,Z3582,(R (R Z7358 u16 16) u92 92),Z296⟩,⟨Z1286,(R Z4620 u127 127),Z1286,Z1286⟩,⟨Z1995,(R (R Z5229 u23 23) u87 87),Z1995,Z1995⟩,⟨Z2626,Z5980,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z449 65),Z3793,(R Z7754 u92 92),(R u65 Z449 65)⟩,⟨(R Z1411 u92 92),(R Z4904 u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2097,(R (R Z5442 u22 22) u127 127),Z2097,Z2097⟩,⟨(R Z2811 u23 23),Z6332,(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z4066 u23 23) u87 87),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1604,Z5008,Z1604,Z1604⟩,⟨(R u107 Z2272 107),(R (R Z5555 u23 23) u87 87),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z2994 u126 126),(R Z6768 u16 16),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u43 Z3005 43),(R Z6775 u16 16),(R u1 Z4 1)⟩,⟨(R u45 Z625 45),Z4080,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R (R Z1623 u87 87) u127 127),Z5014,(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u107 Z2277 107),(R (R Z5561 u23 23) u87 87),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z150,Z3341,(R (R Z7108 u88 88) u92 92),Z150⟩,⟨(R u84 Z923 84),(R (R Z4377 u23 23) u87 87),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1866,(R Z5133 u78 78),Z1866,Z1866⟩,⟨(R u49 Z2491 49),(R Z5697 u127 127),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z302,Z3602,(R Z7374 u16 16),Z302⟩,⟨Z1299,Z4676,Z1299,Z1299⟩,⟨Z2015,Z5235,Z2015,Z2015⟩,⟨(R Z2651 u20 20),Z6006,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z472,Z3810,(R Z7763 u92 92),Z472⟩,⟨Z1419,(R Z4910 u78 78),Z1419,Z1419⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5453 u22 22) u127 127),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R (R Z2835 u87 87) u127 127),Z6380,(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3075 u64 64),(R Z6840 u92 92),(R u65 Z27 65)⟩,⟨(R Z693 u16 16),(R Z4141 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5048,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u109 Z2316 109),(R (R Z5581 u23 23) u87 87),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z180,Z3417,(R Z7192 u92 92),Z180⟩,⟨(R u84 Z1025 84),(R (R Z4404 u23 23) u87 87),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u45 Z1892 45),(R Z5154 u78 78),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2516 113),Z5755,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z350 u87 87),Z3654,Z7441,(R Z350 u87 87)⟩,⟨(R u30 Z1319 30),(R Z4765 u78 78),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2048,Z5259,Z2048,Z2048⟩,⟨(R u84 Z2674 84),Z6092,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R Z508 u78 78),Z3833,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1477,Z4934,Z1477,Z1477⟩,⟨Z2203,(R (R Z5505 u22 22) u127 127),Z2203,Z2203⟩,⟨(R Z2861 u64 64),(R Z6472 u88 88),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u62 (R u30 Z3165 30) 62),Z6911,(R u1 Z44 1)⟩,⟨Z775,(R (R Z4197 u23 23) u87 87),Z775,Z775⟩,⟨Z1775,(R (R (R (R Z5088 u22 22) u23 23) u78 78) u87 87),Z1775,Z1775⟩,⟨(R u45 Z2333 45),Z5609,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u1 Z213 1),Z3467,Z7280,(R u1 Z213 1)⟩,⟨(R Z1090 u87 87),Z4474,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1956,(R (R Z5177 u78 78) u127 127),Z1956,Z1956⟩,⟨(R u113 Z2550 113),Z5796,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3707,Z7606,(R Z378 u16 16)⟩,⟨(R (R Z1359 u92 92) u94 94),(R (R Z4815 u23 23) u87 87),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨Z2064,Z5287,Z2064,Z2064⟩,⟨Z2731,Z6176,Z2731,Z2731⟩⟩,⟨⟨(R u107 Z548 107),Z3878,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u30 Z1520 30),(R (R Z4970 u23 23) u87 87),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u107 Z2228 107),(R (R Z5524 u23 23) u87 87),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u49 Z2908 49),(R Z6560 u92 92),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u128 (R (R Z3313 u126 126) u127 127) 128),(R Z6993 u92 92),(R u1 Z92 1)⟩,⟨(R Z829 u78 78),(R (R (R Z4316 u22 22) u23 23) u87 87),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1833,(R Z5116 u78 78),Z1833,Z1833⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5658,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R Z270 u22 22),Z3546,(R (R Z7337 u16 16) u88 88),(R Z270 u22 22)⟩,⟨(R (R (R Z1224 u20 20) u22 22) u23 23),(R Z4549 u127 127),(R (R (R Z1224 u20 20) u22 22) u23 23),(R (R (R Z1224 u20 20) u22 22) u23 23)⟩,⟨Z1984,(R Z5217 u22 22),Z1984,Z1984⟩,⟨(R u49 Z2590 49),Z5857,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z404 u88 88),Z3760,(R Z7675 u88 88),(R Z404 u88 88)⟩,⟨Z1397,(R Z4858 u127 127),Z1397,Z1397⟩,⟨Z2086,(R (R (R Z5425 u22 22) u23 23) u87 87),Z2086,Z2086⟩,⟨(R Z2782 u126 126),(R Z6281 u16 16),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R Z591 u16 16),Z4016,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1579,Z4992,Z1579,Z1579⟩,⟨(R u43 Z2245 43),(R (R Z5542 u23 23) u87 87),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2962,(R Z6732 u16 16),Z2962,Z2962⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u43 Z3018 43),(R Z6796 u92 92),(R u1 Z11 1)⟩,⟨(R u45 Z633 45),Z4092,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u30 Z1627 30),Z5018,(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u45 Z2301 45),(R (R Z5566 u23 23) u87 87),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R Z164 u20 20),Z3373,Z7158,(R Z164 u20 20)⟩,⟨Z934,(R (R Z4381 u23 23) u87 87),Z934,Z934⟩,⟨Z1875,(R Z5141 u78 78),Z1875,Z1875⟩,⟨(R u49 Z2499 49),Z5714,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z318,Z3612,(R Z7383 u16 16),Z318⟩,⟨Z1305,(R Z4708 u127 127),Z1305,Z1305⟩,⟨Z2021,Z5239,Z2021,Z2021⟩,⟨(R u84 Z2661 84),Z6016,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z480,Z3817,Z7809,Z480⟩,⟨Z1426,(R Z4914 u78 78),Z1426,Z1426⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5461 u22 22),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R (R Z2839 u87 87) u127 127),(R Z6412 u92 92),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3080,(R Z6845 u92 92),(R u65 Z31 65)⟩,⟨(R Z747 u16 16),(R Z4148 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1744,(R Z5060 u78 78),Z1744,Z1744⟩,⟨(R u109 Z2321 109),Z5588,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u84 Z184 84),Z3434,(R Z7217 u92 92),(R u84 Z184 84)⟩,⟨(R (R u84 Z1038 84) u88 88),(R (R Z4412 u23 23) u87 87),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1913,(R Z5160 u78 78),Z1913,Z1913⟩,⟨(R u113 Z2521 113),Z5761,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z354,Z3670,(R Z7451 u92 92),Z354⟩,⟨Z1323,Z4774,Z1323,Z1323⟩,⟨Z2052,Z5263,Z2052,Z2052⟩,⟨(R u49 Z2688 49),Z6116,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u43 Z516 43),Z3854,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1504,(R Z4954 u22 22),Z1504,Z1504⟩,⟨(R u43 Z2212 43),(R (R Z5511 u23 23) u87 87),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u128 Z2868 128),(R Z6482 u88 88),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3229,(R (R Z6920 u16 16) u88 88),(R u65 Z64 65)⟩,⟨Z810,Z4204,Z810,Z810⟩,⟨Z1780,(R (R (R Z5103 u23 23) u78 78) u87 87),Z1780,Z1780⟩,⟨(R u62 (R u45 Z2337 45) 62),Z5614,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨(R u65 Z227 65),Z3493,(R (R Z7297 u16 16) u92 92),(R u65 Z227 65)⟩,⟨Z1128,Z4492,Z1128,Z1128⟩,⟨Z1965,(R (R Z5182 u78 78) u127 127),Z1965,Z1965⟩,⟨(R u113 Z2554 113),Z5804,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z383,Z3713,(R (R Z7646 u88 88) u92 92),Z383⟩,⟨Z1364,(R (R Z4822 u23 23) u87 87),Z1364,Z1364⟩,⟨Z2068,Z5300,Z2068,Z2068⟩,⟨(R u62 Z2745 62),Z6208,(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨(R u107 Z557 107),Z3883,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u62 (R u30 Z1526 30) 62),(R (R Z4974 u23 23) u87 87),(R u62 (R u30 Z1526 30) 62),(R u62 (R u30 Z1526 30) 62)⟩,⟨(R u107 Z2233 107),(R (R Z5528 u23 23) u87 87),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u113 Z2924 113),Z6660,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3317,Z7024,(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4333 u22 22),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1841,(R Z5120 u78 78),Z1841,Z1841⟩,⟨(R Z2456 u64 64),Z5664,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z276,Z3553,(R (R Z7341 u16 16) u88 88),Z276⟩,⟨Z1275,Z4560,Z1275,Z1275⟩,⟨Z1988,(R (R Z5222 u23 23) u87 87),Z1988,Z1988⟩,⟨(R u113 Z2604 113),(R Z5906 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3764,(R Z7682 u88 88),(R u1 Z414 1)⟩,⟨Z1401,Z4869,Z1401,Z1401⟩,⟨Z2090,(R (R (R (R Z5430 u22 22) u23 23) u87 87) u127 127),Z2090,Z2090⟩,⟨Z2789,Z6300,Z2789,Z2789⟩⟩,⟨⟨Z602,(R Z4050 u78 78),Z602,Z602⟩,⟨Z1588,Z4999,Z1588,Z1588⟩,⟨(R u43 Z2249 43),(R (R Z5546 u23 23) u87 87),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2976,(R Z6748 u16 16),Z2976,Z2976⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u107 Z3041 107),(R (R Z6819 u88 88) u92 92),(R u65 Z19 65)⟩,⟨(R u109 Z660 109),(R Z4120 u127 127),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u128 Z1661 128),Z5023,(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u45 Z2308 45),(R (R (R Z5571 u23 23) u87 87) u127 127),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z172,Z3390,Z7170,Z172⟩,⟨(R (R Z959 u20 20) u23 23),(R (R Z4386 u23 23) u87 87),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1882,(R Z5145 u78 78),Z1882,Z1882⟩,⟨(R u113 Z2508 113),Z5734,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z331,Z3632,(R Z7388 u16 16),Z331⟩,⟨Z1309,Z4739,Z1309,Z1309⟩,⟨Z2034,Z5244,Z2034,Z2034⟩,⟨Z2666,Z6036,Z2666,Z2666⟩⟩,⟨⟨Z489,Z3825,Z7835,Z489⟩,⟨(R Z1435 u20 20),(R Z4918 u78 78),(R Z1435 u20 20),(R Z1435 u20 20)⟩,⟨Z2175,(R (R Z5480 u22 22) u127 127),Z2175,Z2175⟩,⟨Z2844,Z6440,Z2844,Z2844⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3102 u92 92),Z6870,(R u1 Z36 1)⟩,⟨Z751,(R Z4160 u78 78),Z751,Z751⟩,⟨Z1754,(R Z5064 u78 78),Z1754,Z1754⟩,⟨(R u109 Z2325 109),Z5595,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z189,Z3452,(R Z7236 u88 88),Z189⟩,⟨(R (R Z1063 u22 22) u23 23),Z4423,(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨(R u109 Z1930 109),(R Z5165 u78 78),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2525 49),Z5770,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z360,Z3675,Z7475,Z360⟩,⟨Z1341,(R Z4801 u22 22),Z1341,Z1341⟩,⟨Z2056,Z5268,Z2056,Z2056⟩,⟨(R u113 Z2712 113),Z6144,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u43 Z525 43),Z3861,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1509,(R Z4961 u22 22),Z1509,Z1509⟩,⟨(R u43 Z2217 43),(R (R Z5515 u23 23) u87 87),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u128 Z2874 128),Z6524,(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3236 u64 64),(R Z6927 u16 16),(R u65 Z68 65)⟩,⟨Z820,Z4212,Z820,Z820⟩,⟨(R u43 Z1789 43),(R (R (R Z5107 u23 23) u78 78) u87 87),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u109 Z2357 109),(R Z5631 u127 127),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u65 Z237 65),Z3500,(R Z7314 u16 16),(R u65 Z237 65)⟩,⟨(R (R Z1143 u88 88) u94 94),Z4514,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z1970,(R Z5187 u78 78),Z1970,Z1970⟩,⟨(R u113 Z2558 113),Z5819,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z390,Z3719,(R (R Z7650 u88 88) u92 92),Z390⟩,⟨Z1368,Z4827,Z1368,Z1368⟩,⟨Z2078,(R Z5311 u127 127),Z2078,Z2078⟩,⟨Z2763,(R (R Z6246 u16 16) u88 88),Z2763,Z2763⟩⟩,⟨⟨Z573,Z3926,Z573,Z573⟩,⟨(R u62 (R u30 Z1535 30) 62),Z4979,(R u62 (R u30 Z1535 30) 62),(R u62 (R u30 Z1535 30) 62)⟩,⟨(R u107 Z2237 107),(R (R Z5533 u23 23) u87 87),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u113 Z2937 113),Z6684,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3322,(R (R Z7058 u16 16) u92 92),(R u65 Z125 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4369 u23 23) u87 87),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1850,(R Z5124 u78 78),Z1850,Z1850⟩,⟨(R (R Z2460 u16 16) u64 64),Z5672,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z292,Z3575,(R (R Z7354 u16 16) u92 92),Z292⟩,⟨Z1281,(R Z4588 u127 127),Z1281,Z1281⟩,⟨Z1992,(R (R Z5226 u23 23) u87 87),Z1992,Z1992⟩,⟨(R u113 Z2614 113),(R Z5968 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3771,Z7709,(R u65 Z437 65)⟩,⟨(R Z1408 u92 92),Z4885,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2094,(R Z5438 u22 22),Z2094,Z2094⟩,⟨Z2804,Z6320,Z2804,Z2804⟩⟩,⟨⟨(R Z612 u92 92),(R Z4063 u22 22),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R Z1597 u23 23),Z5005,(R Z1597 u23 23),(R Z1597 u23 23)⟩,⟨(R u107 Z2269 107),(R (R Z5552 u23 23) u87 87),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2988,(R Z6765 u16 16),Z2988,Z2988⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3061,(R Z6824 u88 88),(R u65 Z23 65)⟩,⟨(R u30 Z677 30),(R (R (R Z4134 u23 23) u78 78) u87 87),(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5035 u127 127),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u45 Z2312 45),(R (R (R Z5576 u23 23) u87 87) u127 127),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z176,Z3401,(R Z7183 u16 16),Z176⟩,⟨Z982,(R (R Z4394 u23 23) u87 87),Z982,Z982⟩,⟨Z1887,(R Z5150 u78 78),Z1887,Z1887⟩,⟨(R u113 Z2512 113),(R Z5746 u127 127),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z344,Z3649,(R Z7393 u16 16),Z344⟩,⟨(R u30 Z1313 30),(R Z4757 u78 78),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2043,Z5253,Z2043,Z2043⟩,⟨(R u84 Z2670 84),(R Z6064 u92 92),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z501,Z3829,Z501,Z501⟩,⟨(R u30 Z1467 30),Z4926,(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨Z2197,(R Z5499 u22 22),Z2197,Z2197⟩,⟨Z2852,(R Z6464 u88 88),Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u45 Z3121 45),(R Z6889 u88 88),(R u1 Z40 1)⟩,⟨Z758,(R Z4172 u78 78),Z758,Z758⟩,⟨Z1769,(R Z5068 u78 78),Z1769,Z1769⟩,⟨Z2329,Z5604,Z2329,Z2329⟩⟩,⟨⟨(R u1 Z201 1),Z3462,(R Z7251 u92 92),(R u1 Z201 1)⟩,⟨Z1077,Z4452,Z1077,Z1077⟩,⟨Z1943,(R (R Z5171 u78 78) u127 127),Z1943,Z1943⟩,⟨(R u49 Z2530 49),(R Z5778 u127 127),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z369,Z3683,(R Z7578 u92 92),Z369⟩,⟨(R (R Z1354 u92 92) u94 94),(R Z4810 u22 22),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨Z2060,(R Z5276 u127 127),Z2060,Z2060⟩,⟨(R u113 Z2719 113),Z6156,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u43 Z532 43),Z3873,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R Z1515 u94 94),(R (R Z4966 u23 23) u87 87),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u43 Z2224 43),(R (R (R Z5520 u23 23) u87 87) u127 127),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u128 Z2883 128),(R Z6546 u92 92),(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩⟩,⟨⟨⟨Z87,(R u128 Z3309 128),Z6944,Z87⟩,⟨(R Z824 u78 78),Z4236,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u107 Z1818 107),(R (R (R Z5111 u23 23) u78 78) u87 87),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5646 u127 127),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z249,Z3519,(R (R Z7332 u16 16) u88 88),Z249⟩,⟨(R (R Z1147 u88 88) u94 94),Z4536,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z1976,(R Z5209 u22 22),Z1976,Z1976⟩,⟨(R u49 Z2578 49),(R Z5842 u127 127),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z400 u88 88),Z3737,(R Z7667 u88 88),(R Z400 u88 88)⟩,⟨Z1378,Z4838,Z1378,Z1378⟩,⟨Z2082,(R (R (R Z5421 u22 22) u23 23) u87 87),Z2082,Z2082⟩,⟨Z2773,(R Z6264 u16 16),Z2773,Z2773⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z3996 u23 23) u87 87),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1573,Z4987,Z1573,Z1573⟩,⟨(R u107 Z2241 107),(R (R Z5537 u23 23) u87 87),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u62 Z2952 62),(R Z6715 u16 16),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3328,(R Z7063 u16 16),(R u65 Z130 65)⟩,⟨(R Z907 u20 20),(R (R Z4373 u23 23) u87 87),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1859,(R Z5129 u78 78),Z1859,Z1859⟩,⟨(R u128 Z2480 128),(R Z5686 u127 127),(R u128 Z2480 128),(R u128 Z2480 128)⟩⟩,⟨⟨(R Z297 u78 78),Z3583,(R (R Z7359 u16 16) u92 92),(R Z297 u78 78)⟩,⟨Z1287,Z4628,Z1287,Z1287⟩,⟨Z1996,(R (R Z5230 u23 23) u87 87),Z1996,Z1996⟩,⟨Z2628,(R Z5984 u88 88),Z2628,Z2628⟩⟩,⟨⟨Z455,Z3794,(R Z7755 u92 92),Z455⟩,⟨Z1412,(R (R Z4906 u22 22) u78 78),Z1412,Z1412⟩,⟨Z2098,(R Z5445 u22 22),Z2098,Z2098⟩,⟨(R Z2813 u23 23),Z6336,(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R Z616 u92 92),(R (R Z4067 u23 23) u87 87),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1610,Z5009,Z1610,Z1610⟩,⟨(R u107 Z2273 107),(R (R Z5556 u23 23) u87 87),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z2995 u126 126),(R (R Z6769 u16 16) u92 92),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u43 Z3009 43),(R Z6776 u16 16),(R u1 Z5 1)⟩,⟨(R u45 Z627 45),Z4082,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R (R Z1624 u87 87) u127 127),Z5015,(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u107 Z2278 107),(R (R Z5562 u23 23) u87 87),(R u107 Z2278 107),(R u107 Z2278 107)⟩⟩,⟨⟨Z152,Z3353,(R Z7112 u88 88),Z152⟩,⟨(R u84 Z924 84),(R (R Z4378 u23 23) u87 87),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1870,(R Z5135 u78 78),Z1870,Z1870⟩,⟨(R u49 Z2492 49),Z5699,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z305,Z3606,(R Z7377 u16 16),Z305⟩,⟨Z1301,Z4680,Z1301,Z1301⟩,⟨Z2017,Z5236,Z2017,Z2017⟩,⟨(R Z2653 u20 20),Z6007,(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨Z475,Z3811,(R Z7764 u92 92),Z475⟩,⟨Z1420,(R Z4911 u78 78),Z1420,Z1420⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5455 u22 22),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R Z2836 u87 87),Z6384,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3077 u64 64),(R Z6841 u92 92),(R u65 Z28 65)⟩,⟨Z724,(R Z4142 u78 78),Z724,Z724⟩,⟨Z1731,(R Z5050 u127 127),Z1731,Z1731⟩,⟨(R u109 Z2317 109),(R (R (R Z5583 u23 23) u87 87) u127 127),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u84 Z181 84),Z3420,Z7196,(R u84 Z181 84)⟩,⟨(R u84 Z1031 84),(R (R Z4408 u23 23) u87 87),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u45 Z1898 45),(R (R Z5156 u78 78) u127 127),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2517 113),Z5757,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z351 u87 87),Z3656,Z7442,(R Z351 u87 87)⟩,⟨(R u30 Z1320 30),(R (R Z4767 u78 78) u127 127),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨Z2049,Z5260,Z2049,Z2049⟩,⟨Z2675,Z6096,Z2675,Z2675⟩⟩,⟨⟨(R Z510 u78 78),Z3835,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1480,(R Z4936 u127 127),Z1480,Z1480⟩,⟨Z2204,(R (R Z5507 u22 22) u127 127),Z2204,Z2204⟩,⟨(R Z2864 u64 64),(R Z6474 u88 88),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u62 (R u30 Z3167 30) 62),Z6915,(R u1 Z45 1)⟩,⟨Z776,(R (R Z4198 u23 23) u87 87),Z776,Z776⟩,⟨Z1776,(R (R Z5091 u22 22) u78 78),Z1776,Z1776⟩,⟨(R u45 Z2334 45),Z5610,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3488,Z7281,(R u65 Z221 65)⟩,⟨(R Z1091 u87 87),Z4476,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1960,(R Z5178 u78 78),Z1960,Z1960⟩,⟨(R u113 Z2551 113),Z5797,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3708,(R (R Z7633 u88 88) u92 92),(R Z379 u16 16)⟩,⟨Z1360,(R (R Z4816 u23 23) u87 87),Z1360,Z1360⟩,⟨Z2065,(R Z5291 u127 127),Z2065,Z2065⟩,⟨Z2734,Z6184,Z2734,Z2734⟩⟩,⟨⟨(R u107 Z551 107),Z3880,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u30 Z1522 30),(R (R Z4971 u23 23) u87 87),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u107 Z2229 107),(R (R Z5525 u23 23) u87 87),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u49 Z2911 49),Z6620,(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u128 (R (R Z3314 u126 126) u127 127) 128),(R Z6995 u92 92),(R u1 Z100 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4321 u22 22),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1837,(R Z5117 u78 78),Z1837,Z1837⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5660,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R Z271 u22 22),Z3547,(R (R Z7338 u16 16) u88 88),(R Z271 u22 22)⟩,⟨(R (R Z1227 u20 20) u22 22),(R Z4551 u127 127),(R (R Z1227 u20 20) u22 22),(R (R Z1227 u20 20) u22 22)⟩,⟨Z1985,(R Z5218 u22 22),Z1985,Z1985⟩,⟨(R u49 Z2591 49),(R Z5861 u127 127),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z405 u88 88),Z3761,(R Z7676 u88 88),(R Z405 u88 88)⟩,⟨Z1398,Z4859,Z1398,Z1398⟩,⟨Z2087,(R (R (R Z5426 u22 22) u23 23) u87 87),Z2087,Z2087⟩,⟨(R Z2784 u126 126),(R Z6284 u16 16),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z592,Z4020,Z592,Z592⟩,⟨Z1582,Z4996,Z1582,Z1582⟩,⟨(R u43 Z2246 43),(R (R Z5543 u23 23) u87 87),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u62 Z2963 62),(R Z6736 u88 88),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u107 Z3028 107),Z6800,(R u1 Z12 1)⟩,⟨(R u45 Z634 45),Z4100,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1630,(R Z5020 u127 127),Z1630,Z1630⟩,⟨(R u45 Z2303 45),(R (R Z5567 u23 23) u87 87),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R Z165 u20 20),Z3375,Z7159,(R Z165 u20 20)⟩,⟨Z936,(R (R Z4382 u23 23) u87 87),Z936,Z936⟩,⟨Z1876,(R Z5142 u78 78),Z1876,Z1876⟩,⟨(R u49 Z2505 49),(R Z5716 u127 127),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z323 u23 23),Z3613,(R Z7384 u16 16),(R Z323 u23 23)⟩,⟨Z1306,(R Z4720 u127 127),Z1306,Z1306⟩,⟨Z2022,Z5241,Z2022,Z2022⟩,⟨Z2662,Z6020,Z2662,Z2662⟩⟩,⟨⟨Z484,Z3818,Z7819,Z484⟩,⟨Z1429,(R Z4915 u78 78),Z1429,Z1429⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5463 u22 22) u127 127),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2840,Z6424,Z2840,Z2840⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u128 Z3083 128),Z6857,(R u65 Z32 65)⟩,⟨(R Z748 u16 16),(R Z4150 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1745,(R Z5061 u78 78),Z1745,Z1745⟩,⟨(R u109 Z2322 109),Z5592,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z185,Z3437,Z7225,Z185⟩,⟨(R (R (R u84 Z1040 84) u88 88) u92 92),(R (R (R Z4418 u23 23) u87 87) u127 127),(R (R (R u84 Z1040 84) u88 88) u92 92),(R (R (R u84 Z1040 84) u88 88) u92 92)⟩,⟨(R u109 Z1918 109),(R Z5161 u78 78),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2522,(R Z5767 u127 127),Z2522,Z2522⟩⟩,⟨⟨Z356,Z3671,Z7462,Z356⟩,⟨(R u30 Z1324 30),Z4779,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2053,Z5264,Z2053,Z2053⟩,⟨(R u49 Z2693 49),(R Z6124 u88 88),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u43 Z519 43),Z3858,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1505,(R Z4955 u22 22),Z1505,Z1505⟩,⟨(R u43 Z2213 43),(R (R Z5512 u23 23) u87 87),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2869,(R Z6484 u88 88),Z2869,Z2869⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3232 u64 64),(R Z6921 u16 16),(R u65 Z65 65)⟩,⟨Z811,Z4206,Z811,Z811⟩,⟨Z1781,(R (R (R Z5104 u23 23) u78 78) u87 87),Z1781,Z1781⟩,⟨(R u45 Z2338 45),(R Z5616 u127 127),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u65 Z231 65),Z3495,(R Z7301 u16 16),(R u65 Z231 65)⟩,⟨Z1131,Z4496,Z1131,Z1131⟩,⟨Z1966,(R Z5183 u78 78),Z1966,Z1966⟩,⟨(R u113 Z2555 113),(R Z5806 u127 127),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z384,Z3715,(R (R Z7647 u88 88) u92 92),Z384⟩,⟨Z1365,(R (R Z4823 u23 23) u87 87),Z1365,Z1365⟩,⟨Z2069,(R Z5302 u127 127),Z2069,Z2069⟩,⟨(R u62 Z2748 62),Z6216,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R u107 Z558 107),Z3884,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u62 (R u30 Z1529 30) 62),(R (R Z4975 u23 23) u87 87),(R u62 (R u30 Z1529 30) 62),(R u62 (R u30 Z1529 30) 62)⟩,⟨(R u107 Z2234 107),(R (R Z5529 u23 23) u87 87),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u113 Z2928 113),Z6664,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3318,(R Z7054 u16 16),(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4348 u22 22),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1843,(R Z5121 u78 78),Z1843,Z1843⟩,⟨(R Z2457 u16 16),Z5668,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z283,Z3555,(R (R Z7343 u16 16) u92 92),Z283⟩,⟨Z1276,Z4568,Z1276,Z1276⟩,⟨Z1989,(R (R Z5223 u23 23) u87 87),Z1989,Z1989⟩,⟨(R u113 Z2605 113),Z5956,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3765,(R Z7694 u92 92),(R u1 Z420 1)⟩,⟨Z1403,Z4872,Z1403,Z1403⟩,⟨Z2091,(R Z5433 u22 22),Z2091,Z2091⟩,⟨Z2792,(R Z6304 u88 88),Z2792,Z2792⟩⟩,⟨⟨Z604,(R Z4052 u78 78),Z604,Z604⟩,⟨Z1591,(R Z5001 u127 127),Z1591,Z1591⟩,⟨(R u43 Z2250 43),(R (R Z5547 u23 23) u87 87),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2982,Z6758,Z2982,Z2982⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u107 Z3045 107),(R Z6821 u88 88),(R u65 Z20 65)⟩,⟨(R u109 Z663 109),(R Z4124 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R (R (R Z1672 u88 88) u92 92) u94 94),Z5024,(R (R (R Z1672 u88 88) u92 92) u94 94),(R (R (R Z1672 u88 88) u92 92) u94 94)⟩,⟨(R u45 Z2309 45),(R (R Z5572 u23 23) u87 87),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R u84 Z173 84),Z3392,(R Z7173 u16 16),(R u84 Z173 84)⟩,⟨(R u84 Z970 84),(R (R Z4388 u23 23) u87 87),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1884,(R (R Z5147 u78 78) u127 127),Z1884,Z1884⟩,⟨(R u113 Z2509 113),Z5735,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z333,Z3635,(R Z7389 u16 16),Z333⟩,⟨Z1310,(R Z4751 u78 78),Z1310,Z1310⟩,⟨Z2035,(R Z5246 u127 127),Z2035,Z2035⟩,⟨(R u84 Z2667 84),Z6044,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z495,Z3826,Z7837,Z495⟩,⟨(R Z1438 u20 20),(R (R Z4920 u78 78) u127 127),(R Z1438 u20 20),(R Z1438 u20 20)⟩,⟨Z2176,(R Z5485 u22 22),Z2176,Z2176⟩,⟨Z2846,Z6444,Z2846,Z2846⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3105,Z6871,(R u1 Z37 1)⟩,⟨Z752,(R Z4162 u78 78),Z752,Z752⟩,⟨Z1755,(R Z5065 u78 78),Z1755,Z1755⟩,⟨(R u109 Z2326 109),(R Z5597 u127 127),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z194,Z3454,(R Z7238 u92 92),Z194⟩,⟨(R (R Z1064 u22 22) u23 23),Z4432,(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨(R u109 Z1931 109),(R Z5166 u78 78),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2526 49),Z5771,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z363,Z3677,(R (R Z7502 u88 88) u92 92),Z363⟩,⟨Z1342,(R Z4802 u22 22),Z1342,Z1342⟩,⟨Z2057,Z5269,Z2057,Z2057⟩,⟨(R u113 Z2713 113),Z6145,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u43 Z528 43),Z3863,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1510,(R Z4962 u22 22),Z1510,Z1510⟩,⟨(R u43 Z2221 43),(R (R Z5516 u23 23) u87 87),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u128 Z2877 128),(R Z6540 u92 92),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3237,(R Z6928 u16 16),(R u65 Z69 65)⟩,⟨Z821,Z4216,Z821,Z821⟩,⟨(R u43 Z1793 43),(R (R (R Z5108 u23 23) u78 78) u87 87),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u109 Z2360 109),Z5638,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3501,(R (R Z7320 u16 16) u88 88),(R u65 Z239 65)⟩,⟨(R Z1144 u88 88),Z4516,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1972,(R (R Z5189 u78 78) u127 127),Z1972,Z1972⟩,⟨Z2574,(R Z5822 u127 127),Z2574,Z2574⟩⟩,⟨⟨Z392,Z3722,(R Z7661 u88 88),Z392⟩,⟨Z1369,Z4828,Z1369,Z1369⟩,⟨Z2079,(R (R (R Z5418 u22 22) u23 23) u87 87),Z2079,Z2079⟩,⟨Z2764,(R (R Z6248 u16 16) u88 88),Z2764,Z2764⟩⟩,⟨⟨Z579,Z3934,Z579,Z579⟩,⟨(R u62 (R u30 Z1538 30) 62),Z4980,(R u62 (R u30 Z1538 30) 62),(R u62 (R u30 Z1538 30) 62)⟩,⟨(R u107 Z2238 107),(R (R Z5534 u23 23) u87 87),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2942,Z6692,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3323,(R Z7060 u16 16),(R u65 Z126 65)⟩,⟨(R (R Z904 u20 20) u22 22),(R (R Z4370 u23 23) u87 87),(R (R Z904 u20 20) u22 22),(R (R Z904 u20 20) u22 22)⟩,⟨Z1853,(R (R Z5126 u78 78) u127 127),Z1853,Z1853⟩,⟨(R u128 Z2475 128),Z5673,(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨(R Z294 u78 78),Z3579,(R (R Z7356 u16 16) u92 92),(R Z294 u78 78)⟩,⟨Z1283,Z4600,Z1283,Z1283⟩,⟨Z1993,(R (R Z5227 u23 23) u87 87),Z1993,Z1993⟩,⟨(R u113 Z2616 113),Z5972,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3773,(R Z7741 u92 92),(R u65 Z440 65)⟩,⟨(R Z1409 u92 92),Z4891,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2095,(R Z5439 u22 22),Z2095,Z2095⟩,⟨(R Z2809 u23 23),Z6324,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z613,(R Z4064 u22 22),Z613,Z613⟩,⟨Z1599,Z5006,Z1599,Z1599⟩,⟨(R u107 Z2270 107),(R (R Z5553 u23 23) u87 87),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2992,(R Z6766 u16 16),Z2992,Z2992⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3067,(R Z6829 u92 92),(R u65 Z24 65)⟩,⟨(R u30 Z679 30),(R (R (R Z4135 u23 23) u78 78) u87 87),(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5042,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u109 Z2313 109),(R (R Z5577 u23 23) u87 87),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u84 Z177 84),Z3403,(R Z7185 u16 16),(R u84 Z177 84)⟩,⟨(R Z988 u87 87),(R (R Z4396 u23 23) u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1888,(R Z5151 u78 78),Z1888,Z1888⟩,⟨(R u113 Z2513 113),Z5747,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z347 u87 87),Z3651,(R Z7395 u16 16),(R Z347 u87 87)⟩,⟨(R u30 Z1314 30),(R Z4758 u78 78),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2044,Z5255,Z2044,Z2044⟩,⟨Z2671,Z6076,Z2671,Z2671⟩⟩,⟨⟨Z505,Z3830,Z505,Z505⟩,⟨(R u30 Z1468 30),Z4928,(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨Z2200,(R Z5500 u22 22),Z2200,Z2200⟩,⟨Z2853,(R Z6466 u88 88),Z2853,Z2853⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u109 Z3150 109),(R Z6891 u92 92),(R u1 Z41 1)⟩,⟨Z772,(R Z4176 u78 78),Z772,Z772⟩,⟨Z1770,(R Z5069 u78 78),Z1770,Z1770⟩,⟨(R u45 Z2330 45),Z5605,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3463,(R Z7255 u92 92),(R u1 Z206 1)⟩,⟨Z1078,(R Z4468 u127 127),Z1078,Z1078⟩,⟨Z1949,(R Z5172 u78 78),Z1949,Z1949⟩,⟨(R u49 Z2531 49),Z5789,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z372,Z3684,Z7586,Z372⟩,⟨(R (R Z1355 u92 92) u94 94),(R (R Z4812 u22 22) u127 127),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨Z2061,Z5279,Z2061,Z2061⟩,⟨(R u113 Z2720 113),Z6158,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u107 Z542 107),Z3874,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1516 u94 94),(R (R Z4967 u23 23) u87 87),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u43 Z2225 43),(R (R Z5521 u23 23) u87 87),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z2889 u88 88),(R Z6548 u92 92),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩⟩,⟨⟨⟨Z88,(R u128 Z3310 128),(R (R Z6972 u88 88) u92 92),Z88⟩,⟨(R Z825 u78 78),Z4240,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u107 Z1819 107),(R (R (R Z5112 u23 23) u78 78) u87 87),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5649 u127 127),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z258,Z3521,(R (R (R Z7333 u16 16) u88 88) u92 92),Z258⟩,⟨Z1221,Z4537,Z1221,Z1221⟩,⟨Z1979,(R Z5210 u22 22),Z1979,Z1979⟩,⟨(R u49 Z2579 49),Z5843,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z401,Z3756,(R Z7668 u88 88),Z401⟩,⟨Z1383,Z4839,Z1383,Z1383⟩,⟨Z2083,(R (R (R Z5422 u22 22) u23 23) u87 87),Z2083,Z2083⟩,⟨Z2776,(R Z6268 u16 16),Z2776,Z2776⟩⟩,⟨⟨(R Z588 u16 16),Z4004,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1575,Z4988,Z1575,Z1575⟩,⟨Z2242,(R (R Z5538 u23 23) u87 87),Z2242,Z2242⟩,⟨(R u62 Z2957 62),(R Z6719 u88 88),(R u62 Z2957 62),(R u62 Z2957 62)⟩⟩⟩,⟨⟨⟨Z139,Z3333,(R Z7064 u16 16),Z139⟩,⟨(R u84 Z920 84),(R (R Z4374 u23 23) u87 87),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1862,(R Z5130 u78 78),Z1862,Z1862⟩,⟨(R u128 Z2481 128),Z5687,(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨(R Z298 u78 78),Z3585,(R (R Z7360 u16 16) u92 92),(R Z298 u78 78)⟩,⟨Z1290,Z4632,Z1290,Z1290⟩,⟨Z2006,(R (R Z5231 u23 23) u87 87),Z2006,Z2006⟩,⟨Z2640,(R Z5992 u92 92),Z2640,Z2640⟩⟩,⟨⟨Z459,Z3795,(R Z7756 u92 92),Z459⟩,⟨Z1414,(R (R (R Z4907 u23 23) u78 78) u87 87),Z1414,Z1414⟩,⟨Z2099,(R Z5449 u22 22),Z2099,Z2099⟩,⟨Z2816,Z6340,Z2816,Z2816⟩⟩,⟨⟨(R Z617 u92 92),(R (R Z4068 u23 23) u87 87),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R (R Z1620 u87 87) u127 127),(R Z5011 u127 127),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u107 Z2274 107),(R (R (R Z5558 u23 23) u87 87) u127 127),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R Z2997 u126 126),(R Z6772 u16 16),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u43 Z3011 43),(R Z6777 u16 16),(R u1 Z8 1)⟩,⟨(R u45 Z628 45),Z4084,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1625,Z5016,Z1625,Z1625⟩,⟨(R u45 Z2299 45),(R (R Z5563 u23 23) u87 87),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z159,Z3357,(R Z7129 u92 92),Z159⟩,⟨Z926,(R (R Z4379 u23 23) u87 87),Z926,Z926⟩,⟨Z1873,(R (R Z5137 u78 78) u127 127),Z1873,Z1873⟩,⟨(R u49 Z2495 49),(R Z5701 u127 127),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z309,Z3608,(R Z7379 u16 16),Z309⟩,⟨Z1302,(R Z4692 u127 127),Z1302,Z1302⟩,⟨Z2018,Z5237,Z2018,Z2018⟩,⟨(R Z2654 u20 20),Z6008,(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨Z477,Z3813,Z7803,Z477⟩,⟨Z1423,(R Z4912 u78 78),Z1423,Z1423⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5459 u22 22),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R (R Z2837 u87 87) u127 127),Z6392,(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3078 u64 64),(R Z6842 u92 92),(R u65 Z29 65)⟩,⟨Z741,(R Z4144 u78 78),Z741,Z741⟩,⟨Z1742,(R (R Z5058 u22 22) u78 78),Z1742,Z1742⟩,⟨(R u109 Z2319 109),(R (R (R Z5585 u23 23) u87 87) u127 127),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z182,Z3432,Z7200,Z182⟩,⟨(R (R (R u84 Z1036 84) u88 88) u92 92),(R (R Z4409 u23 23) u87 87),(R (R (R u84 Z1036 84) u88 88) u92 92),(R (R (R u84 Z1036 84) u88 88) u92 92)⟩,⟨(R u45 Z1904 45),(R Z5157 u78 78),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2518 113),Z5758,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z352 u87 87),Z3660,(R Z7447 u92 92),(R Z352 u87 87)⟩,⟨Z1321,(R (R Z4770 u23 23) u87 87),Z1321,Z1321⟩,⟨Z2050,Z5261,Z2050,Z2050⟩,⟨Z2681,(R Z6108 u16 16),Z2681,Z2681⟩⟩,⟨⟨(R Z511 u78 78),Z3837,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1481,(R (R (R Z4952 u22 22) u23 23) u87 87),Z1481,Z1481⟩,⟨Z2205,(R (R Z5509 u23 23) u87 87),Z2205,Z2205⟩,⟨(R Z2866 u64 64),(R Z6476 u88 88),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u62 (R u30 Z3176 30) 62),(R Z6918 u16 16),(R u65 Z62 65)⟩,⟨Z808,(R (R Z4199 u23 23) u87 87),Z808,Z808⟩,⟨Z1778,(R (R (R Z5101 u22 22) u78 78) u127 127),Z1778,Z1778⟩,⟨(R u62 (R u45 Z2335 45) 62),Z5611,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨(R u65 Z225 65),Z3489,Z7285,(R u65 Z225 65)⟩,⟨(R Z1094 u87 87),Z4480,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1962,(R Z5179 u78 78),Z1962,Z1962⟩,⟨(R u113 Z2552 113),Z5798,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z380,Z3710,(R Z7637 u88 88),Z380⟩,⟨Z1361,(R (R Z4819 u23 23) u87 87),Z1361,Z1361⟩,⟨Z2066,Z5292,Z2066,Z2066⟩,⟨(R u62 Z2736 62),(R Z6188 u88 88),(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨(R u107 Z554 107),Z3881,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u62 (R u30 Z1523 30) 62),(R (R Z4972 u23 23) u87 87),(R u62 (R u30 Z1523 30) 62),(R u62 (R u30 Z1523 30) 62)⟩,⟨(R u107 Z2230 107),(R (R Z5526 u23 23) u87 87),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2916,Z6640,Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u128 (R Z3315 u127 127) 128),Z7010,(R u1 Z101 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4324 u22 22),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1838,(R Z5118 u78 78),Z1838,Z1838⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z5662 u127 127),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R Z272 u22 22),Z3550,(R (R Z7339 u16 16) u88 88),(R Z272 u22 22)⟩,⟨Z1254,(R Z4552 u127 127),Z1254,Z1254⟩,⟨Z1986,(R Z5219 u22 22),Z1986,Z1986⟩,⟨(R u113 Z2602 113),(R Z5867 u127 127),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z406,Z3762,(R Z7678 u88 88),Z406⟩,⟨Z1399,(R Z4867 u127 127),Z1399,Z1399⟩,⟨Z2088,(R (R (R Z5427 u22 22) u23 23) u87 87),Z2088,Z2088⟩,⟨(R Z2786 u126 126),(R Z6285 u16 16),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z593,Z4036,Z593,Z593⟩,⟨Z1584,Z4997,Z1584,Z1584⟩,⟨(R u43 Z2247 43),(R (R Z5544 u23 23) u87 87),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u62 Z2965 62),(R Z6738 u92 92),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u107 Z3033 107),(R Z6808 u92 92),(R u1 Z14 1)⟩,⟨(R u109 Z657 109),Z4104,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u30 Z1636 30),Z5021,(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u45 Z2306 45),(R (R Z5568 u23 23) u87 87),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R Z166 u20 20),Z3378,Z7160,(R Z166 u20 20)⟩,⟨(R (R Z957 u20 20) u23 23),(R (R Z4383 u23 23) u87 87),(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨Z1877,(R Z5143 u78 78),Z1877,Z1877⟩,⟨(R u113 Z2506 113),Z5729,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z328,Z3614,(R Z7385 u16 16),Z328⟩,⟨Z1307,(R Z4733 u78 78),Z1307,Z1307⟩,⟨Z2026,Z5242,Z2026,Z2026⟩,⟨(R u84 Z2663 84),Z6024,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨Z485,Z3820,Z7833,Z485⟩,⟨Z1432,(R Z4916 u78 78),Z1432,Z1432⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5472 u22 22) u127 127),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2841,Z6428,Z2841,Z2841⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u128 Z3089 128),Z6863,(R u65 Z34 65)⟩,⟨(R Z749 u16 16),(R Z4152 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1746,(R Z5062 u78 78),Z1746,Z1746⟩,⟨(R u109 Z2323 109),Z5593,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u84 Z186 84),Z3439,(R Z7227 u88 88),(R u84 Z186 84)⟩,⟨(R (R (R u84 Z1041 84) u88 88) u92 92),(R (R (R Z4420 u23 23) u87 87) u127 127),(R (R (R u84 Z1041 84) u88 88) u92 92),(R (R (R u84 Z1041 84) u88 88) u92 92)⟩,⟨(R u109 Z1924 109),(R Z5162 u78 78),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2523 49),Z5768,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z357,Z3672,Z7465,Z357⟩,⟨(R u30 Z1325 30),(R Z4783 u127 127),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2054,Z5265,Z2054,Z2054⟩,⟨(R u49 Z2694 49),(R Z6132 u92 92),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u43 Z521 43),Z3859,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1506,(R Z4958 u22 22),Z1506,Z1506⟩,⟨(R u43 Z2214 43),(R (R Z5513 u23 23) u87 87),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u128 Z2871 128),(R Z6488 u88 88),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3234 u64 64),(R (R Z6922 u16 16) u92 92),(R u65 Z66 65)⟩,⟨Z812,Z4208,Z812,Z812⟩,⟨Z1782,(R (R (R Z5105 u23 23) u78 78) u87 87),Z1782,Z1782⟩,⟨(R u62 (R u45 Z2339 45) 62),Z5619,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨(R u65 Z232 65),Z3496,(R Z7305 u16 16),(R u65 Z232 65)⟩,⟨Z1140,Z4500,Z1140,Z1140⟩,⟨Z1967,(R Z5184 u78 78),Z1967,Z1967⟩,⟨(R u113 Z2556 113),(R Z5815 u127 127),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z386,Z3716,(R (R Z7648 u88 88) u92 92),Z386⟩,⟨Z1366,(R (R (R Z4825 u23 23) u87 87) u127 127),Z1366,Z1366⟩,⟨Z2076,Z5304,Z2076,Z2076⟩,⟨(R u62 Z2751 62),Z6220,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z559,Z3885,Z559,Z559⟩,⟨(R u30 Z1531 30),(R (R Z4976 u23 23) u87 87),(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u107 Z2235 107),(R (R (R Z5531 u23 23) u87 87) u127 127),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u113 Z2930 113),Z6676,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3320,(R (R Z7056 u16 16) u88 88),(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4357 u22 22),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1847,(R Z5122 u78 78),Z1847,Z1847⟩,⟨(R (R Z2458 u16 16) u64 64),Z5669,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z285,Z3557,(R Z7347 u16 16),Z285⟩,⟨Z1278,Z4576,Z1278,Z1278⟩,⟨Z1990,(R (R Z5224 u23 23) u87 87),Z1990,Z1990⟩,⟨(R u113 Z2612 113),Z5960,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z429,Z3767,(R Z7695 u92 92),Z429⟩,⟨Z1404,Z4876,Z1404,Z1404⟩,⟨Z2092,(R Z5435 u22 22),Z2092,Z2092⟩,⟨Z2795,Z6306,Z2795,Z2795⟩⟩,⟨⟨Z606,Z4056,Z606,Z606⟩,⟨(R Z1593 u23 23),Z5002,(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨(R u43 Z2251 43),(R (R Z5548 u23 23) u87 87),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2986,Z6761,Z2986,Z2986⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3047 u127 127),(R Z6822 u88 88),(R u65 Z21 65)⟩,⟨(R u109 Z664 109),(R (R Z4132 u22 22) u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1678,(R Z5028 u127 127),Z1678,Z1678⟩,⟨(R u45 Z2310 45),(R (R Z5573 u23 23) u87 87),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z174,Z3395,(R (R Z7178 u16 16) u92 92),Z174⟩,⟨(R u84 Z971 84),(R (R Z4390 u23 23) u87 87),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1885,(R Z5148 u78 78),Z1885,Z1885⟩,⟨(R u113 Z2510 113),(R Z5737 u127 127),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z335,Z3639,(R Z7390 u16 16),Z335⟩,⟨Z1311,(R (R (R Z4754 u23 23) u78 78) u87 87),Z1311,Z1311⟩,⟨Z2038,Z5247,Z2038,Z2038⟩,⟨Z2668,Z6048,Z2668,Z2668⟩⟩,⟨⟨Z499,Z3827,Z7838,Z499⟩,⟨(R Z1439 u20 20),(R Z4922 u22 22),(R Z1439 u20 20),(R Z1439 u20 20)⟩,⟨Z2177,(R (R Z5487 u22 22) u127 127),Z2177,Z2177⟩,⟨Z2847,(R Z6452 u88 88),Z2847,Z2847⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u62 (R u45 Z3108 45) 62),Z6872,(R u1 Z38 1)⟩,⟨Z753,(R Z4166 u78 78),Z753,Z753⟩,⟨Z1756,(R Z5066 u78 78),Z1756,Z1756⟩,⟨(R u109 Z2327 109),Z5598,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3458,Z7240,(R u1 Z195 1)⟩,⟨(R (R Z1065 u22 22) u23 23),Z4440,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨(R u109 Z1936 109),(R Z5167 u78 78),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u49 Z2528 49),(R Z5773 u127 127),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z365,Z3680,(R Z7528 u92 92),Z365⟩,⟨Z1343,(R Z4804 u22 22),Z1343,Z1343⟩,⟨Z2058,Z5271,Z2058,Z2058⟩,⟨(R u113 Z2714 113),Z6148,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u43 Z530 43),Z3866,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R Z1513 u94 94),(R Z4963 u22 22),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u43 Z2222 43),(R (R Z5517 u23 23) u87 87),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2878,(R Z6544 u92 92),Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u128 Z3307 128),(R Z6929 u16 16),(R u65 Z70 65)⟩,⟨Z822,Z4220,Z822,Z822⟩,⟨Z1807,(R (R (R Z5109 u23 23) u78 78) u87 87),Z1807,Z1807⟩,⟨(R (R Z2381 u78 78) u126 126),Z5640,(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩⟩,⟨⟨Z244,Z3506,(R Z7326 u16 16),Z244⟩,⟨(R (R Z1145 u88 88) u94 94),Z4529,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z1973,(R (R Z5191 u78 78) u127 127),Z1973,Z1973⟩,⟨Z2575,(R Z5831 u127 127),Z2575,Z2575⟩⟩,⟨⟨Z394,Z3733,(R Z7662 u88 88),Z394⟩,⟨Z1371,Z4835,Z1371,Z1371⟩,⟨Z2080,(R (R (R Z5419 u22 22) u23 23) u87 87),Z2080,Z2080⟩,⟨Z2770,(R Z6252 u16 16),Z2770,Z2770⟩⟩,⟨⟨Z581,Z3976,Z581,Z581⟩,⟨(R u30 (R Z1540 u22 22) 30),Z4981,(R u30 (R Z1540 u22 22) 30),(R u30 (R Z1540 u22 22) 30)⟩,⟨(R u107 Z2239 107),(R (R Z5535 u23 23) u87 87),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2946,Z6696,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3325,(R Z7061 u16 16),(R u65 Z127 65)⟩,⟨(R (R Z905 u20 20) u22 22),(R (R Z4371 u23 23) u87 87),(R (R Z905 u20 20) u22 22),(R (R Z905 u20 20) u22 22)⟩,⟨Z1856,(R Z5127 u78 78),Z1856,Z1856⟩,⟨(R u128 Z2477 128),Z5674,(R u128 Z2477 128),(R u128 Z2477 128)⟩⟩,⟨⟨(R Z295 u78 78),Z3581,(R (R Z7357 u16 16) u92 92),(R Z295 u78 78)⟩,⟨Z1284,Z4608,Z1284,Z1284⟩,⟨Z1994,(R (R Z5228 u23 23) u87 87),Z1994,Z1994⟩,⟨(R u113 Z2617 113),Z5976,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3774,(R Z7742 u92 92),(R u65 Z446 65)⟩,⟨(R Z1410 u92 92),(R Z4897 u127 127),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2096,(R Z5440 u22 22),Z2096,Z2096⟩,⟨(R Z2810 u23 23),Z6328,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R Z614 u92 92),(R (R Z4065 u23 23) u87 87),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1601,Z5007,Z1601,Z1601⟩,⟨(R u107 Z2271 107),(R (R Z5554 u23 23) u87 87),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z2993 u126 126),(R (R Z6767 u16 16) u88 88),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3073 u64 64),Z6833,(R u65 Z25 65)⟩,⟨(R u30 Z688 30),(R (R (R Z4136 u23 23) u78 78) u87 87),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5044,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 Z2314 109),(R (R Z5578 u23 23) u87 87),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z178,Z3412,(R Z7186 u16 16),Z178⟩,⟨(R u84 Z1018 84),(R (R Z4400 u23 23) u87 87),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1889,(R Z5152 u78 78),Z1889,Z1889⟩,⟨(R u113 Z2514 113),(R Z5749 u127 127),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z348,Z3652,(R Z7428 u88 88),Z348⟩,⟨Z1317,(R Z4759 u78 78),Z1317,Z1317⟩,⟨Z2046,(R Z5257 u127 127),Z2046,Z2046⟩,⟨(R u84 Z2672 84),Z6080,(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨(R Z506 u78 78),Z3831,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u30 Z1471 30),Z4931,(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨Z2201,(R (R Z5502 u22 22) u127 127),Z2201,Z2201⟩,⟨Z2856,(R Z6468 u88 88),Z2856,Z2856⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u109 Z3151 109),Z6895,(R u1 Z42 1)⟩,⟨Z773,(R (R Z4186 u78 78) u127 127),Z773,Z773⟩,⟨Z1772,(R Z5070 u78 78),Z1772,Z1772⟩,⟨(R u45 Z2331 45),(R Z5607 u127 127),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u1 Z207 1),Z3464,Z7276,(R u1 Z207 1)⟩,⟨Z1088,Z4472,Z1088,Z1088⟩,⟨Z1950,(R Z5173 u78 78),Z1950,Z1950⟩,⟨(R u49 Z2532 49),Z5792,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z375 u16 16),Z3686,(R Z7591 u92 92),(R Z375 u16 16)⟩,⟨(R (R Z1356 u92 92) u94 94),(R (R Z4813 u23 23) u87 87),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨Z2062,Z5280,Z2062,Z2062⟩,⟨(R u113 Z2725 113),Z6160,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u107 Z545 107),Z3875,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1517 u94 94),(R (R Z4968 u23 23) u87 87),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2226 107),(R (R Z5522 u23 23) u87 87),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2893,(R Z6549 u92 92),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u128 (R (R Z3311 u126 126) u127 127) 128),(R Z6974 u88 88),(R u1 Z89 1)⟩,⟨(R Z826 u78 78),(R Z4252 u127 127),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u107 Z1827 107),(R (R (R (R Z5114 u23 23) u78 78) u87 87) u127 127),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z5651 u127 127),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z262,Z3524,(R (R Z7335 u16 16) u88 88),Z262⟩,⟨(R (R (R Z1222 u20 20) u22 22) u23 23),Z4539,(R (R (R Z1222 u20 20) u22 22) u23 23),(R (R (R Z1222 u20 20) u22 22) u23 23)⟩,⟨Z1981,(R Z5211 u22 22),Z1981,Z1981⟩,⟨(R u49 Z2587 49),(R Z5846 u127 127),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z402 u88 88),Z3758,(R Z7673 u88 88),(R Z402 u88 88)⟩,⟨Z1384,Z4844,Z1384,Z1384⟩,⟨Z2084,(R (R (R Z5423 u22 22) u23 23) u87 87),Z2084,Z2084⟩,⟨Z2779,(R Z6276 u16 16),Z2779,Z2779⟩⟩,⟨⟨Z589,Z4005,Z589,Z589⟩,⟨Z1576,(R Z4990 u127 127),Z1576,Z1576⟩,⟨(R u43 Z2243 43),(R (R Z5539 u23 23) u87 87),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u62 Z2958 62),(R Z6721 u92 92),(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩⟩,⟨⟨⟨Z141,Z3337,(R Z7065 u16 16),Z141⟩,⟨(R u84 Z921 84),(R (R Z4375 u23 23) u87 87),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1863,(R Z5131 u78 78),Z1863,Z1863⟩,⟨Z2483,Z5693,Z2483,Z2483⟩⟩,⟨⟨(R Z299 u78 78),Z3598,(R Z7371 u16 16),(R Z299 u78 78)⟩,⟨Z1292,Z4636,Z1292,Z1292⟩,⟨Z2009,(R (R Z5232 u23 23) u87 87),Z2009,Z2009⟩,⟨Z2645,Z6000,Z2645,Z2645⟩⟩,⟨⟨Z466,Z3799,(R Z7759 u92 92),Z466⟩,⟨Z1416,(R Z4908 u78 78),Z1416,Z1416⟩,⟨Z2100,(R Z5450 u22 22),Z2100,Z2100⟩,⟨Z2819,(R Z6356 u88 88),Z2819,Z2819⟩⟩,⟨⟨Z618,Z4072,Z618,Z618⟩,⟨(R Z1621 u127 127),Z5012,(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u107 Z2275 107),(R (R Z5559 u23 23) u87 87),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R Z2998 u126 126),(R Z6773 u16 16),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41266 ok41266)
