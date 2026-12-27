import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s22859 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 107214598209590) (lf 155653) (lf 155653)) (node (lf 1417261) (lf 1080969471202000960) (lf 1417261) (lf 1417261)) (node (lf 131405666967695) (lf 1062939679261065252) (lf 131405666967695) (lf 131405666967695)) (lf 13872496543863466164312)) (node (node (lf 900812293645844612) (lf 837753098675372056) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 34638441930803) (lf 936823494652854280) (lf 34638441930803) (lf 34638441930803)) (node (lf 1007691) (lf 1099008059235991600) (lf 1007691) (lf 1007691)) (lf 3440927)) (node (node (lf 10671546515) (lf 92367030583336) (lf 10671546515) (lf 10671546515)) (node (lf 106115557187757) (lf 103358119936012) (lf 106115557187757) (lf 106115557187757)) (lf 7449927719) (lf 3490127)) (node (node (lf 95119098552453) (lf 12885590080) (lf 95119098552453) (lf 95119098552453)) (node (lf 1614019) (lf 936839992696242214) (lf 1614019) (lf 1614019)) (lf 140203907735783) (lf 837753097467224088))) (node (node (node (lf 1335435) (lf 109964249989192) (lf 1335435) (lf 1335435)) (node (lf 59926672416781) (lf 8053850196) (lf 59926672416781) (lf 59926672416781)) (node (lf 62128917192781) (lf 8707709970787567370278) (lf 62128917192781) (lf 62128917192781)) (lf 208914994790460)) (node (node (lf 2080497675) (lf 756691605259616286) (lf 2080497675) (lf 2080497675)) (node (lf 7010591510958326464662) (lf 1153051256106614792) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 876647) (lf 9003056044246666379320) (lf 876647) (lf 876647)) (lf 3195179)) (node (node (lf 101715094446217) (lf 819749696624312364) (lf 101715094446217) (lf 101715094446217)) (node (lf 11732417495893935570974) (lf 1062957271447273484) (lf 11732417495893935570974) (lf 11732417495893935570974)) (lf 108807751456828358694338600) (lf 3539297)) (node (node (lf 100616656707719) (lf 983116) (lf 100616656707719) (lf 100616656707719)) (node (lf 6912860231) (lf 129753110380592) (lf 6912860231) (lf 6912860231)) (lf 13577312605488510992464) (lf 107212987695134))) (node (node (node (lf 13221568645) (lf 6346391613663047041048) (lf 13221568645) (lf 13221568645)) (node (lf 12819193999) (lf 1098953083653816328) (lf 12819193999) (lf 12819193999)) (node (lf 12544308436063486623812) (lf 8707709972986590625834) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 17248944320)) (node (node (lf 5436219405) (lf 131951999451166) (lf 5436219405) (lf 5436219405)) (node (lf 11511056563710617518104) (lf 91270202834956) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1925283) (lf 9003074060844199149628) (lf 1925283) (lf 1925283)) (lf 3359035)) (node (node (lf 1548437) (lf 94564443062316) (lf 1548437) (lf 1548437)) (node (lf 17114325179) (lf 1153011674090078222) (lf 17114325179) (lf 17114325179)) (lf 15906726059) (lf 3285391)) (node (node (lf 31339370061861) (lf 17046683768) (lf 31339370061861) (lf 31339370061861)) (node (lf 114912455614601) (lf 1062953976402378814) (lf 114912455614601) (lf 114912455614601)) (lf 1990771) (lf 12214255651))) (node (node (node (lf 11208417415) (lf 102264782405656) (lf 11208417415) (lf 11208417415)) (node (lf 11216124835161333661736) (lf 855771899257929736) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1630359) (lf 882808885621522480) (lf 1630359) (lf 1630359)) (lf 3326221)) (node (node (lf 46730922074117) (lf 11274911784) (lf 46730922074117) (lf 46730922074117)) (node (lf 94905178124558541550665754) (lf 936838887815544844) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15906709733) (lf 1153052362060709992) (lf 15906709733) (lf 15906709733)) (lf 3547567)) (node (node (lf 12953329817) (lf 12214599734) (lf 12953329817) (lf 12953329817)) (node (lf 106115691421881) (lf 846758097833033748) (lf 106115691421881) (lf 106115691421881)) (lf 131957302001836) (lf 3219847)) (node (node (lf 1044936279962468516) (lf 1144014369366933558) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 59928551710789) (lf 747687701318516772) (lf 59928551710789) (lf 59928551710789)) (lf 16443654372) (lf 1335380)))) (node (node (node (node (lf 155659) (lf 1144021519950659638) (lf 155659) (lf 155659)) (node (lf 59926672416811) (lf 927851479636213832) (lf 59926672416811) (lf 59926672416811)) (node (lf 130855776862350) (lf 8707691955289546227748) (lf 130855776862350) (lf 130855776862350)) (lf 13872496543862660726840)) (node (node (lf 1006739467) (lf 900803493458673688) (lf 1006739467) (lf 1006739467)) (node (lf 34638307680295) (lf 7674674271766769500168) (lf 34638307680295) (lf 34638307680295)) (node (lf 794719) (lf 140753863868464) (lf 794719) (lf 794719)) (lf 3178789)) (node (node (lf 1253401) (lf 109962706092076) (lf 1253401) (lf 1253401)) (node (lf 105565801365676) (lf 129749620228108) (lf 105565801365676) (lf 105565801365676)) (lf 15638257831) (lf 3490133)) (node (node (lf 1026915284316102818) (lf 139650862661696) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 46734143692805) (lf 1098969579281874982) (lf 46734143692805) (lf 46734143692805)) (lf 16175194319) (lf 107212584943640))) (node (node (node (lf 7158066364012550996100) (lf 131954482479180) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59927477723149) (lf 936823495659749384) (lf 59927477723149) (lf 59927477723149)) (node (lf 6510223433) (lf 801734195516145706) (lf 6510223433) (lf 6510223433)) (lf 14093884496544902398014)) (node (node (lf 13892706443) (lf 774706002963824670) (lf 13892706443) (lf 13892706443)) (node (lf 9076653868811560468630) (lf 738668406630367244) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 876611) (lf 1153055657374416952) (lf 876611) (lf 876611)) (lf 3178801)) (node (node (lf 6789122479188201341064) (lf 7600896322462261133356) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106115691405471) (lf 140753058463756) (lf 106115691405471) (lf 106115691405471)) (lf 128108474212521) (lf 3309923)) (node (node (lf 127005875298439) (lf 131955220676686) (lf 127005875298439) (lf 127005875298439)) (node (lf 15503794375) (lf 140749435043890) (lf 15503794375) (lf 15503794375)) (lf 141303419363565) (lf 107213658980392))) (node (node (node (lf 882795696851320965) (lf 9371657641756916432920) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 16040583335) (lf 6936615357632695353352) (lf 16040583335) (lf 16040583335)) (node (lf 974937) (lf 8707800044979138199594) (lf 974937) (lf 974937)) (lf 3227907)) (node (node (lf 1225023082331226120) (lf 819742001653530654) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 101717107875993) (lf 103364830920716) (lf 101717107875993) (lf 101717107875993)) (node (lf 8929278100447367282850) (lf 8560226103384309628990) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3244349)) (node (node (lf 10551960982613777399830) (lf 1080958476085788716) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 140200551833759) (lf 936826793187737614) (lf 140200551833759) (lf 140200551833759)) (lf 7315742765) (lf 3457393)) (node (node (lf 57727112224777) (lf 837769594302578742) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595131529) (lf 1044949473497514064) (lf 128106595131529) (lf 128106595131529)) (lf 16443662515) (lf 12482723875))) (node (node (node (lf 1677795333) (lf 113259898847256) (lf 1677795333) (lf 1677795333)) (node (lf 11289920813158002606098) (lf 1062937482117349384) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 5973385289) (lf 1098981670956531760) (lf 5973385289) (lf 5973385289)) (lf 3178773)) (node (node (lf 10268876947) (lf 11275272232) (lf 10268876947) (lf 10268876947)) (node (lf 103916399648939) (lf 91262686642188) (lf 103916399648939) (lf 103916399648939)) (lf 16443613413) (lf 3260741)) (node (node (lf 352291) (lf 105565599039546) (lf 352291) (lf 352291)) (node (lf 141300197744801) (lf 1153024868632461332) (lf 141300197744801) (lf 141300197744801)) (lf 69826572574823) (lf 3441021)) (node (node (lf 1400875) (lf 900822185156345914) (lf 1400875) (lf 1400875)) (node (lf 59928820162573) (lf 6567806592340562624548) (lf 59928820162573) (lf 59928820162573)) (lf 8523817079) (lf 1335392)))) (node (node (node (node (lf 1138821) (lf 107215269232704) (lf 1138821) (lf 1138821)) (node (lf 33538124898317) (lf 1080977167783411788) (lf 33538124898317) (lf 33538124898317)) (node (lf 5436465229) (lf 8707718976887310499876) (lf 5436465229) (lf 5436465229)) (lf 1007723)) (node (node (lf 2885804043) (lf 83570937397272) (lf 2885804043) (lf 2885804043)) (node (lf 93696104703966975552176150) (lf 7674701293364533772296) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1585320401457315920) (lf 1153055656971763762) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3309861)) (node (node (lf 10330428896601853558792) (lf 11543511084) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 69823350956091) (lf 846777889042399244) (lf 69823350956091) (lf 69823350956091)) (lf 1908841) (lf 3391835)) (node (node (lf 1368103) (lf 13422559304) (lf 1368103) (lf 1368103)) (node (lf 97926681115941660810297348) (lf 936842191719497770) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 17114718415) (lf 774706001822973982))) (node (node (node (lf 4630585349) (lf 131954482479188) (lf 4630585349) (lf 4630585349)) (node (lf 130304812884133) (lf 140753863868499) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027440328) (lf 882798990016774186) (lf 14027440328) (lf 14027440328)) (lf 140754603131070)) (node (node (lf 1006739465) (lf 100066161770526) (lf 1006739465) (lf 1006739465)) (node (lf 66524816023607) (lf 936826793187459084) (lf 66524816023607) (lf 66524816023607)) (node (lf 1990885) (lf 1153029269363392572) (lf 1990885) (lf 1990885)) (lf 3195187)) (node (node (lf 7969822190145161560200) (lf 837764096744439852) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 140200686117047) (lf 140753863868428) (lf 140200686117047) (lf 140200686117047)) (lf 1049465172316979368) (lf 3228009)) (node (node (lf 31338833174565) (lf 16107044948) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535120437257) (lf 1062950677867495480) (lf 44535120437257) (lf 44535120437257)) (lf 141303419347177) (lf 13087637548))) (node (node (node (lf 4764803079) (lf 6715389545532692463640) (lf 4764803079) (lf 4764803079)) (node (lf 130854635782286) (lf 7674512142180183867400) (lf 130854635782286) (lf 130854635782286)) (node (lf 974919) (lf 882806686598234160) (lf 974919) (lf 974919)) (lf 3326211)) (node (node (lf 1812111379) (lf 9371810767442782191646) (lf 1812111379) (lf 1812111379)) (node (lf 101717040758936) (lf 127554087092236) (lf 101717040758936) (lf 101717040758936)) (node (lf 7047258181) (lf 9002947964452679057476) (lf 7047258181) (lf 7047258181)) (lf 3277119)) (node (node (lf 105014166282383) (lf 1080958476622889004) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738356260921) (lf 7674692289463813898254) (lf 35738356260921) (lf 35738356260921)) (lf 7315693645) (lf 3252619)) (node (node (lf 128104447402149) (lf 9371810780636921724982) (lf 128104447402149) (lf 128104447402149)) (node (lf 8560226109437932765320) (lf 140751448309840) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 7852679253) (lf 12885426211))) (node (node (node (lf 40134926082057) (lf 10201530392) (lf 40134926082057) (lf 40134926082057)) (node (lf 133602945163411) (lf 6789140484234552836104) (lf 133602945163411) (lf 133602945163411)) (node (lf 8120967257) (lf 140750239547440) (lf 8120967257) (lf 8120967257)) (lf 3375385)) (node (node (lf 2080579607) (lf 837761896110571560) (lf 2080579607) (lf 2080579607)) (node (lf 104466222637226) (lf 828755793682972684) (lf 104466222637226) (lf 104466222637226)) (lf 16443547813) (lf 3293511)) (node (node (lf 1400995) (lf 12482936890) (lf 1400995) (lf 1400995)) (node (lf 141300197695649) (lf 828752502127525924) (lf 141300197695649) (lf 141300197695649)) (lf 69826438291535) (lf 3383707)) (node (node (lf 90068884532266470469812234) (lf 102261024522298) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12249124497688531337228) (lf 8707628904894762926116) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 8523800679) (lf 983075)))) (node (node (node (node (lf 1138823) (lf 1144019866924613667) (lf 1138823) (lf 1138823)) (node (lf 26941055082509) (lf 113256140800078) (lf 26941055082509) (lf 26941055082509)) (node (lf 6510223439) (lf 846767993437683750) (lf 6510223439) (lf 6510223439)) (lf 7852630077)) (node (node (lf 5167489029) (lf 83570937561112) (lf 5167489029) (lf 5167489029)) (node (lf 101717107957911) (lf 8781587002582412951560) (lf 101717107957911) (lf 101717107957911)) (node (lf 1585320401457315920) (lf 1153024871048380472) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3227943)) (node (node (lf 10330573028832560971784) (lf 6863008545114027376684) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 34638576148511) (lf 936852081955274764) (lf 34638576148511) (lf 34638576148511)) (lf 66527500509225) (lf 3440993)) (node (node (lf 88859811120682653817520134) (lf 13825065036) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1026930679425286276) (lf 103364830920752) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 62129856946225) (lf 13087522846))) (node (node (node (lf 4630683653) (lf 13087211616) (lf 4630683653) (lf 4630683653)) (node (lf 129754989961380) (lf 74770012012552) (lf 129754989961380) (lf 129754989961380)) (node (lf 696403) (lf 140748897255466) (lf 696403) (lf 696403)) (lf 141304358904001)) (node (node (lf 5435940873) (lf 10603823134) (lf 5435940873) (lf 5435940873)) (node (lf 35737953443865) (lf 81367081844748) (lf 35737953443865) (lf 35737953443865)) (node (lf 1990887) (lf 1153035866433257532) (lf 1990887) (lf 1990887)) (lf 3424567)) (node (node (lf 10404224882845061103626) (lf 900814489111822380) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12819325111) (lf 1098966279539032078) (lf 12819325111) (lf 12819325111)) (lf 7315742763) (lf 3342701)) (node (node (lf 26940786663433) (lf 983136) (lf 26940786663433) (lf 26940786663433)) (node (lf 99135754527527676485877768) (lf 936852087324147772) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1153054011731837160) (lf 94564442988588))) (node (node (node (lf 9597689991) (lf 774702705234247704) (lf 9597689991) (lf 9597689991)) (node (lf 7583703085) (lf 87970057420808) (lf 7583703085) (lf 7583703085)) (node (lf 1777863) (lf 1071957873766367280) (lf 1777863) (lf 1777863)) (lf 3547567)) (node (node (lf 12013707411) (lf 94569274638376) (lf 12013707411) (lf 12013707411)) (node (lf 34638710399019) (lf 17181179916) (lf 34638710399019) (lf 34638710399019)) (node (lf 7315693605) (lf 8707908152260916215888) (lf 7315693605) (lf 7315693605)) (lf 3408193)) (node (node (lf 104464276177038) (lf 109963377180726) (lf 104464276177038) (lf 104464276177038)) (node (lf 1441187619047702584) (lf 1153055654555844622) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 131957302051044) (lf 3449251)) (node (node (lf 128105521160357) (lf 1080963973644025910) (lf 128105521160357) (lf 128105521160357)) (node (lf 7181279307) (lf 1071986464424575084) (lf 7181279307) (lf 7181279307)) (lf 7852564565) (lf 1597516))) (node (node (node (lf 110512261111941) (lf 819738700702728216) (lf 110512261111941) (lf 110512261111941)) (node (lf 1089971177395601554) (lf 765686706665242632) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8120901657) (lf 140751447654448) (lf 8120901657) (lf 8120901657)) (lf 3522841)) (node (node (lf 3691241495) (lf 1080956277062467624) (lf 3691241495) (lf 3691241495)) (node (lf 4362575931) (lf 1062942977795899404) (lf 4362575931) (lf 4362575931)) (lf 7449944167) (lf 3391821)) (node (node (lf 10773348923201055662114) (lf 139650460008506) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1153027620231119008) (lf 140748495519780) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 13503584177088541540430) (lf 3539327)) (node (node (lf 129205167038635) (lf 1144016568389992506) (lf 129205167038635) (lf 129205167038635)) (node (lf 100948774286038799349235726) (lf 846766893926055972) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 17114783975) (lf 17046986878))))) (node (node (node (node (node (lf 90119) (lf 107214598307894) (lf 90119) (lf 90119)) (node (lf 26941055131685) (lf 1144019866924712000) (lf 26941055131685) (lf 26941055131685)) (node (lf 130855844044998) (lf 140748494602276) (lf 130855844044998) (lf 130855844044998)) (lf 13872496543863466164280)) (node (node (lf 900812294652502150) (lf 7600896311467144855576) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 31339772796967) (lf 1062924286098276360) (lf 31339772796967) (lf 31339772796967)) (node (lf 614427) (lf 140753326932016) (lf 614427) (lf 614427)) (lf 3473695)) (node (node (lf 12282159251) (lf 100067101294636) (lf 12282159251) (lf 12282159251)) (node (lf 12953559227) (lf 107756703318028) (lf 12953559227) (lf 12953559227)) (lf 7986798631) (lf 3375445)) (node (node (lf 125905692598437) (lf 12885688384) (lf 125905692598437) (lf 125905692598437)) (node (lf 1630403) (lf 1044926383753330726) (lf 1630403) (lf 1630403)) (lf 16175194343) (lf 837753098071392280))) (node (node (node (lf 1597579) (lf 1144024269602144328) (lf 1597579) (lf 1597579)) (node (lf 33538124849165) (lf 139646433230932) (lf 33538124849165) (lf 33538124849165)) (node (lf 6510223437) (lf 1153024869840420902) (lf 6510223437) (lf 6510223437)) (lf 2089087)) (node (node (lf 2080497671) (lf 94568603549726) (lf 2080497671) (lf 2080497671)) (node (lf 9076653869361651925158) (lf 1153052355618258952) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 942183) (lf 9003074058645175894072) (lf 942183) (lf 942183)) (lf 3244331)) (node (node (lf 119309428007061) (lf 8855256905078282829868) (lf 119309428007061) (lf 119309428007061)) (node (lf 11732696719620923932726) (lf 140750642249740) (lf 11732696719620923932726) (lf 11732696719620923932726)) (lf 128108608430249) (lf 3162467)) (node (node (lf 127005875314855) (lf 17046683724) (lf 127005875314855) (lf 127005875314855)) (node (lf 5302181895) (lf 130852622024752) (lf 5302181895) (lf 5302181895)) (lf 13577312605488510795824) (lf 1080971123556745246))) (node (node (node (lf 11074183301) (lf 86871619387416) (lf 11074183301) (lf 11074183301)) (node (lf 16040583339) (lf 140746615259144) (lf 16040583339) (lf 16040583339)) (node (lf 12544182333624451366932) (lf 1153024870108856362) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3162371)) (node (node (lf 5436219401) (lf 10604183582) (lf 5436219401) (lf 5436219401)) (node (lf 11511308769138242404392) (lf 93469226123276) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1990851) (lf 1153051259596275772) (lf 1990851) (lf 1990851)) (lf 3391803)) (node (node (lf 12617777300) (lf 927836087681400876) (lf 12617777300) (lf 12617777300)) (node (lf 140200551866527) (lf 1153012773601722382) (lf 140200551866527) (lf 140200551866527)) (lf 16040943787) (lf 3342703)) (node (node (lf 26940786647049) (lf 837769591349788726) (lf 26940786647049) (lf 26940786647049)) (node (lf 128107132035269) (lf 1098982773421408318) (lf 128107132035269) (lf 128107132035269)) (lf 7986913395) (lf 12215148598))) (node (node (node (lf 13356032135) (lf 105563317338136) (lf 13356032135) (lf 13356032135)) (node (lf 1466419) (lf 882793497022201864) (lf 1466419) (lf 1466419)) (node (lf 2023575) (lf 936852081955274800) (lf 2023575) (lf 2023575)) (lf 3375377)) (node (node (lf 1243006692703223812) (lf 11274977320) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 94905178124558541550600218) (lf 1062939679260966924) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16443580645) (lf 1153055660595642472) (lf 16443580645) (lf 16443580645)) (lf 3178821)) (node (node (lf 105563922088088) (lf 131953610063926) (lf 105563922088088) (lf 105563922088088)) (node (lf 141300197744829) (lf 1062930883168043028) (lf 141300197744829) (lf 141300197744829)) (lf 1957999) (lf 3375485)) (node (node (lf 1044928033423917192) (lf 864793388137316410) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 42336231399437) (lf 6789149506826970382372) (lf 42336231399437) (lf 42336231399437)) (lf 2007268) (lf 688195)))) (node (node (node (node (lf 548875) (lf 900827140340645946) (lf 548875) (lf 548875)) (node (lf 33538124898341) (lf 1080973869248512072) (lf 33538124898341) (lf 33538124898341)) (node (lf 1712209) (lf 7010609514903689986084) (lf 1712209) (lf 1712209)) (lf 13872496542763149099064)) (node (node (lf 1812045835) (lf 900803494800850968) (lf 1812045835) (lf 1812045835)) (node (lf 30239992635415) (lf 7674692286165279014920) (lf 30239992635415) (lf 30239992635415)) (node (lf 778319) (lf 9002839868166017318962) (lf 778319) (lf 778319)) (lf 3195173)) (node (node (lf 13745439023113) (lf 11543347244) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564735) (lf 130849266073612) (lf 1564735) (lf 1564735)) (lf 16040911015) (lf 3359063)) (node (node (lf 8412490009117514285188) (lf 13422395464) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 55531042086981) (lf 140748629737510) (lf 55531042086981) (lf 55531042086981)) (lf 140203773485263) (lf 1080971123154092056))) (node (node (node (lf 1089541) (lf 13087211596) (lf 1089541) (lf 1089541)) (node (lf 103915460059301) (lf 17181179987) (lf 103915460059301) (lf 103915460059301)) (node (lf 7583965257) (lf 828755793683021866) (lf 7583965257) (lf 7583965257)) (lf 14093884496544365527102)) (node (node (lf 10671480967) (lf 774706003769131038) (lf 10671480967) (lf 10671480967)) (node (lf 1515577) (lf 78068546912268) (lf 1515577) (lf 1515577)) (node (lf 106994141370981130044981282) (lf 8707718990081450033212) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3211569)) (node (node (lf 7969714099905612644488) (lf 837764094328520748) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 140200686117051) (lf 1099008059235991564) (lf 140200686117051) (lf 140200686117051)) (lf 132506789159081) (lf 3342691)) (node (node (lf 8486322021408760414342) (lf 13825409102) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1646665) (lf 846777895753318456) (lf 1646665) (lf 1646665)) (lf 132507192107217) (lf 11543085091))) (node (node (node (lf 1105927) (lf 92369177608216) (lf 1105927) (lf 1105927)) (node (lf 16040386703) (lf 7674485120582419595272) (lf 16040386703) (lf 16040386703)) (node (lf 729111) (lf 1153055656434892842) (lf 729111) (lf 729111)) (lf 3252619)) (node (node (lf 1225023082331209736) (lf 837756398552432670) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 106115288604825) (lf 104464342564876) (lf 106115288604825) (lf 106115288604825)) (node (lf 1876069) (lf 1153035866567475262) (lf 1876069) (lf 1876069)) (lf 3277117)) (node (node (lf 10551960982613777399822) (lf 94566053740588) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 17114325151) (lf 1062927584633159694) (lf 17114325151) (lf 17114325151)) (lf 7584194637) (lf 3482023)) (node (node (lf 57728186064937) (lf 9371783759039157452854) (lf 57728186064937) (lf 57728186064937)) (node (lf 128107668971721) (lf 1062963872007028816) (lf 128107668971721) (lf 128107668971721)) (lf 16577880243) (lf 12483584058))) (node (node (node (lf 2751668233) (lf 10201235480) (lf 2751668233) (lf 2751668233)) (node (lf 11289920815357025861650) (lf 1071944681372106760) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8120901717) (lf 140750105313328) (lf 8120901717) (lf 8120901717)) (lf 3195157)) (node (node (lf 10268876933) (lf 139649252048936) (lf 10268876933) (lf 10268876933)) (node (lf 105015911276715) (lf 1062940778772611084) (lf 105015911276715) (lf 105015911276715)) (lf 15906676933) (lf 3293509)) (node (node (lf 417827) (lf 109963645616186) (lf 417827) (lf 417827)) (node (lf 106115557171361) (lf 8707800032884510294036) (lf 106115557171361) (lf 106115557171361)) (lf 62129856897103) (lf 3506557)) (node (node (lf 10994520700901422022666) (lf 927843783054819386) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 59928551661581) (lf 6789167521225479897124) (lf 59928551661581) (lf 59928551661581)) (lf 8121147495) (lf 786499)))) (node (node (node (node (lf 1204357) (lf 107215269298240) (lf 1204357) (lf 1204357)) (node (lf 59927477723179) (lf 131948912312396) (lf 59927477723179) (lf 59927477723179)) (node (lf 53331750412361) (lf 8707800041680603316260) (lf 53331750412361) (lf 53331750412361)) (lf 1007675)) (node (node (lf 5033517067) (lf 83569326850072) (lf 5033517067) (lf 5033517067)) (node (lf 93696104730989123407757334) (lf 7674728314962298044424) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1585320401457315920) (lf 7010609525898806263864) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3326245)) (node (node (lf 10330573011789929414664) (lf 131952938975276) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 35738356211743) (lf 936849882931986444) (lf 35738356211743) (lf 35738356211743)) (lf 66528037642343) (lf 3318163)) (node (node (lf 10846928731713944436742) (lf 131954818023496) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 97926681115943859833552900) (lf 1062942981286101034) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 9372026984762366017742) (lf 10603487262))) (node (node (node (lf 2483134469) (lf 13087211604) (lf 2483134469) (lf 2483134469)) (node (lf 103365704237220) (lf 639585914816921608) (lf 103365704237220) (lf 103365704237220)) (node (lf 16107839694) (lf 936842186350526506) (lf 16107839694) (lf 16107839694)) (lf 140754603065534)) (node (node (lf 3288457229) (lf 102265185058846) (lf 3288457229) (lf 3288457229)) (node (lf 31339772715033) (lf 1062927584632881164) (lf 31339772715033) (lf 31339772715033)) (node (lf 1876163) (lf 8560226102284798001212) (lf 1876163) (lf 1876163)) (lf 3227955)) (node (node (lf 2080595987) (lf 9371783753541599313964) (lf 2080595987) (lf 2080595987)) (node (lf 12953575583) (lf 87970460073998) (lf 12953575583) (lf 12953575583)) (lf 1925227) (lf 3342697)) (node (node (lf 22542605918217) (lf 983124) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259970569) (lf 1098979474886524984) (lf 57729259970569) (lf 57729259970569)) (lf 132507057856721) (lf 107213927055404))) (node (node (node (lf 2617368583) (lf 6862963498122637312024) (lf 2617368583) (lf 2617368583)) (node (lf 130854635749518) (lf 738678308946083848) (lf 130854635749518) (lf 130854635749518)) (node (lf 581655) (lf 936849882931986480) (lf 581655) (lf 581655)) (lf 3350935)) (node (node (lf 3422724115) (lf 86867861733406) (lf 3422724115) (lf 3422724115)) (node (lf 105565532782744) (lf 129753110380556) (lf 105565532782744) (lf 105565532782744)) (node (lf 7047258149) (lf 1153049061109858372) (lf 7047258149) (lf 7047258149)) (lf 3326271)) (node (node (lf 87971601760398) (lf 1144008871808794668) (lf 87971601760398) (lf 87971601760398)) (node (lf 35738356260913) (lf 8707709957593427836942) (lf 35738356260913) (lf 35738356260913)) (lf 7315497005) (lf 3375481)) (node (node (lf 101716168335497) (lf 900819986133090358) (lf 101716168335497) (lf 101716168335497)) (node (lf 8560262138234951729288) (lf 1062977066146562152) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 8121131109) (lf 12886237248))) (node (node (node (lf 110511187370119) (lf 139648178307096) (lf 110511187370119) (lf 110511187370119)) (node (lf 133603213598867) (lf 7674584199774221926408) (lf 133603213598867) (lf 133603213598867)) (node (lf 6510288921) (lf 1062957271447273520) (lf 6510288921) (lf 6510288921)) (lf 3408153)) (node (node (lf 1677910023) (lf 864783493874843688) (lf 1677910023) (lf 1677910023)) (node (lf 103366643826858) (lf 846770192460890124) (lf 103366643826858) (lf 103366643826858)) (lf 15369543845) (lf 3342663)) (node (node (lf 1466531) (lf 12483035194) (lf 1466531) (lf 1466531)) (node (lf 869299194305118368) (lf 846766900637040676) (lf 869299194305118368) (lf 869299194305118368)) (lf 13503584177088541573222) (lf 3408255)) (node (node (lf 10994736881380117200906) (lf 102262635135034) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1695823) (lf 1153014974101405732) (lf 1695823) (lf 1695823)) (lf 8523800631) (lf 1335416)))) (node (node (node (node (lf 1204359) (lf 1144021520621748288) (lf 1204359) (lf 1204359)) (node (lf 59926672416805) (lf 1144027563506171982) (lf 59926672416805) (lf 59926672416805)) (node (lf 7583965263) (lf 1044926379994775590) (lf 7583965263) (lf 7583965263)) (lf 208915397509228)) (node (node (lf 5167751181) (lf 1143997876692320280) (lf 5167751181) (lf 5167751181)) (node (lf 105015777091751) (lf 9002947931467330224136) (lf 105015777091751) (lf 105015777091751)) (node (lf 843877) (lf 9002866893062316474424) (lf 843877) (lf 843877)) (lf 3260711)) (node (node (lf 88520954929289) (lf 7379517379178834346028) (lf 88520954929289) (lf 88520954929289)) (node (lf 69823216705591) (lf 1062952873400696844) (lf 69823216705591) (lf 69823216705591)) (lf 108807751488355205487820872) (lf 3473761)) (node (node (lf 10847144912192639614982) (lf 688204) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 125357547602052) (lf 104464342564912) (lf 125357547602052) (lf 125357547602052)) (lf 62129856913457) (lf 864777994168983582))) (node (node (node (lf 4630814725) (lf 139651063988320) (lf 4630814725) (lf 4630814725)) (node (lf 12819194023) (lf 846751500762972168) (lf 12819194023) (lf 12819194023)) (node (lf 942163) (lf 8707664936990316838954) (lf 942163) (lf 942163)) (lf 17249059056)) (node (node (lf 5436219407) (lf 113260301500446) (lf 5436219407) (lf 5436219407)) (node (lf 66524816023593) (lf 846758097832804364) (lf 66524816023593) (lf 66524816023593)) (node (lf 1892547) (lf 8707908141265799938108) (lf 1892547) (lf 1892547)) (lf 3506487)) (node (node (lf 12684894357) (lf 900814489917128748) (lf 12684894357) (lf 12684894357)) (node (lf 105015911309471) (lf 140748226936846) (lf 105015911309471) (lf 105015911309471)) (lf 8255299691) (lf 3162479)) (node (node (lf 57727649128487) (lf 17046683744) (lf 57727649128487) (lf 57727649128487)) (node (lf 99135754527527676485861384) (lf 1062952876890751036) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1085498367919587536) (lf 1080971124496269356))) (node (node (node (lf 11208302727) (lf 8855211858086892765208) (lf 11208302727) (lf 11208302727)) (node (lf 4362477609) (lf 801728703729385480) (lf 4362477609) (lf 4362477609)) (node (lf 2023641) (lf 1098979471933243440) (lf 2023641) (lf 2023641)) (lf 3383707)) (node (node (lf 12013723795) (lf 100066832859176) (lf 12013723795) (lf 12013723795)) (node (lf 34638710399003) (lf 765702099425329164) (lf 34638710399003) (lf 34638710399003)) (node (lf 7852564549) (lf 9003074071839315427408) (lf 7852564549) (lf 7852564549)) (lf 3440961)) (node (node (lf 10805829785) (lf 12214435894) (lf 10805829785) (lf 10805829785)) (node (lf 1441187619047702576) (lf 747685509006147604) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 1080994218402152620) (lf 3506553)) (node (node (lf 128104447385737) (lf 100063611977782) (lf 128104447385737) (lf 128104447385737)) (node (lf 7181295691) (lf 1099008062188847212) (lf 7181295691) (lf 7181295691)) (lf 16443654372) (lf 13825761358))) (node (node (node (lf 110512261243017) (lf 819738701508034584) (lf 110512261243017) (lf 110512261243017)) (node (lf 1089973376418857106) (lf 7674611221371986198536) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 14564270233) (lf 1062977062656868400) (lf 14564270233) (lf 14564270233)) (lf 3244315)) (node (node (lf 10671562903) (lf 927833890268758056) (lf 10671562903) (lf 10671562903)) (node (lf 4094124077) (lf 1071950177184858124) (lf 4094124077) (lf 4094124077)) (lf 7047274567) (lf 3359055)) (node (node (lf 88255274378863047984037892) (lf 109964048269376) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1153027620096901280) (lf 91270202916902) (lf 1153027620096901280) (lf 1153027620096901280)) (lf 13503584176538450182222) (lf 878296495538143256)) (node (node (lf 12550758539) (lf 1144016568390189114) (lf 12550758539) (lf 12550758539)) (node (lf 100949364644900102929465358) (lf 855774093315014692) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 17114783927) (lf 17047249022))))) (node (node (node (node (node (lf 155655) (lf 100063611633699) (lf 155655) (lf 155655)) (node (lf 33538393350187) (lf 927847082797678656) (lf 33538393350187) (lf 33538393350187)) (node (lf 114363102445710) (lf 8707664933691781955620) (lf 114363102445710) (lf 114363102445710)) (lf 13872496543863466033208)) (node (node (lf 900812294652502148) (lf 837753100017549336) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 34638441930791) (lf 140746615554056) (lf 34638441930791) (lf 34638441930791)) (node (lf 1007643) (lf 1099009158747635760) (lf 1007643) (lf 1007643)) (lf 3490079)) (node (node (lf 12282224791) (lf 102266124582956) (lf 12282224791) (lf 12282224791)) (node (lf 12685107373) (lf 114354578391052) (lf 12685107373) (lf 12685107373)) (lf 6912794663) (lf 3391829)) (node (node (lf 125905424130181) (lf 131954281152576) (lf 125905424130181) (lf 125905424130181)) (node (lf 1613893) (lf 1062940782262845478) (lf 1613893) (lf 1613893)) (lf 140203907735759) (lf 900827138058944536))) (node (node (node (lf 1335443) (lf 13086916684) (lf 1335443) (lf 1335443)) (node (lf 59927477723173) (lf 139646433427552) (lf 59927477723173) (lf 59927477723173)) (node (lf 7583965261) (lf 9003074048749571244070) (lf 7583965261) (lf 7583965261)) (lf 69827243663423)) (node (node (lf 5301854223) (lf 6715389548831227346974) (lf 5301854223) (lf 5301854223)) (node (lf 9076653869361651925142) (lf 1153055654153191432) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 843843) (lf 1153051259327840312) (lf 843843) (lf 843843)) (lf 3260715)) (node (node (lf 101715631349897) (lf 819749698234925100) (lf 101715631349897) (lf 101715631349897)) (node (lf 106115691405495) (lf 1062963868517138444) (lf 106115691405495) (lf 106115691405495)) (lf 132506789388489) (lf 3195235)) (node (node (lf 12282290311) (lf 13825114190) (lf 12282290311) (lf 12282290311)) (node (lf 98531217785703672605851654) (lf 134151156957232) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 13577312605488242360368) (lf 900827139132686376))) (node (node (node (lf 13221666949) (lf 711652310450946072) (lf 13221666949) (lf 13221666949)) (node (lf 16040419471) (lf 720654014831771656) (lf 16040419471) (lf 16040419471)) (node (lf 12544308436063486623764) (lf 8707718980185845383210) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3187075)) (node (node (lf 1225023080049508360) (lf 139648580960286) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 106115288719529) (lf 10737811468) (lf 106115288719529) (lf 106115288719529)) (node (lf 1990819) (lf 1153052359107919932) (lf 1990819) (lf 1990819)) (lf 3178813)) (node (node (lf 1302559) (lf 927836089292013612) (lf 1302559) (lf 1302559)) (node (lf 12819292319) (lf 828740400520232974) (lf 12819292319) (lf 12819292319)) (lf 1941613) (lf 3375473)) (node (node (lf 57727649128485) (lf 837769592691966006) (lf 57727649128485) (lf 57727649128485)) (node (lf 114912455598217) (lf 140750240350270) (lf 114912455598217) (lf 114912455598217)) (lf 7852679219) (lf 12214362166))) (node (node (node (lf 1122313) (lf 109961363914776) (lf 1122313) (lf 1122313)) (node (lf 11289668611578869858322) (lf 936836692550746120) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 135254427353238) (lf 1044938474622779440) (lf 135254427353238) (lf 135254427353238)) (lf 3457297)) (node (node (lf 10182981044251920580612) (lf 11275075624) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 105016045559987) (lf 140748494503948) (lf 105016045559987) (lf 105016045559987)) (node (lf 15638241477) (lf 1153055660864077932) (lf 15638241477) (lf 15638241477)) (lf 3195205)) (node (node (lf 303139) (lf 12214796342) (lf 303139) (lf 303139)) (node (lf 106115691389089) (lf 140747420860436) (lf 106115691389089) (lf 106115691389089)) (lf 69826572574827) (lf 3391869)) (node (node (lf 1044936279962468488) (lf 864793388674187322) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 59928820162629) (lf 8560036937906308562980) (lf 59928820162629) (lf 59928820162629)) (lf 2023543) (lf 1597524)))) (node (node (node (node (lf 77978150488493595035746308) (lf 107214866645050) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 24741897609229) (lf 8855365006862502707272) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535523156041) (lf 8707709969688055742500) (lf 44535523156041) (lf 44535523156041)) (lf 1040507)) (node (node (lf 2885787659) (lf 83569326784536) (lf 2885787659) (lf 2885787659)) (node (lf 65424633258023) (lf 8707709954294892953608) (lf 65424633258023) (lf 65424633258023)) (node (lf 1040479) (lf 1153024870645727282) (lf 1040479) (lf 1040479)) (lf 3227941)) (node (node (lf 31337759301653) (lf 113261241024556) (lf 31337759301653) (lf 31337759301653)) (node (lf 35738356244535) (lf 134148203610124) (lf 35738356244535) (lf 35738356244535)) (lf 15503777959) (lf 3424599)) (node (node (lf 1026913085091496068) (lf 113263120072776) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 46734412128261) (lf 93469226172458) (lf 46734412128261) (lf 46734412128261)) (lf 16040943823) (lf 1144021517937393688))) (node (node (node (lf 1409359877) (lf 139651063988300) (lf 1409359877) (lf 1409359877)) (node (lf 130303739125925) (lf 140750105501756) (lf 130303739125925) (lf 130303739125925)) (node (lf 7584096337) (lf 846770192460939306) (lf 7584096337) (lf 7584096337)) (lf 14093884494345342271550)) (node (node (lf 13892837519) (lf 774706005379743774) (lf 13892837519) (lf 13892837519)) (node (lf 35737953558569) (lf 828740400519954444) (lf 35737953558569) (lf 35737953558569)) (node (lf 1892581) (lf 1153025970828460092) (lf 1892581) (lf 1892581)) (lf 3326257)) (node (node (lf 7969822190145161576596) (lf 837764095133827116) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12953575607) (lf 140753326931980) (lf 12953575607) (lf 12953575607)) (lf 1080992019110461640) (lf 3178857)) (node (node (lf 1384489) (lf 139651802185806) (lf 1384489) (lf 1384489)) (node (lf 57729259987013) (lf 855785095008075832) (lf 57729259987013) (lf 57729259987013)) (lf 141303419363561) (lf 11544059948))) (node (node (node (lf 1006706695) (lf 756688308335345688) (lf 1006706695) (lf 1006706695)) (node (lf 16040583311) (lf 8707502788712033533960) (lf 16040583311) (lf 16040583311)) (node (lf 679959) (lf 1062947375842476080) (lf 679959) (lf 679959)) (lf 3260675)) (node (node (lf 1204243) (lf 837756400163045406) (lf 1204243) (lf 1204243)) (node (lf 105565532897448) (lf 107762877497356) (lf 105565532897448) (lf 105565532897448)) (node (lf 7315726437) (lf 1153055657777070142) (lf 7315726437) (lf 7315726437)) (lf 3211583)) (node (node (lf 10551960982613777367054) (lf 1080958476085887020) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 9371810785588751548574) (lf 140747018207246) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 7584194605) (lf 3506545)) (node (node (lf 101716168335525) (lf 864791189114060854) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107132035209) (lf 1071971071261786192) (lf 128107132035209) (lf 128107132035209)) (lf 8121131123) (lf 12482797626))) (node (node (node (lf 4899151881) (lf 10201333784) (lf 4899151881) (lf 4899151881)) (node (lf 102816619585683) (lf 1098966279136378888) (lf 102816619585683) (lf 102816619585683)) (node (lf 5973385241) (lf 1062953972912341040) (lf 5973385241) (lf 5973385241)) (lf 3227925)) (node (node (lf 83572884127876) (lf 6863008542915004121128) (lf 83572884127876) (lf 83572884127876)) (node (lf 855787295844221098) (lf 140748628738060) (lf 855787295844221098) (lf 855787295844221098)) (lf 15906676901) (lf 3342661)) (node (node (lf 1351843) (lf 12482871354) (lf 1351843) (lf 1351843)) (node (lf 141300197728441) (lf 747687708834709540) (lf 141300197728441) (lf 141300197728441)) (lf 69826572574799) (lf 3539325)) (node (node (lf 10994736881380184383522) (lf 102261024456762) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 12249124497688531386436) (lf 6936741473815424745508) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 8121147447) (lf 1597536)))) (node (node (node (node (lf 1335429) (lf 1080971125838446656) (lf 1335429) (lf 1335429)) (node (lf 59926403964941) (lf 139646433230924) (lf 59926403964941) (lf 59926403964941)) (node (lf 5436465225) (lf 765703199339659302) (lf 5436465225) (lf 5436465225)) (lf 8523833403)) (node (node (lf 11476787339) (lf 83570937462808) (lf 11476787339) (lf 11476787339)) (node (lf 105015777091763) (lf 8560226073697495678984) (lf 105015777091763) (lf 105015777091763)) (node (lf 193520556818520) (lf 8707709980683172020280) (lf 193520556818520) (lf 193520556818520)) (lf 3162407)) (node (node (lf 10330573028832560988180) (lf 11543707692) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 69823350956087) (lf 1062950674377408524) (lf 69823350956087) (lf 69823350956087)) (lf 66528037642313) (lf 3375457)) (node (node (lf 10847144912192706764834) (lf 13422755912) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 125357748953282) (lf 140748898172970) (lf 125357748953282) (lf 125357748953282)) (lf 1974385) (lf 10940039198))) (node (node (node (lf 4630618117) (lf 139651063988308) (lf 4630618117) (lf 4630618117)) (node (lf 129754989961386) (lf 87970057125896) (lf 129754989961386) (lf 129754989961386)) (node (lf 131955422773448) (lf 1062942977795948586) (lf 131955422773448) (lf 131955422773448)) (lf 1153061708850118846)) (node (node (lf 5435940877) (lf 105563719991326) (lf 5435940877) (lf 5435940877)) (node (lf 66524279136297) (lf 140747017928716) (lf 66524279136297) (lf 66524279136297)) (node (lf 1876131) (lf 8707800054874742849596) (lf 1876131) (lf 1876131)) (lf 3277107)) (node (node (lf 2080595979) (lf 900814488574951468) (lf 2080595979) (lf 2080595979)) (node (lf 17114341567) (lf 936836692953399310) (lf 17114341567) (lf 17114341567)) (lf 7449976939) (lf 3178861)) (node (node (lf 57727112241189) (lf 17046683732) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135754527527676485877828) (lf 140749837697080) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 141303419347153) (lf 107213927120940))) (node (node (node (lf 2617434119) (lf 7600833261072361553944) (lf 2617434119) (lf 2617434119)) (node (lf 3288703017) (lf 747685508200841224) (lf 3288703017) (lf 3288703017)) (node (lf 974871) (lf 1044936275599491120) (lf 974871) (lf 974871)) (lf 3449251)) (node (node (lf 1812127763) (lf 86869472444446) (lf 1812127763) (lf 1812127763)) (node (lf 1531963) (lf 130852622024716) (lf 1531963) (lf 1531963)) (node (lf 7852630117) (lf 1153052359644790852) (lf 7852630117) (lf 7852630117)) (lf 3350935)) (node (node (lf 104464343359638) (lf 102266795671606) (lf 104464343359638) (lf 104464343359638)) (node (lf 35738356228145) (lf 1153024868229808142) (lf 35738356228145) (lf 35738356228145)) (lf 110016382146554406048989228) (lf 3408249)) (node (node (lf 128105521160359) (lf 1080963973643862070) (lf 128105521160359) (lf 128105521160359)) (node (lf 8560262142083443753096) (lf 1071984265401319528) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 8121131093) (lf 12885450816))) (node (node (node (lf 110512261111943) (lf 6863008534118911098904) (lf 110512261111943) (lf 110512261111943)) (node (lf 837769598262853778) (lf 6789149491433807593480) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8120901705) (lf 140750642249776) (lf 8120901705) (lf 8120901705)) (lf 3424537)) (node (node (lf 3691192343) (lf 900812289551695912) (lf 3691192343) (lf 3691192343)) (node (lf 104466155454634) (lf 882798990016725004) (lf 104466155454634) (lf 104466155454634)) (lf 9003074085041038983332) (lf 3424585)) (node (node (lf 1351717) (lf 131953878499386) (lf 1351717) (lf 1351717)) (node (lf 1153027620231151800) (lf 936838893184614436) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 13503521126143666995278) (lf 3441023)) (node (node (lf 12550774955) (lf 1144016568389894202) (lf 12550774955) (lf 12550774955)) (node (lf 61028331806735) (lf 801730896981262372) (lf 61028331806735) (lf 61028331806735)) (lf 17114783987) (lf 983107)))) (node (node (node (node (lf 1597575) (lf 109964249628744) (lf 1597575) (lf 1597575)) (node (lf 33538393350157) (lf 1080977167783559246) (lf 33538393350157) (lf 33538393350157)) (node (lf 53331750395977) (lf 140748628820006) (lf 53331750395977) (lf 53331750395977)) (lf 208915397509180)) (node (node (lf 9887797121270128132100) (lf 1143997876692516888) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 101717107859607) (lf 1153035862943596552) (lf 101717107859607) (lf 101717107859607)) (node (lf 876645) (lf 1153025970560024632) (lf 876645) (lf 876645)) (lf 3326247)) (node (node (lf 101715094462601) (lf 7600878308063751618604) (lf 101715094462601) (lf 101715094462601)) (node (lf 69823216705567) (lf 1098981670956531724) (lf 69823216705567) (lf 69823216705567)) (lf 108807751488355205487820840) (lf 3490145)) (node (node (lf 12282306727) (lf 786508) (lf 12282306727) (lf 12282306727)) (node (lf 5302198343) (lf 114359947362352) (lf 5302198343) (lf 5302198343)) (lf 62129722695729) (lf 864777994370547742))) (node (node (node (lf 10000343173) (lf 131954482544752) (lf 10000343173) (lf 10000343173)) (node (lf 11476983951) (lf 936823494652559368) (lf 11476983951) (lf 11476983951)) (node (lf 679955) (lf 8707691958588081111082) (lf 679955) (lf 679955)) (lf 17249059008)) (node (node (lf 3288440841) (lf 10603888670) (lf 3288440841) (lf 3288440841)) (node (lf 66524816023577) (lf 1062930883167813644) (lf 66524816023577) (lf 66524816023577)) (node (lf 1990891) (lf 1153049060572987452) (lf 1990891) (lf 1990891)) (lf 3178809)) (node (node (lf 1319061) (lf 900814491527741484) (lf 1319061) (lf 1319061)) (node (lf 140200551866551) (lf 738668407435853838) (lf 140200551866551) (lf 140200551866551)) (lf 7449960491) (lf 3211631)) (node (node (lf 57728185999399) (lf 16107110512) (lf 57728185999399) (lf 57728185999399)) (node (lf 128106595147973) (lf 140750106132540) (lf 128106595147973) (lf 128106595147973)) (lf 1153054011731804368) (lf 1144008871808172067))) (node (node (node (lf 11208351879) (lf 774702706844860440) (lf 11208351879) (lf 11208351879)) (node (lf 7583703081) (lf 828750301493657608) (lf 7583703081) (lf 7583703081)) (node (lf 1777815) (lf 140749836845104) (lf 1777815) (lf 1777815)) (lf 3244301)) (node (node (lf 1220629) (lf 102265856147496) (lf 1220629) (lf 1220629)) (node (lf 33539064487979) (lf 90163174998028) (lf 33539064487979) (lf 33539064487979)) (node (lf 7852564517) (lf 1153051260938453072) (lf 7852564517) (lf 7852564517)) (lf 3506497)) (node (node (lf 12953329823) (lf 113261912113206) (lf 12953329823) (lf 12953329823)) (node (lf 1441187619047669808) (lf 1062937482922655764) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 131957302050988) (lf 3539321)) (node (node (lf 128105521160329) (lf 1144014369366736950) (lf 128105521160329) (lf 128105521160329)) (node (lf 5302214667) (lf 140753327358060) (lf 5302214667) (lf 5302214667)) (lf 16443654372) (lf 13826023502))) (node (node (node (lf 756688309476966532) (lf 819738703118647320) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 8929061901273685835922) (lf 828737101985349640) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 680011) (lf 1099005860212703280) (lf 680011) (lf 680011)) (lf 3359007)) (node (node (lf 10268893319) (lf 92365419872296) (lf 10268893319) (lf 10268893319)) (node (lf 4362575917) (lf 140748897206284) (lf 4362575917) (lf 4362575917)) (lf 7047274535) (lf 3440975)) (node (node (lf 10773348921001831055364) (lf 12885524544) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 565315) (lf 828753601639153702) (lf 565315) (lf 565315)) (lf 140203907735787) (lf 10939990040)) (node (node (lf 15772115115) (lf 105558754033728) (lf 15772115115) (lf 15772115115)) (node (lf 100949364644900102929432590) (lf 936838887815643172) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16577781943) (lf 900827140072210486))))) (node (node (node (node (node (lf 548871) (lf 100063611740214) (lf 548871) (lf 548871)) (node (lf 26941055131661) (lf 1144019866924777536) (lf 26941055131661) (lf 26941055131661)) (node (lf 1071971074416623758) (lf 8560118002699601379364) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 113643491687329514818043960)) (node (node (lf 1138699) (lf 864774697781821464) (lf 1138699) (lf 1138699)) (node (lf 65424767508519) (lf 7674647250169005228040) (lf 65424767508519) (lf 65424767508519)) (node (lf 12765696389844098957338) (lf 140753461166128) (lf 12765696389844098957338) (lf 12765696389844098957338)) (lf 3522847)) (node (node (lf 12282159239) (lf 105564659515436) (lf 12282159239) (lf 12282159239)) (node (lf 12953559213) (lf 127550328537100) (lf 12953559213) (lf 12953559213)) (lf 16040927463) (lf 3473749)) (node (node (lf 774711505958748292) (lf 12885884992) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 46734412161093) (lf 1071947981517602854) (lf 46734412161093) (lf 46734412161093)) (lf 17114734831) (lf 107212584878104))) (node (node (node (lf 1597587) (lf 13087014988) (lf 1597587) (lf 1597587)) (node (lf 59926403915789) (lf 936823494854443016) (lf 59926403915789) (lf 59926403915789)) (node (lf 62128917192777) (lf 1153051258119880742) (lf 62128917192777) (lf 62128917192777)) (lf 14093884496544902529118)) (node (node (lf 10671480971) (lf 6862963501421172195358) (lf 10671480971) (lf 10671480971)) (node (lf 9076653869361651826838) (lf 87970459795468) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 942187) (lf 9003083065844430651448) (lf 942187) (lf 942187)) (lf 3326251)) (node (node (lf 119307817394313) (lf 7379535393577343860780) (lf 119307817394313) (lf 119307817394313)) (node (lf 12953575611) (lf 140751447654412) (lf 12953575611) (lf 12953575611)) (lf 132506789388457) (lf 3228003)) (node (node (lf 15503646887) (lf 13825212494) (lf 15503646887) (lf 15503646887)) (node (lf 13893181639) (lf 17181179952) (lf 13893181639) (lf 13893181639)) (lf 13577312604388730732592) (lf 1080971124227833896))) (node (node (node (lf 13221798021) (lf 711652312061558808) (lf 13221798021) (lf 13221798021)) (node (lf 12819161231) (lf 639585917098639368) (lf 12819161231) (lf 12819161231)) (node (lf 729159) (lf 8707746001783609655338) (lf 729159) (lf 729159)) (lf 3219847)) (node (node (lf 1225023082331226124) (lf 819742000042917918) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 106115288719513) (lf 101165807632396) (lf 106115288719513) (lf 106115288719513)) (node (lf 1597603) (lf 1153055657642852412) (lf 1597603) (lf 1597603)) (lf 3195197)) (node (node (lf 10551960965571011592206) (lf 94564443127852) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 17114325175) (lf 846754799298150414) (lf 17114325175) (lf 17114325175)) (lf 7315742797) (lf 3441009)) (node (node (lf 57728185999397) (lf 8855274924974350483510) (lf 57728185999397) (lf 57728185999397)) (node (lf 128107668906181) (lf 140750643003460) (lf 128107668906181) (lf 128107668906181)) (lf 111830139851395719213236274) (lf 13087719478))) (node (node (node (lf 1677795335) (lf 10201169944) (lf 1677795335) (lf 1677795335)) (node (lf 11289920815357227327522) (lf 1044923083607834632) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 6510288981) (lf 1062952873400696880) (lf 6510288981) (lf 6510288981)) (lf 3522833)) (node (node (lf 1243039678052057092) (lf 131952670539816) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 105016045559979) (lf 765703198936973324) (lf 105016045559979) (lf 105016045559979)) (node (lf 15638241445) (lf 1153055660998295662) (lf 15638241445) (lf 15638241445)) (lf 3227973)) (node (node (lf 319523) (lf 139650191573046) (lf 319523) (lf 319523)) (node (lf 141300197744825) (lf 8707709960891962720276) (lf 141300197744825) (lf 141300197744825)) (lf 62129856929871) (lf 3416479)) (node (node (lf 1044936279962452104) (lf 9371810782835944980538) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 44535388872717) (lf 765702099828031524) (lf 44535388872717) (lf 44535388872717)) (lf 8121147507) (lf 786467)))) (node (node (node (node (lf 1106053) (lf 900827140743299136) (lf 1106053) (lf 1106053)) (node (lf 59926403964965) (lf 113256140750924) (lf 59926403964965) (lf 59926403964965)) (node (lf 53331750412365) (lf 1153024869706203172) (lf 53331750412365) (lf 53331750412365)) (lf 1007731)) (node (node (lf 5033271307) (lf 1080947480969445400) (lf 5033271307) (lf 5033271307)) (node (lf 93696104730989123407855638) (lf 1153024867827154952) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778271) (lf 8560226096787239862322) (lf 778271) (lf 778271)) (lf 3260709)) (node (node (lf 31337759285257) (lf 11543412780) (lf 31337759285257) (lf 31337759285257)) (node (lf 35738356244511) (lf 17180262412) (lf 35738356244511) (lf 35738356244511)) (lf 9076870068535266164902) (lf 3359067)) (node (node (lf 1026915284114751620) (lf 13422461000) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 97926681079912863791333380) (lf 846770199171924010) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 140203773452495) (lf 774706000279396382))) (node (node (node (lf 2483101701) (lf 13087014996) (lf 2483101701) (lf 2483101701)) (node (lf 130304812884139) (lf 140750105600060) (lf 130304812884139) (lf 130304812884139)) (node (lf 132505178595529) (lf 855777391849898026) (lf 132505178595529) (lf 132505178595529)) (lf 141304358887615)) (node (node (lf 927828394254614662) (lf 9371720695450234617886) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 35737953558553) (lf 846754799297871884) (lf 35737953558553) (lf 35737953558553)) (node (lf 1925349) (lf 8707746011679214305340) (lf 1925349) (lf 1925349)) (lf 3162419)) (node (node (lf 7969822190145161576584) (lf 8855274919476792344620) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 106115691372703) (lf 140753461166092) (lf 106115691372703) (lf 106115691372703)) (lf 1080992019110461608) (lf 3211625)) (node (node (lf 26940786663461) (lf 786516) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729796874309) (lf 936849888300892216) (lf 57729796874309) (lf 57729796874309)) (lf 141303419363537) (lf 11543273516))) (node (node (node (lf 2617319431) (lf 94568200896536) (lf 2617319431) (lf 2617319431)) (node (lf 130854635782310) (lf 1152999579059339272) (lf 130854635782310) (lf 130854635782310)) (node (lf 778263) (lf 846777889042399280) (lf 778263) (lf 778263)) (lf 3293443)) (node (node (lf 1543675923) (lf 864777994974527518) (lf 1543675923) (lf 1543675923)) (node (lf 105565532897432) (lf 114359947362316) (lf 105565532897432) (lf 105565532897432)) (node (lf 7852597349) (lf 8707800059272789360708) (lf 7852597349) (lf 7852597349)) (lf 3244351)) (node (node (lf 86441664369572064459407374) (lf 94566053838892) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1581121) (lf 7674674275065304383502) (lf 1581121) (lf 1581121)) (lf 62129722466349) (lf 3391859)) (node (node (lf 92919941079177) (lf 864791189650931766) (lf 92919941079177) (lf 92919941079177)) (node (lf 8560262142083443769540) (lf 1098992669026058320) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 66528306159701) (lf 13087752250))) (node (node (node (lf 4899282953) (lf 131951596797976) (lf 4899282953) (lf 4899282953)) (node (lf 133603213631667) (lf 140748226887688) (lf 133603213631667) (lf 133603213631667)) (node (lf 6510288969) (lf 1098982770468175920) (lf 6510288969) (lf 6510288969)) (lf 3277077)) (node (node (lf 1237015) (lf 837761894768394280) (lf 1237015) (lf 1237015)) (node (lf 104466222637234) (lf 93461709930508) (lf 104466222637234) (lf 104466222637234)) (lf 16443547845) (lf 3211591)) (node (node (lf 1368227) (lf 113262180548666) (lf 1368227) (lf 1368227)) (node (lf 141300197728417) (lf 90170691289124) (lf 141300197728417) (lf 141300197728417)) (lf 69826438324303) (lf 3359103)) (node (node (lf 10994736873683535806474) (lf 1080966172667117626) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 12249124497688531386380) (lf 7010528450110397169700) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 8523800691) (lf 16107724912)))) (node (node (node (node (lf 1597573) (lf 107215269593152) (lf 1597573) (lf 1597573)) (node (lf 33538393350181) (lf 139646433427532) (lf 33538393350181) (lf 33538393350181)) (node (lf 62128917192783) (lf 828753594659766310) (lf 62128917192783) (lf 62128917192783)) (lf 8255348797)) (node (node (lf 5167489035) (lf 1143997876692221976) (lf 5167489035) (lf 5167489035)) (node (lf 101717107957927) (lf 8707800026287440527368) (lf 101717107957927) (lf 101717107957927)) (node (lf 193520556818512) (lf 9002857885863061717048) (lf 193520556818512) (lf 193520556818512)) (lf 3211559)) (node (node (lf 10330573028832560988168) (lf 139649520484396) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 69823350956063) (lf 882808885621522444) (lf 69823350956063) (lf 69823350956063)) (lf 66528037642281) (lf 3408225)) (node (node (lf 10847144904496058220550) (lf 139651399532616) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 109964384813188) (lf 101165807632432) (lf 109964384813188) (lf 109964384813188)) (lf 62129856946281) (lf 10603749406))) (node (node (node (lf 2483200005) (lf 131954482479200) (lf 2483200005) (lf 2483200005)) (node (lf 1062952877763674276) (lf 765686706262343688) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16107839688) (lf 1071950177184907306) (lf 16107839688) (lf 16107839688)) (lf 140204243271870)) (node (node (lf 3288457225) (lf 109961766567966) (lf 3288457225) (lf 3288457225)) (node (lf 66524279136281) (lf 765693303332175884) (lf 66524279136281) (lf 66524279136281)) (node (lf 1925351) (lf 9002947960054632546364) (lf 1925351) (lf 1925351)) (lf 3359031)) (node (node (lf 3959676955) (lf 7600959372857044434988) (lf 3959676955) (lf 3959676955)) (node (lf 140200686117023) (lf 1044923084010487822) (lf 140200686117023) (lf 140200686117023)) (lf 7315742795) (lf 3309933)) (node (node (lf 31339370061863) (lf 16107044960) (lf 31339370061863) (lf 31339370061863)) (node (lf 99135164195684672269221896) (lf 855787294031331388) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 141303419314385) (lf 94564442800163))) (node (node (node (lf 4765048839) (lf 774702704428941336) (lf 4765048839) (lf 4765048839)) (node (lf 4362477613) (lf 765699906710355976) (lf 4362477613) (lf 4362477613)) (node (lf 103367511432038938879508502) (lf 1062950674377408560) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3514795)) (node (node (lf 10134659219) (lf 1144001175227203614) (lf 10134659219) (lf 10134659219)) (node (lf 34638710399027) (lf 134151156957196) (lf 34638710399027) (lf 34638710399027)) (node (lf 7315693637) (lf 1153055658179723332) (lf 7315693637) (lf 7315693637)) (lf 3375425)) (node (node (lf 104464343359630) (lf 105565330604086) (lf 104464343359630) (lf 104464343359630)) (node (lf 35738222010417) (lf 1153029266276384782) (lf 35738222010417) (lf 35738222010417)) (lf 132507057823917) (lf 3424633)) (node (node (lf 101716168319113) (lf 100062001266742) (lf 101716168319113) (lf 101716168319113)) (node (lf 5302231115) (lf 140753058922600) (lf 5302231115) (lf 5302231115)) (lf 66528306045013) (lf 13087801408))) (node (node (node (lf 110511187370117) (lf 7084369463003828371480) (lf 110511187370117) (lf 110511187370117)) (node (lf 1089973376620322978) (lf 7674593206973476683784) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 5973286937) (lf 1062963868517138480) (lf 5973286937) (lf 5973286937)) (lf 3490073)) (node (node (lf 2080563219) (lf 92365419806760) (lf 2080563219) (lf 2080563219)) (node (lf 1548349) (lf 936842186350477324) (lf 1548349) (lf 1548349)) (lf 1892455) (lf 3342667)) (node (node (lf 10773096719422698307588) (lf 12483231802) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1153027620231151776) (lf 1062939682751217700) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 13503584177088541573198) (lf 3506559)) (node (node (lf 102815948431499) (lf 102262635233338) (lf 102815948431499) (lf 102815948431499)) (node (lf 100949364644900102929465414) (lf 828752495148138532) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16577880247) (lf 1597560)))) (node (node (node (node (lf 1204363) (lf 109964249694280) (lf 1204363) (lf 1204363)) (node (lf 59927477755949) (lf 131948912312404) (lf 59927477755949) (lf 59927477755949)) (node (lf 5436448841) (lf 8560118003799113007142) (lf 5436448841) (lf 5436448841)) (lf 208915397443644)) (node (node (lf 1171471) (lf 92369580261406) (lf 1171471) (lf 1171471)) (node (lf 135802102669479) (lf 1153049057083326472) (lf 135802102669479) (lf 135802102669479)) (node (lf 942181) (lf 1153035866164822072) (lf 942181) (lf 942181)) (lf 3162411)) (node (node (lf 88520954912905) (lf 819749695819005996) (lf 88520954912905) (lf 88520954912905)) (node (lf 69823216672799) (lf 140750105313292) (lf 69823216672799) (lf 69823216672799)) (lf 108807456308923179341512744) (lf 3514795)) (node (node (lf 15503532199) (lf 16107044940) (lf 15503532199) (lf 15503532199)) (node (lf 6912811079) (lf 127554087092272) (lf 6912811079) (lf 6912811079)) (lf 62129722499121) (lf 107212987531294))) (node (node (node (lf 11074084997) (lf 1144046259834699888) (lf 11074084997) (lf 11074084997)) (node (lf 16040419495) (lf 1062924286097981448) (lf 16040419495) (lf 16040419495)) (node (lf 64327135043605) (lf 7010609518202224869418) (lf 64327135043605) (lf 64327135043605)) (lf 141304291786944)) (node (node (lf 5435924489) (lf 10603986974) (lf 5435924489) (lf 5435924489)) (node (lf 66524279021593) (lf 90170691190796) (lf 66524279021593) (lf 66524279021593)) (node (lf 1925315) (lf 8781713131959281877052) (lf 1925315) (lf 1925315)) (lf 3277113)) (node (node (lf 1548449) (lf 927836086473424940) (lf 1548449) (lf 1548449)) (node (lf 12819325087) (lf 8707601871202370748430) (lf 12819325087) (lf 12819325087)) (lf 16040960235) (lf 3244399)) (node (node (lf 57727112241161) (lf 139654083887216) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107132035271) (lf 936853186835775550) (lf 128107132035271) (lf 128107132035271)) (lf 1153054011597586640) (lf 1144021519279570988))) (node (node (node (lf 13355835527) (lf 100065759117336) (lf 13355835527) (lf 13355835527)) (node (lf 7583834161) (lf 846764700003172360) (lf 7583834161) (lf 7583834161)) (node (lf 2023623) (lf 855787287454646320) (lf 2023623) (lf 2023623)) (lf 3293453)) (node (node (lf 46730922074131) (lf 105564391079976) (lf 46730922074131) (lf 46730922074131)) (node (lf 34638576115755) (lf 846766893925957644) (lf 34638576115755) (lf 34638576115755)) (node (lf 6778560549) (lf 1153051262549065832) (lf 6778560549) (lf 6778560549)) (lf 3522881)) (node (node (lf 106113677910169) (lf 12214501430) (lf 106113677910169) (lf 106113677910169)) (node (lf 1441187618913452080) (lf 765693303735009300) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 130307833233580) (lf 3187075)) (node (node (lf 828755251310133384) (lf 9372026953419035902006) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 99740291179273090748661770) (lf 140753864228980) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2007282) (lf 688163))) (node (node (node (lf 900803497552822404) (lf 9371765728147973521432) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1499191) (lf 846751500763267080) (lf 1499191) (lf 1499191)) (node (lf 679963) (lf 140753058463792) (lf 679963) (lf 679963)) (lf 3408159)) (node (node (lf 12282175639) (lf 1144006672785244200) (lf 12282175639) (lf 12282175639)) (node (lf 1423172670715281452) (lf 101158828245004) (lf 1423172670715281452) (lf 1423172670715281452)) (lf 7449927751) (lf 3457359)) (node (node (lf 10773348923200854310916) (lf 113262583201856) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 581699) (lf 882796797167697958) (lf 581699) (lf 581699)) (lf 16175194347) (lf 13087473688)) (node (node (lf 8633913990596238000266) (lf 105559559340096) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114912858267791) (lf 1044925280483147812) (lf 114912858267791) (lf 114912858267791)) (lf 66528306077753) (lf 107214598144054))))))
set_option maxRecDepth 524288 in
private def p22859 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2a241158a8b06ae08b41738189035a3494122823d048233dc53b8a911a8f09846ac8cee9a3f33bc0298a911a3e065a0ccca81033228f41228560833306240ec8a9515022a642cd819905aa0b9c0b68d47122616ec2768541031e00440ff4d47831207645408a99033208ac1168a8b152e16ec51e8d770312076454a8a810b360b5417c818902da2614162861904ee172454d41998312351c69281d9152a2a0454c859b04822a440cc822d03ea16ec4ba41998312076454a8a811a8e2a642cd8199150e0b9c0b6890512260ba42dd85bd151613b41a9818f120e010c1b881429a8f09146924d4389da156a692ca4b150202cc51e466d8cda1d443644d1b82a229920ccc189039a29dc0cc82891522349454041999a8606240ec8a95039a29dc27e816705ce06b4540816d04ce3534132849f094e171452880051536010c0cc84f1031e1a541168645152e28f439a859d1a35350e0c481ad039a29dc0ec8a9509fa1ac432386971a67059c0ca81970512014c548824114950b9e5408d5f15020b9c545821d1479347e2808d8499df059c1428195032614040298a99048a292a362c59b0a3919e62ad8a9d0b2a16a42d88a99152a17fc68f42e7950219e451e8201072629440c481ad150205b41038a7b0a82063c6b08d4303fe2a1c16a82e702d6034c54880b31496091411e8a9914ee14041448d46872705b4677418982da0e4c10081890726357c5404679952e088451e43939a662a6c1c98a8b0c322a5c2768393151634cc54d8d731b06004c51e8a9d0c322a5c5448a8102da361c2e085c50cf22a1c548827b06a6062416a822d05fe1b1453d4d8787262a2c6998a9b1b0600ac51e80471526010c5288a9d0c322a5c21f8a8102da06241168a7b02d21b146c48a911b0e2a1c06982dd01ce09ac3348d8b8ebe1aba6c4c35305b20bfa6c3cd73153a2a241b38295059919e60b685c10b8a2a1c14a82788cb3045c32c86789b0b090c54c4d7b8d661d44351418d82da139c0c64d739ae634cc54d8a81153a361454a85b1150234cc54d8d83008629440238a93087e361454a8d7309da238c0db8d7b14ed36160e585ff11d1360e6b98d8189da35fe0b6818c9afb091c5254d7b8a1214ba362c08d02d21b14322869f03de14cc29e8a990b5215626bcc381073535ce1c98a8b1a662a6c30c8a969ad3092454843939a662a6c5408d691526136c1c984e709da2a5454b859d147a0fac485822b14f6359e29c81691ae50e4e6998a9b1ad22a4c26d837d02da06240c6822b046200ac0218a7b147a2a5c5288169011a14e41f5843f03de0e4c34f875f0dc534ce0b684f11ace34cc545822b031134ce6b38d75045a34cc0fa8a3d152e35a454983eb12d934ce6b38a3d09e22a040b682d5031a004c6998d77950e0b5c54882410ac135d62788d7182da06226b3c4f102da062453d8d75152e14e42788d6702d235a451e8a93011a0fac26b8d709aeb29ec278816d04622a2c6ba82d505ba2a1c6998013031935d651e8231151629ec0b48a811a9635d41a7835706a623745448a9106720b326baca3d04622a2c0b48a8104b6352a6b9c08d07d635c2694c16d1a5134860b68d209ae3155439a86450d3e07ba6b7ca991adb0934525473994f606b40e681d914ee2a5427e81951aa207ba329c6530e7135ae3af86949ad305b402384f30319359e54b8a810b2a167467b8a950a0e14ba6b2c7350aa91a6632586989ac7357429c86a70e5712ac329872a9ac30804540816d0022063c6afca3d09da088454b4d1b8aaa0fac68d8a929a5734ac53d4d5d8a7207b26aacd551501356e1308d598d2a1d7c35441a9899200a40d484c9005217f4083c107054d350e51e8011150205b410e822115162a5c1748d429aaf05b427885c9031e004c13c4d55947a354e046820703d5354634b8d4f8ec21a826a6c0d304c9352e046821105fe07ac69e86c49a9305b40c74d4784ca1ac432386970329348e0b68d229a8b0e0402384f30731350e2a081fe9a83059c0ca4d3f82da139c0c44d3d8ebe1a7a69dca9709da063a69cc6970ec21ac269bc00504d1197e389865e9a6b1974373c7510dcd34ce2e4827a830f05b40c34d3182da011c279818a9a5f1d443464d2d89b200dc0bf4d2b85d22a2a694c4f10b9209ec009818e9a4f192c39384aa9a4b090468e4d2385ca348613a8277002612c40c74d1f89f2147268eca3d0ac302cc525455d8aba12bc2b04ccb82d2014c0cb4a0d8ee219f2504c5c90bc110ae2158a09141610445064a09884a106c5044877856a0afc43b4c9f993e32e41a88cca885710ac20f841514211b6e438806d1329116602784fd032d0f560f281df09ce14b21e3c35d0eae1d6436d43bd878e0ef423243d187aa11641e84d1b870213bc1cd4d1982da13cc0c74d1788f604ba68ac7171a271d9c38247018ece1c5a32bc6570e01113e22a844f0c5134460fa82509a1f0e9c2034d0d94ba29541418a5a9a1717ec31b824505e1342633e87710ce1341e24781370c2a052c098c6290d0a1c7c3bb4129826211740944d058fee1fcc2644d0388f20adc3024d0182b6055267fc31319f133f62448467092933ee4388987055e259267cc0f9029133de54c8a970b322a0267ac489085a33c2679c489084633c6239849099df010c0c74ced82d20b640f64ceb81b209e2674c16502f5) (q (ReplayFast.packedGroup 6 0x244a1a6c19914f614cc29c853d152e2a64276834d153a128e2d4855a87ab0db454e434d833229ec29e8a990a722a5c53b8189031e076454a84fd035a08c45458a3d011a0a1c548824d149615846654287833229ec0b48a8105b20d4c6a5427194ee06240c781d9152a13f40cc8a7b02d206b454382710d42191c34b819519960a245258a91050e2a1c53b8189035a066453d8169031e076454a84fd04e21a843238697032a0a245488ccb1496065c025873d010e2a041268a990b3615d41f98d1b015d09c653b8189031e076454a84fd033229ec0b482e7035a09c416f8a9109ee066453d853d09450a1e1268d7284e305a40f681eb094e000c00481971a7209aa0c7c19914ee29ec0b48189035a2a240f284e704e2063c5438283032a1a5c32386a10d620a1c0cc8a7b02d20b9c1c98a5101a609a425384f6850f066453d828d0e4d063e1388a89033229dc53d816905ce06240d6828715220a140ca86970c8e1a840c78d5505b22a2c1188a3d152e023429c81ee831f06240d68a8914ee0a1c548828515020d540cc8a7b02d209c40ca86950c8a0b9c35482610b2a1a5c32386a10dc60794273816d0f5e063c127802b008e010c2838a3d152629441ea808d1aa60eac0f782d5093a34a41c8843f15350b96173834d120d0a1e1438a8905ce0b946a389068a0705a434a869f032e127e00181ee869b0cb41938d2085cb2a041a7835715160b94184428784e22a240cc8a7714f605a41738189035a2a0424f8a990a7a140c0ca8197199609fc14380030096292c0f7869f0d42191432386a90e7a15ec1a783571516299411882e502a233dc1a686230ae515ee525819914f62a6429e81890616021c0b482e7035a2a041308cf704622a745458a3d14ca05441b480af116a0fcc2bd8d071a95140e0cc8a7b153214f40b482e70d2e191c35084f7851a07ba252c35704c109c65448a7704e20a14548850109472a6424fca81049a3472138c19914f609c4146c08d14790a2e1268a9084e3062453b8501153212840cc8a7b02d20b9c0d681ef0d42191c34b819300a6292c1268a9114ee066453d8169031206b417384a103de1a84323869703260154029804b0d3e191435e86a905162a1c14681810a022a64281850509ee079427385111512021c540816d1452289c1aa826105860b0423c8a6508ae1c2c386865b0caa1d1437e83fd153a16842a282351abe0dbc014897f12ae09c42c684c8851b29dc2808a9909ee1294250849b031207942738a89033229ec0b482e7035a2a0424f802b008e010c51e8d2515262944046824d051607bc5488a870d3e0d5432286a90dc609842ca83d507560e4421f8a09153502a66b68a90810f128c043828d150e02a400f8011033229dc53d8169031206b40b681d9152a063c27e84b1032a09fc13c44a38152004424fc18902da0794273818e810f02a40438011033229ec0b482e702da127a146c0a9010e00440cc8a7b02d20b9c0b6828d093f1a5c32386a103de14e469d428d810e0a2c0548011033229dc53d816905ce06240d68a8102da06540cb8ccb04fe0a0c144800514962a2454880a703b2093454a8a990b3614f40f7869f0d421a8c32286470c961aa439e86b304c215cc1a78623069a0b5413585c5031e13c454d428b833229dc53d816905ce06240d684a1094613f40f78a950d421a8c0ec86470c962a2434b86b3051902a6043819914ee29ec0b48189035a02a454387270d421a8c323864b0d2e1acc14584a309fa2a540ec8a89051b0a0c69b81928517066404380a9150e1c9c351864b0d661a84323873d0d2e1a7c322872d0d5229dc53d816905ce06240d68a811452289c0ca8197199609fc1418289051a0a2c002805714962a2454880a703b2093454a8a990b3614f42b982610c460d3c1a682d504d6127c2e2851f0a3a11d422b86050e161dc43a94727833229ec0b482e71aaa07bc16e8539151608c454b40a98332358c11a80a91ac62a2c0c48183010e007c0cc8a7714f605a417381ad02da28f42b08195032e332c13f8007149609d413c82d505e212f42e085c903d6093454d86a31532192c29e87270956133c26d8a951526351429585588ac3066453d816905ce2a0434b86470d4235540f782d90a7a2a4454c824d0ac102a66b18a8b010e066453b8a7b02d20b9c0c481ad1502128427b850109fa07bc54c8a950d3e1a840ec86450c8e2a2435486cd06ae09842ca8d77152e14fc51e80b3149602a412685931522188c16c8285064535de0cc8d630a8a08d26b1c189010e007c0cc8a7714f605a417381ad150228a45138231152e14e40f7869f0d42191432386bd0d2e358c13f8739032a064c54485010a0a140c02980551532292c054824d15220d5416182c108f22a74532845706de1c344bf86550dfa0ff26b1c231152e06240cc8a7714f60b9c0d68a8102da09d413c82d506020b942e085c915222a6c26a8d6309fa2a540ec8a8906aa0a144ab4d6382d2065c0038d629ae714f454c4d6194ca0dbc54e4d479ac22992115c643001906661158d7309ce34941228241152206642ca8cf70a82156a0ccc1891ae6074453b819915120b9c0d68a8106aa351a6b9c22b03322a241738189152a079411d819d1522240c1408a871aae2a6c2ff89149ac30da454e4d5f947a2a5c1c08a9307d61f62115ca810332) (ReplayFast.packedGroup 6 0x1d4434682e4806f00dc1188a7b010e29cc17281790d12292c3af824d05b900de1188a7b010e00dc539423180162a1c0438a7304862a0454c85011a661a543af8689069a0b92005c08714e605940058a8915020704254849d0d121d7c34a823114ee127c548829514f6090468f8a4a852b127c548823114ee12a424e86890ebe002c544808714e62a040e0829502f235ba24fc23114ee12a424e86890ebe1a7c34a800b1512021c5398a81038205941428cef032a064c53d84a1093d08c6254849d0d121d7c34f808714e62a040b28a3d0166292c125823d153229ec29e823089530e6c540449d80162a240438a7315020704172449b8da21d043524231811a07ba117c53d046105e60298165093a065c24d84a102f208bc118449d82ca1a5434b875f0ec21a243508179093a08c2175c7410d9508c604881ee845f34f434441998e261baa0c4cd6b0d11036e0b2817e819b13a42ee406394a204ec532406189fa148201bc20d1479006e1be843f0721002e540808714e6002c0d78a77035a0a5c0b981c5152a14240d5806100c6006c13c84b10b961194168847b0a61002e5408173010e29cc0b28199052e033416a850314f6080c06d8189035607541758a95006e170411786890ebe1a7c3918271001602441188a98845f021c539816502f100de0438a73040605cc0b28ceb045e294454c8037049605ec525868901221d7c34f81ea8313021c53984b90a16142454c8a9509a608ba06dc2d500ba062452585c901b62a6a117c173010e29cc0b282030a7a07b435187510d1a05ec01b8ceb14a1062614b8173003609e206dc08714e613740b28203012207ac35187510d1a05e2066c199052e05cc06d81890199036e0cc829702e612e413b40cd9502066414b8173010e29cc0b281ab03aa2a54269850314f6080c1178a8b04ee09d42e080cd01b60364528803702ee1a243af86430d3e1c8c0058a990492092c5488159149602440f782710952003417380a3153a0db445a42e7861e0c34458400b8a7a13e4005422f810e29cc10182e70d121d7c34f822f0122292c125824715322a4429e8cec8a07066411e8d24845f021c539821702ca07bc138853d05b235a454c41999502021c539816503321d7c344839b05d608bc0bd42eb810e29cc26e8a9b0b920baa1cdc08714e60d3610c8a3c85d7132c2ee42e7810e29cc10b82e5810e29cc0b28177010e29cc117c0331479066653b8a81033208ba16eca99052b140429e850283331a7c34a808714e6059413f819903261284280800300a62a6452582dd03de0a5216ec08714e6080c14ac24514f508be53b8a8102e6021c539822f04ea09e425884bd0b922a6c16e808714e6137416a869f02ca0b9453d82eb05d22a44545835302f21a2c3b086ab04c20a542ca8a9703ea156a172c69f0d2a07b40f584a10006065a14ac2d5010e29cc0b28d5d14f60ba430c8a8a845f1a7c5408173010e29cc0b28013004e033406c8a51006e08bc14a82770962172454d84dd02fa1a3c3a0866f01ce10fc1cd8a92852b021c539829505bb085c1018d2a852b0b540438a7314a200dc0b281ed14f60bac1748a9115160d4c1468176845f021c53980d914a200dc34f869514ee2a040b2849d094206540cb800300a6292c11782d504e229ec17582e915222a2c10b835302fa0a36346828b8ea20a1e36482fe84e3059410181ea845f036452880db003e2a040b982770962172c1388a97010e29cc01b8165093a05f434587610d5614cc1178a7b0a7a080c54c81eb049a2a4416c830d06320c6c545828706da0dac318815511890a1e45a8d01059d08be12081ff152208041178a8b06a609842ca855884e314e429a8a7b048a2a620ccc08714e6059413f829714ee06bc0ca4189803609d2054c0630355021e5408189035a0b9c0cc8a7b02d2021c0e681d115122a540548a8b06ae09c454882d91aaa1a7c32286a904c2166c54c8a3d016608c61258a4a81530624054808703a22a540e68a89033229ec0b482e7035a2a041188a97147a14e42ce808d03de1a7c32286a904c20d540598d7d152102a6043819914f602a429e8a9904963492054c189010e07345448a8104e22a441aa80a915160b9c6b0890684e3021c1238d24801707bc00584aa831f1d4439840a99502062404381cd15120d5c17b819914f60b9c48380a9150e0b74482832705d902a65408189010e0734544835703a22a540cc8a7b02d20b9c0d682e515220b640f6819d0d3e355c3228a9b0d521cb426782610b36167454c8a9709da14fc33c408784e22a2c54080a914ca0d4c5488189035a0b9c0cc8a7b14ee063c0ec8a9509fa0d340438169147a02340f786a10c8e1a5c39e81971996012c5258151050e2a642cd857507e602ba143ca770312063c0ec8a9509fa06b40cc8a7b02d20b9c1a68a3d011a07bc35086470d2e332c5258a8104e22a2c0548353051502a61388a8b031206b4173819914f629dc0c781d9152a13f41a685030c8a1aa454082610b362a6451e80b3050e02a2138c2e7031e0a3413883d5120d0a360c481ad05ce066453d8a77031e076454a84fd069a140c322872d150208c454b8a3d0b3a13346b3851f15260eac6a2427184e2063c14682951a450a360c7819905ce0d3453d816903122a04548824f0ac20a3439c4561862a245c2c384f784be))) (q (ReplayFast.packedGroup 6 0x340a67fc48f19fd2a662178a988cab057432a45dd82e61772504c4f114110e561c08394831705b40c541ab82de06aa1cbc381072d0e661c0839883ff05c40ff427b82e609ea13ec17304f909e60b9827884eb05cc13a427782e609da675c17319d5342e19d8a7a865f05741974d09820a0d140ac4cdd8842152c66e4cf1828e120c1fc4a9787ae0fb238fc4730912045c34a8cf08e3b11cc67e86598cb21c8233ac7270c09199e07a829287ab199c3b5407189120f5438e87190e3e1d643ad867508f20afc0388519152d1256244849499f311c467c4d07856a17b43024d0185461872545c0f1151533e63b2861c99ef123c0788148815302a41ae46f58eb21bd2088c69502212a5e54b81169533162454c43bd891a0ef2677c40d12810ef630a83bc8edf1dc4246876f0c512a6e2c38a9a99db06543044ccb8c2a123418d85f30c5109c6138844b089204c25d6c4710c2a0c741384a9d8bda1822004c34900112a6e1a58632953302b468744438872110a065c06f0195289e2478a26952f115430443b5870e0ed2327c00d0e26193a352c48f0d491c2607881148df701ac08b46e1891e0c7c67c465b874e196a333c71f0e11164e37086668a0f1dc437d41198a0e164a088c1190896044254ac72115271b7c1af47498e961d22548cbc506a62ef2545c6130bd22a1a0bfc48f02fd1d9630282a385461d920bdc30f01e20d640bd829a95130cf46858a7a950f0c74098c48d02612a0639c860494f704140ac4a778bf60cf40048a738c6e161c32046d18912183436842a38ece1d52150c2a108c60a8a528c0f105111ad635a8600826304c40a44a4b887217542224a3d85f20d62514c33d00110ef62f483110779289e0a4817b06b91d16054835a8e7b165c30d47399a261d52132c48908e20992361c33506e51ade3b386c28cfb1dc435b46778eaa181224cc4890ea61d5c3ad87710eb21c7c33e87190cee053424c80b9022d1cc619a8bc48e4f13a43a9470b8ee21c2c22b45f98bea17e4264434d86260d3432347058a160d72380c48509510d3633e82f906991b7e37086de8a131c7417c85088dff1d2c37f46fd80da045a375c4890bda185418d86d18c5213bc24a46cb8686055235ec5150c111ae6192830306e5124623784270921129e19c82ef05e209bc25346b588a20ee2359c60d0951044e22981128d6311bc21484928d5f0ca40aa458d8dae1b743b8871f0cfa1c742c681488d4b0f54078872102921a1e37086868d431d6435c469f822a1a5638c868f8eb219d2346c54b19c905fe0bf81488a1314241ac46858ece1d9430f46798dba1c7c38e849487370c541cd84e2815302a43b7465b8b0a100a042c0f50632021232ac33702a9127624e867c810b11cc2448137010a0522325c3430c6d191e07c829a8c8b2eb41ab8b9a8c871c7c38e45dd81b209d2042cd090229020e2c38634801f020c00780848b1b112c24a457b8c260be430e45618afa16042644271891a09c224ec7710e290cbe197849c84e3125438a87710cfa1dbc13842e5891a0b92144c46d08720a22286ccfd06b2142e38e85098e3e1b72281c60d19fa12a4277c71509d31dc43b744e3891a17cc18a8628895312342f9831f0c51129e0fe84c8893f0cec24ec10502a90f562398494877b18a41cdc76f069b1dc436b835885cb018c146876508921d9c38b849485bb03ac0748028853f08bc30e429d8ece1d9214dc48f061e04dc0a442958872119c2228d1519f90a36246860d00c618a4145c7650ece1dca144c445022a1c143b3867284e3052422a862884cf0d0431842658c3a1254117c7010ec907b638f8684832b1c7438f875a82ff0d640bdc67d01531dc436b40638c1a187201bc03b02f5002e15e8479022d00262fd8630800b05bc28680a88003021c5398a81069a0654540800b150e021c5398165000a29dc0008a95038a0b94344875f0d3e1abc01b826b001209c403140379502021c5398001152a071417286890ebe1a7c0028a77032a059425381ec8003021c539816504ca000426584e502fe00ec549400184ca065401b800083db07b4031c22f14f500060058a87010e29cc0b2806304d600040bf84df09ba2a4c14d8a9a80c7002c54385c10b8a177454d4037950200dc548806315160d4c0ca828b0d65099601b8a911502018c5458353032a0a32118c75b03ab1c7c33b4063832a2a0401b8a9100162a1c0438a7302ca0754544828103820b94344875f0d5e353403141d580162a1c14a8a9b0b8a021c53984dd000a29dc0ea819504ca0754284800b150e021c539816504fe0a7414f826704621ad4549874100760b72132c3d505990016540808714e606bc0058a87006e2a44144819502ca0b94344875f0d2a1abc0c9800504c90b76347817e853713bc2f1429589c6178a124c4e10a5d08c627283bd0a61065654080371522002c54382df14f60654117c23d1a39065601b8a9100162a1c16f8a7b1502021c539816514ee0a240d7822f1496091454c8501032a1a543af8689147a021c53981af04320b92117ca81010e29cc53b81af00162a1c01b8a910512059402981930d2a1d7c344839b05c905f625e85dc82f305940be4037806e06b40438a73150207040d78a8914ee0a6c54e8367059900de0438a7302ca00dc53b823b0492091c5408a7b1532292c101822f0d46) (q (ReplayFast.packedGroup 6 0x229c1d682d70a3e171c69540a1921e10e4078848919fa1c5438b87191a260a7437c89150baa346422280e101be181c0508d21093102861be8a0d0f7a0284499460785aa245c24cc5e900c61c2c302860105fe0afc26884fb075a0a2628f818f0d910036483890b001a241c2fd83310512244a1efc2c506e9028609b8613028e121c30d80a1014a028c29b83e107bd0a2631c8082801b0574006885710b2216c42088510c7233f438a8a0d1b0e3754429400d82ba003445588a91b5e374c452400d9b52123c078800d0512251c490893b129e10e415b85ed00da175408b86710ce607543858d130eb611041d68606851300340788da90512252c49c8499123d0a264918dd705111266214806d056e1c7a144c0f11b8e249c214893d0932246a006c0f1091e36a41d5871d0f6e1ee44a689471242253c21c82b70bda175414480e101be375c49681370c26361c33f86811a261bbc37c868f08ae1104303811700a2196c26884fb00d6250c28f83dd0e1a003238ec71d123e25246eb892b1b92125238ec9231bae18e40788dc70816106438e88d90a5616f42c28929128a247424cc319056e12643a8471d80d61c7415f82b31249371e24987150e32283437c8dc70ea2240a6ebc6391bab0cac4a8c5870c65248e49189511ba71d446e8c19519f9249e49384291259373e2c28634893b127467e42318baa08c26e6c2ff0c3d372e23181589b43368417f4dc9863204dc38a8a0d1a3d371e6d78925126204dc18c8cf68dc31aec35081ed0eea1b826e2c19d11b1370e09b831d0c2a09c26e0c5e90c0914a60ce81e080eb079403a80790051148e2918529099136fe328800c9217242c4874dbd80d60afc38f490b9b52213c488890719fa10b438a8717141a0574451890b0baa2452485c0f11a261eac3d78441088a00e406f82eb121536ee0cc838e85d71b5414e82ea9b7301ac6d882bf0eb636de0ea81169b6b18342f4861b0c02165c3134db399fa1c6437c860508aa1c726d8c2bf0a2e182a6c1c0a51b060fea175c54b0c42186c24284810c26051c1f782ff0112028c1754daf82ba22b2452c15d114922be0ae88ae9b5b07f41784dab814a051a6b9c1371ae536a66d4885708e6251a6d4c46d08ce21626d3c54b1215369637686928b1f31d421f8b648b17163c2c584c8826303e40984da38c26121a6c4cd89028d368669386c89b3f1a1c3ae4d9d8eb6366e32184949b330e9c2014d9789020fba6cac76b1b27190c24b4d9188c604b2221c467083a0e1c221474d8e9a11126c7c0a7015600a26b2c4ab1ac91ad619e863680df01bc28c86b49af31cb428e43df87be0032279c4f31af104be231812e9b1b1bfc38d4d8988a60fe239dc40f0e75361e18c81371a3d36161fe83fb08a6360e24181469afb117c2044d77950211126b9c31d19ed0f561ea861a9adf04141a28154877716443ac411387760ee421f81128c9b0fbc240861a85d70bac3264d6d8bf60d2431b4131826e04c26b4c05900fd359e078848b814a122a6b1c34b0c61358630686269abf11543024d5d8902189a6abc485091935563388701941a13a4370c7010dc1354e30685e90c4d12a625487271a0508c669d82311a0535362ff81169a9718546a3c5e909192a7615b8a9c9a8b0e1c68c4d3b81ea0adc08b4d378bd21b42699c39d07f134b628e8d2b8de21cba694c041072d349628a86b49a47183430d4d198baa33f468acd15088133c638a8a0d028d2eb627784948e9b344c38b84948887110c689871709250fde1fb85a10caf195c3a64a8b8bd221de306848c8bc7152c2d145df8bc612c42ef467788da175422282891a26115433b41318c2a0c64098477187ae0fe23b3c48307f11d862ea84931a2a1112327c64f0de51d7e27283988eb3067412941a1833a0a9a083c1a1020d1d5e11586688ea31754681474f808e34623a5c5150c151d0e0a38741941a1c54249473b87ae0fda399c19d0541122e2458cf08cf3122433c458d89121632394c1691a951c9609b8a8a8e4704dc5d646eb88e21baa32dc42f0cb51ac624486b0806f137c01b4713857621da22cc1bf08b11c460b48d528c530594696414b891e052a0c9c167032509a60b5826884d705ac135419782ce065a0cdc167033507be0b481ee83d705a40f541f182d207c20f9c16903e50e3e1be838e87230df41c843f989160fe2222c4390889110621c8440892f122424b448d891a18a20a7c48f029d051e2478146829b123c0a6462b891a18aa313c48d0c4d0ff624583fc87ef122c1fb43fb89160fea0bbc16502ed19263a886488de31d8437846e58ec21b92363c7610d8d19ae3b0866a8d171d8434546658e96199222bc75908ad1be63ac87568b8f1d9c2e346ef8ece1bba36ac7670df1121e3b884868d831dc436043df8daa0f7a328c6d50ca11c3e36a87428e1b1b5439946ed8daa1bb21d2c71307491afe3a086be8cdf1d0433744ab8ebe12aa115c75f04551bde3af873a8b8f1d3c2e344ab8e4612aa379c72909551bc639284aa890f1c3c24346ef8e22121a22bc70d08ad0f7e37b83de874b1bc41d2467b8dde0e92328c6f3074904e633d8138801b1944006464d8c9a0032324c649001934862f48a878c2a04dc54344918912124268fc0f90293123c0a44d1d88e6124e24484929a37056c07d81548c5b12343164d038bda) (ReplayFast.packedGroup 6 0xc644b943af80a202146e889b9135e0b144b0810b075e26ea1ecc6130c390ebe32a846302ba0ebc648410b8baa183468184a90eaa22fc14e815d0c3636a44ce8553122101466e882c508e601444b289b3021627042f9850311860f640ae86d1058a2594185831b124e25da1ecc08507b1042e042810b07b30dc41d7c36d0285042e028810b074b108c4d0410b9ba20144162896501ea11cc2498715141a141c0858595066a18cc2b183a50b2226aa1d2c3f31b06230c0ae843317a1042e6e8805113660b144b280f5055611cc24987190d1e045406f82cb0e2e1b5438f86db00d2019c2ef81ad137a14ac08589ab0b0e26f43f887f50b7215144d083d707da0fbc21f838b012e02f4642822b18fa13e46bc42eb885224f2085c42f0b0a16f2028c051075e374423982c505560d3c2ea8dd719fa19dc68c8db30f821f1438a87170e32038406f838500ca042c50684e90daa0a7437c874b1b6a182c4ac89670a220f44230840b0caa22c44ad854b05d6034630d809b1b2d01466e88473092a3744162895f01ea17b43f187df075e11cc15587150e2e1c6437c868f0d7a340c54e85cd0ba6144c08b8115133600b436a84890a96108402883ed07221b8c37484ab0cde1844073843d01a21bba028c47d07ae0f6438586f300a20e922a3c3ef07e20f643398390875f374423982c5075e257c59387190df2340c2a38a9c964f37442f3c4730929151e1d782c512be17b42e685d30a8e266c4c789b11ba20b144af80f508e60aac0d684950e2a1c5c38c85070daa1a3c08b85e7136a18e42f5836b06ca108c593842f134a0f5c6ec8b1f0c320fba6ecc3d701620fec2b18632964f31e405e8b268bd72e9c05e8ad88bcf125438a84e9131e26c43f187df0d66183431388bd09f2147c54c872d134a15bc2554547875e3744162895f01ea11cc15584950e321a3c37e43af9ba211cc16282ab035a33f438b87191a260a7437c85d50ea2181422084450c161f043e284550bce17ac0708547075e0ecc38f454789a2147c396872f09561b94308838f0a8e186a6e8c2cb058a0aac438886d10d6217c1e585ed0baa37443024d1f8c2a1dba230c45d08c20f4a24ec49d1a3d2fbe10d8bee9baf37446814dd589a633a40c481969b8f09140ac4daf8be61b426d2cda5071d36a61838142820304040aa4d77880210ca6aac40f1a9f0f5c1fd4ceb8aba3392648c3370c6117762ea85dc9503161c2dc4a518aba248e180892292971be4304491b8a96184c30f48d3815a055a457c3870bbb2a0422040858bba0b1404288b1058a0b2c042895f01ba0aac42f885b14a1021616580850bba0b1446980dd055622bc4a589ae915f17b4155891a91530cd41bb45dd859622bc19b815d02ae1954231810101da010c675808501ba0b1415585dd121e312c48145dd858a0b2c46988af010a057419b81570caa118c08080ed0086242c2ee85df01ba0aac4a7836d115218d2625c5ed123522a6454895512be17546488ccd05be312a454c5ed1236161c4d88259174d0216162896511a625dc45782cb01ba0aac3098085066e057432a815708c60404076804319d6245417d88a90ed626846a1c5530c3d22a64d9887108da03d406e82ab1151021643888c3010a26e2675c3070466242e1228636915f234c06e82cb058a0aac48588ae95af17544d7494995ae25244b34ad7944225e418c88c494430c6c18f88b2929325244aa494f929e2b5c5108c2d04462bba56bc2030432085c5794a2184160834580494f929e2fe456e821117cd253e4a78adb043a2fb24a7c207040a2b7a278c4f11a91252e435895f117a02144b84949863a22c21e5c471079524f6036871e925b13bc24943cb88d611e444943bf87960efc2324895912a11cc510492b8be61dbe3b7849291a724f4469890b8596037416282ab121624ac23884950e321a3c435895f01ea0452485c46b0cee24b4485493d91a60b2c06e82c5055624f40ae8948927b0aac16282cb01ba234c4a480dd05560ca40aa80ef127a26cc23689b9022a1a5424a494990e225944e089b3118603e42368d55022919d63068675091924ae4958892928f190c249493d859621c249cc605032a124a496c5e90bda21fa495c92b08f2242c4d7492b8bd217b44ee48d385960c0c06e82c505560cac17782f119d603642e580ed0c6218dc01e804306e21644122823f02ae078c28885df11a6230c49589aa91a7215c46985d5174a02cc56b48d391a611c424a87190df224b430485ed10f1234e50c892b11a524b623c86f90d1e182422a81149257029442b492786060dda491c327124307d4178491f83f21322457c87112ee25944e089b301ea332c23688ae923711ac485c5d51aed22be3ba868f022922ae2f689669153075408a48a58e4e332a42dc5d512c921666a786aa90af2a9c52280bd1665214e21684968f7b0c4c33c83588f7301ec16480ff1a2d1dbe3b787148f6f17543024791802201fa3c7c2ab06e9032603580c88e3b025401446fb89b6193a33fc0ad081119ce25586e28cb715046a146078bf6020a24cc60d0951043615f86fa81431c0438a400d9b52242c006884f1222241c0ae8489014222a43c787911b5e22bc21c85d51a3217a43068cfd04ca1b4438a87170e3213a4689829d0df2189c222861b0c0a180426b8535057e043427c86070e16)))) (q (q (ReplayFast.packedGroup 6 0xa5e2388c9101ba0a5c305c42309250a5e38b8d13052d0f8614e8d1308d6175422083e10c15345620e83871a2a124a03cc8c100f226da690c5910c6d2e265fc863680f301e471d499389d22a2a14bca4b136101e64378471092a1c5c14e81bf01e201e431d8d2101e211c424a8717053a06fc24782d5052e08042ef8e391462331c71c8471092a1c6434786f90e2a13a44df89b105fe17a4306810d180a34ec364870b0c4e18041c5818f09fe147a14bc55d0bbe38e4489855319c906fe17b8303060e06fc4ba41fd8aa618820dfc6130c3e154c4894079866203c423884950e321a3c38a8a0d00f204dc0a3809f014a04344d483bb11cd01e619880f108e2125438c868f0df2177c71c897514520bbc03c82ab058a0dc414b8603022e2e240df88e680f30cc417782f104da09bc63481fc809301e402441fd9c72157448985530bbe328c0fe89b11a76264a71fc471092a10e460285d51c7b1c5c14e8715091e04dc309848707c30f8430d4e3b9c6611c424a87190df2258c2f686051c7317544d84e3781e20432068c29d0daa154c0684e3588fa258a291c479022e1824032851103c907f615582bf11ce1fbc03ac171033a07f40fd852300e938ce43782b712c538c63848e2f8d2a179a690c9751a4226fa543c0f1150d05ee17c817a9c57096c12b88d8999f28342748e2a944f04dc1878a2696d7336c5b5843f199d38b613d82a89c570c5c714cd47090a33da331c0c70cc62834274814b090a351a713c479057a18226c8c2a30c35353e2c3834704a531a61a08c5893a317b42f489d098c317544c04c59860a2482629c1ff095e3522623c54f0b452c36586843f15710f9e57f83e718a530c66188221040e311a618cc73042a30c25a2cc53168a0fd462c4b6188b63642377cc6118d210fc5b04267868229cc133465788f604ac096807b0599182e21c86ee8b4b353c32b85a48c07180c224860a9b3316246cc4da3826e368a1eac46b07a906861a385fb01fe0b240d0428d8bd20c5c1464e1f88e2124c38b8db1853a17543b080dd1c3d343e2c48d0e9a8b0e1c2ee4be98bda2fa2118c5e90461043623c810c9a7711bc6a24d1988f236c267cc54119f122561e58894980b119c68c4a9d88f22a722e3c4791a7510ee21d85c68ca30dfc328467b86fe19ea357c60d09c5059607d8c04806f059401b415f81f6057a248c6150622351a138c60d062e09c2213c491084e1c6c3a485a68beb18e41ba415f82be1aba2b0c5f50ac218ca226ca0d091e184c14d8137089a121a3b2c5e90eca018a712c3d718f9388e17c891a8c8b19141a88353172d38862ea87e4928f251c3b54e1f8c42387617b81428f7738742a585530f753876414854d0f65386e181832b05dd38663b9829d0c35385e1c385531641385619a837888d311a423a883287ab17541ea4d058966130c25f84bb1a09384e2f48d1e9c230c74246814988aa0522707c06b0e3d05d60ba87a5044a082a61ece0d187a086c6154e0d8406083c62b4e0b8bf6382a5fac42d17e9382e07f846497db2fb40a44e09820a0a9a411c82d10460e1c41a4e07857a0d921eac3d50889178e21285e29c0b158c701c5110b71380612c854d0b451d8623887609bff13bc6654dfd8e8205326fdc4850d49229623c88a51539160e0b0800c8aff160c2bf84c885e705cc0b882f288b3059c22c4df982e207fc25f80289bef2a5467e4df58b8a09aa6f9c13719ed37c627381db007e062a6f7c5b1049137b61e6808080b7016c0d545398a7207ba6f5c5350aa904c62f981309bd3166c1304de7809e376a6f2c2851a81378e29e81ee9bc3166c27c851e9bbf014c6ed4ddd80b600a26edc501032d37662ca8bf89baf014c6e8c4fd032d36ce23384929b4f147c6bcc70d0d3934ae019817699d300bc6744cf989da08b42af4ccd806633a2648c1610285321605284190e82052a63ec39d08260fe2626c0ad1a152fe629f855889cb11bc24943c996022fe41138c668733010427283c907312e565ca8c6b1877300c1118b0e972b1ea46078219163d1ea610b821d15c91e9e06c827c8f4b1e943d38af3041e2b7a3d3c21517291e9658d8c0d041a3102105c20b0422088c5f8420b95f2082c57143d38a22007400b83810f4e1ea403e83d30a2a1e92605cc3b189a304410f8c0a989b085c10d8caa98772fec636822518bd30a62c98720980b057c0aa4bf59b0e2fb6233874097d30ad43f14b95844e2fb2593c05105a124f64bb83191185249e05980c10e850b7e16f8b948fc711c428b87c599da12523e0c7c10f8a31341018c048f8b08241078bf48f8330ec614821b17d11d2e2768d708e4f108c216888e8de711c424a46e988ba0ccc0aa46bd8c2633e2339c473085201b424986951a7516fe2df84010b7119be695851e895721cc23ec4710143028424a404d805a33dc0a6847f026a04cc026845701ce0dfc3ab416b82ce05ac14843af8a9a369a1b2c479022908c630686050e4e189a042c639066e0dda028c0511ba226bc1628961137217541d788bf010a042c4dd82cb0796177c23e836b06ca0dc4118897306323332118c63305e217541188c89016e09145ac447d80a237444d782c512c226e42ea83af117e021408589bb0bbe11f46818bdf0ea60d9c31c8a0d136e361c4b982f103ea24442ae854d17b511f61b083031786) (q (ReplayFast.packedGroup 6 0x51403a49198c32337a0bec4af02f91a56306869490f3152c5ed467797622d740878a68834f0d3c0a2807510f2177c0d3837100a22b5c644825d11c9069e2ef834f028a01d42a58677034e21fc253c37515ae32a433d8325094d069e2ef8879069e051403a86770c760dbc1b481a70a962b5c651867b0bf6109466d8d210865069e31d855d18d21a0431d81a70cf6040c089c11310d919ee33d886c82071a042fd819d05420a9c081827a834f2b5c64b8c9b0e12322c13b827b0bf6040c15381a7033a37bc650851711c9225e2c8843290ff0c1c56b8cea90f319dc1a7814500ea152c2ef88791b52157243ccad717b521d60788daa8e130b5c4b947078bf618d2253c30b094e0cc438186130c361d8c5068df31b0e21ea381c885056e2712253c703090a04dc30d84a713f11c0e38187630c36184c30689f88e0728342748cf71516226a34ace1915151a0625884bd0ab119ee15b89608cef0d3c0a2859500e919962478da284a718e412946078c7238522abc40f09250d9607c8cf3056e1a541b2455189da3522292cd910c0912a633b8a22875304dc30983a882270afc4724075822622fc03a811300f221b415b827f095218e459385df09eb2b5c65444a99376183456b84a885171a04347810c80eb044c45f811310da044c03c807512c1094e4b989bb12220c7414541d5866218e41bb40759c6601d44dd872512e501d603a8e33137607542f48252871b07d4127425388f22644118cd45135d075623c82ab057e2644472806d033a107c30685e915ae26bc1c384410e061c1c27486650c4e158c27a407580ea25cc3928e33137501d6181887913762b5c2f480f108f201d4302875b03aa043411882c511c908c64d7832508f217543f688e5046206742b182a1049e09bc2ab4075864a0aac15f87ed11ca0674150826f04da01d41784183812a094a089c1130306210c6e988bc8307044c03c818308e2143c1c684948a1f1754435438d8e2a13a43598a0d0e2e21cc21180d11b0e213c6348860830711c415b8cf30e3217b407c87150cfa05ac50680a108e20adc34787090b8e1be407c85ed09121d4402689b50616060a144c32b0c6506fe21c844508821c2c069838d00ae1414071866b0cf5060e31c89508227044c03c8183116e34ec45e411380f2060c089886b1a762192089c0790226060c67987210b261c542748a0d1c660a242f481bf0c1a189c4c78563083a01c403688e3033a0b1427a8d7312e113d619286b904a6093c04f81f5018a026c0064289936a34ec4cb41138aa2044c4af41838306210c0c188b1075638cc1448613117a23142ea826505f63912144c8bd118a17546798c0507160a22253c9930ec50ea61f087731515068e2ea8970830721d40c181a283f310bc68741a38346218471f886a834721e443981bf10d5060e43a83ab03060c0c1838cf30e2e0a740fc85d5121e23fc4b8418390ea33cc38a8a0d0756060c0fc85d512e235cc6f981a30616181a0fcccf30e2e0a7438a8a0d1c66068c6b981f8834733cc38c868f0e2a283444b8e3f12f1060e67987190d1e1c5427480f110f2060c0d18e210baa1f844da810d0bd2183447186270a56158c253819d0bfa0ea428741a383060b546798717053a0eac0d181f98c1a390414441a399e61c5c21184f501a200340788cf30e321a3c0868879064a1fec3fc88eb058a14ac17782f104de09b40fc81f7099206a40d1818103c1060e43c832519e61c64347871509d203c41d584b1096614940c185d5136a04342f4860d11c6189c1628563033a0a84127855784da01d20c1c4cb10f20b5467987190d1e1c5c0788289030613d643c832519e61c6434780f1021a0dcc16288ea85131c5c14e84710c1a186c2a982888307108c08680d1001a155c2ef89b511d630140c1838509e921e631c8a2890eb0eac2a845618ac2020a2a8cb270aa221e42118471092a1c5c7218e3f10fe214443a863906560c1c1ba455188e212542a88e3f12bd15463058717053a154417b8303060e18842a989188c1717544af45518e2e0a74238860b0c1a186c2a985508c172554593860b12cd391e19885f48aa315441444e418aa2186a47fc61311fd06fe23884950e2e0a7469181bf1a763912089c06d02250a2e545860d051623fa50dc31d1a9527d6196837291ff0bec6a14897912e27d40788df3026e0434185814711fe027c052819d1c82286a722c471092a1c5c14e871509d212242ea8c0515161834031838b07c20b6c1444e438baa0342144c7190df21c5c14e871509d217a430680630c0a180431382ff057e13e41444e418b12094a719c3310c0f18e43034d238baa154c691487f90fe06fe2ea81be9c3f154c70f48a98c7222a26ccc55301360fba4efc3350be927662178d98938f0cd41ba460b8c720cac1ba407980f2182c4c280fb02be19544e389b70bda346c18589bf084611c43b7861512e9271e07d865502be0cbc68d830b13b2271c4ef84710bd21c7e30a866d88461dba089c471083a124c38c868f0dea34541c38113076e17fc229871e8c1701e44c289b71c7211c41978e330cda17b4302860b0eb519b61978962837f18342388489092a301471f82650e2e0e34689829d07c2292c30d81330aa60bfc33680e280f326140df8078852f108c5e741bf936e11c414b81bf1c771dac305c6430c15) (ReplayFast.packedGroup 6 0x1dd6158895e852f11c424a871509d2252c2ef834f052e29dc09d47538bbe0d3c2ea85a9059e2ecc34ac2b1057a217a2d4c5d517be190434a85a8852f0d3c4578bde823b177c01e8471092a1c5c14e834f0eea04743208bdf1c7217547118970823b1dd42ef803d08e2125438b829d0e2a283414b811d12e2361c305857a823b00f423884950e2e344c1a785d5180a040c1d48bdf070a037432b87530b6e269c23082f7023a01ec3de8bb3057623b214bc7750bbe00f423884950e421b7c3dc8297051a25c41e0c30f14790a5e07f847b007a11c424a87171a260d3c2ea810317be037431e812b0bf611941e0829691fb0aec478c25b06b91dd62ef803d08e2125438a84e9069e1dd43208bdf1c72152c4a58bdd027631a42ae4775807a11c424a8715141a23c421788fd12a21dd44d3c03d08e2125438b8d130206263e06e814291fb177c23884950e2a13a41a7869514522f7c4a5813a91e3177c01e88f111fa00f43a9c471092a1c5c689810301ba38743a94771881e1dc22d4c5d5180a2f3c5ef83e50c7a2f6c2fd833d0b5218da3bac95f134a0c4c3ba4951807a0bdc18287bd12be102c70f890291fb11c424a871509d2252c4af89b50626108c1a08bbe8ea711c424a8717053a1d4a3dec47105621ef2478c03d069e108c5e888af94ee18f23f5c5850cd11d4e2ea8621180a0f945e745a5861e0c4c4aa417f862603e40bf8c69121d0a3615d88e283db0e1c4bd41bf87ae23c2071c48b12dd00f656b803d03da042407189af06260ac42f6846b115e06fa071c96103da0a3407185a5007906fe07c85ed091e11ac30287530eaa283433e8d13029a0a4c14780a5037d0fde13182ee851b038c0f68951007a096c1fb828d0896289a1fbc7eb07ee27c23f5c0e303da254401e83f708d6096c4b9828d861e0a321fbc0e303da00f41fb85a5857625421fbc0e3067a17ec31b81ed007a0fdc2d281a111f916962b1825b0fd6161c2c88a1f1432145c05285a487ef038c19e85fb0c6e07b423583f712a3068447243f78ac6038c3f5858718d216444db8911134e145c2a783f68fd7104421285870b2228723f3cb0f150a02c45a6475986721d62146ca2708aa0a32071c9bb007a07b40848951135e1f9c3f580e292a311ac4d7477581f202940a646b58a2e01e234ac63d0b5e19a62fd86b48cc70ce462c403d807a260a1e3c2fd1a850a361e38604845731a442740e38baa123c2f483170c1a1a54146894b0ee61dd468983e10df2040c2208133026a181401c80e307d60f941ab86690cc6028c115494b862e2a2a34ac3170d2923c620883f89127177c5d9487f8682254243cc25705fa0d7a0fec2fd03f9193636a829d0c991e9e15b895687ef0f5c1fb47698bf60d1c31b475f8bf60d1c0414747884a026c2a783ee8e1306746a746d98c1a184c4f346a18bda0ac43024685857a1be434786a1153a340c703800b051e0a4c2e280d304d634e422c461d8baa18720bfc2fd0aa60d640bf86d9090a1a12246ca730c6107b6436848d0cf600f4167870912c207b401e8983062603c43a38c690682244417e8c928e8f0bdc182835902fe244436c84850aa61a120f6c7e7007a260c0f689ba891b21b4384803d13061f9c0f68a77137507b615e80f108f2123c2f483170c1a123439c87750eee1d4c33881ed0c0a002c08a85d500991ce650684e91c510fde2d083f70e8e11444a54709807a260c43689730e070af40bd4405895a288a09dc5d5136900f601e81610bbe04ec2fb4253881216bc202413b807a04ec16382ab04a6324406e89af18962582317c0ff054d0ea624781370c260f8209dc253007a05841d4813b069e0ea403c854b04a600f44d789730c260f5406e8c908753094c01e83a9064e18ba1d4c639091e1c0c18589bb135e0ea44b9470384a600f4317c16106e5094e12985df007a05842fbcad717bd13ce15382a10bee09ea129c5df007a05841a78ad704a601e4152887884a70c1c1818252872f011c2794045872e01140a145298a9e169a254c0430aa1129e06c827a8787153c12c809b16110a96183855c83cf079c18e831913b9079e4fc831f1389069e6818d9f1b0d00f656b803c82770dec1b9832b0c75044e1e1875e820711ac52540d780a20dca01ec1a7131e152c06e862f007a1da4309860d0e72035c1558371164e28a4254889a81af03742a587690c261ce42ca85df02262944651403d834e18bc09d898f0a9616541a780510bbe00f46728ca31656330431d8369190208740068239008619ec07685fb01ae0364152403d834e263c31785df00a204ec2a585950aba129c31d836902060bbc178817301b208b42a081f70ab212cc27081e103ce00f46ee41038b2a152c06e81030e0617ec5c484ed09c214a2081c5950276326c64b868102061e9c3848c8a894f0144253462f931e152c2ef8bdb034e03744c7862f0a961da430987390bbe16542ae8c6910fd1ce61e589f1110a23c452587391a311da61ea861b112623f43b486f91a3121fe2ca863b17bd18be0d3898f0a96165406e85df10fe32842ca863b00a20f2c183837306620cac317870318b6329c2cd86030eaa344c14e8a4b0c36184c4f8487f80a221fc1bd47038e06336c30983d513ad336e38182b70c260f544494ca18aba2f6a5aec5410ab1288e25b85589327010c076498f869e))) (q (ReplayFast.packedGroup 6 0x262c4cc80290b16061402440e785560dc430285e50c6101a60b0834f0b5211c424a871b0e920264181832b05de098c21680690baa05841a7860b133619a42b183a707b501a62ea80f108e2125438c868f0df21c5433e8a0d091e19cc2f682b7153a171c1488e3108b2144c03380690d2e1a7433580e7087a04cc3858147014a1942213c4191b0510260528d8487e3096429443db98d200321bfc2bf0fc502660b083db01320dfc238872709261c545068d87066a0fc442f43a784b2311a1bfc0f1013204dc1ed8161069e11c40a284950d4a1c5438c830b063228343478147021a027c1bf807511f20eec4ea437f813204dc0788471092a1c545068147013e1c643478717053a1c6c3a486f50df21a9418c830b0c260f6c0b0842d06fe275c30d854b07e214541d3859108110fc62fd8d2086ff027c086837f07e2158c6be863687e3152c2f185a1016e35321bfc95b0776238204cc16110c20f6c0b08099069e0514245409981e211c424a87190d1e043437c8717053a0fcc311834f085a0dfc04f80991a060fc42a580d10c3618846fd89d306450fc64e188ef02d70cc41dd4099885a03c423884950e321a3c08686f90e2e0a7436a87150cfa28342ea85cd0ba6026433985ed153a0adc2e3851302d601a4058896d0a960fc41be85468133027c1a7896d013233dc18588dd0776255204cc4830ba61754216854b07de02cc04c84270acd0dfe0788471092a1c5c14e86d50e2a2834311848f029a051c23f813502660dfc2b545678906152c2b383ed0d921b9c1c8437f8e321a3c37c87150cfa11c433985ed153a0adc2e3870b0a2605ac033806906fe36fa2b5c34f06461b34363896d0acf1214241854b0e8e37321edc161069e11c40a283db026e159c03a8a11111e106405280f10e85159e238842d09261c545068717026e05842b3847110d225444334567853a04dc0788147014a184c2b3861b0a9626622b3c5d513490f6e1a7814507b6122e03a89ee87b711c421684930e2e0a7436a87150a0e2834311834f0ad61e043c188811106152c4a883d707b6122c6c18485026a04cc1f783a30742159c30d80990b9a174c327456b88e210b424987190d1e1be438b829d0e2a141c5068623069e15ac052896e8ad703c40a384850ad6186c2a589eb1ace360c228873c8ad703c40a38133026a05342e685d312de359c6c1837f07460e842b3856a93af01b469249d38d9a1b1c17f456b8f92349c32786cf00d2171c19143db814a11c421684930e321be438b829d0e2a141c229845501f20fe41fe848309020f6c2b58c850e7a0c8c2e685d31a4e1b3a39ec73d0c01269e485824e87bf0cb41ef49518832124c38a8a0d0a0e23da49cc5fb066218d247bc3d7014a3622444c5fb0662373a35bcd830a0e1c5468e4515911227a40d389d2884f1454213445b8d6e1dca097c45b025d1ade35b82e291eb01e450048ed90c60afc46f48af8f8a2ed243dc2b1057a21ea3efc58d06b51f165d3835717791cee387869c89cb0e7427287150a0e1cea3dec03d11ed1ee619c8d108f6f17a43e247758086061a15dc2bb057a212a3b4c03d13391d760dc8de6895712ac42f475b86a20d545cc47538c8a2eda176c17302e20bb20d5c05d03551c0e31e8bb48d770c64352464d85ee0c1c30f854d121d17762ee875a8bef11c40a280750a961084249864d0e2d177632186f28b53051403a899e8a6f0bec30f452586160bdc1b945198bd218342ee829707ca1492246c46b0f6d0d3604f814c851f17542bd426b812211c424a87210dbe1c6437c87150cfa28342f682b1062603e4147836519fe0a4c304835d029a1734099805309fa06ec1358d39032d02461a68090820717ec1a3848c812311c424a87210dbe1c5c14e87150d82283409b830f05f2184c2bd844d05360b8c0a5835b05c2187c2e6853701ee024413482090205112e17e825706b510be26f80da87ef06742fd8347054d0f062388ccf01c71c5424a400b81c60d3c005894b0eee190c31e86f30bbe17da005c0e30016268a1d4c339059d0a361468a0b0a3223e2146c5170a2a23d2071c00b075210bc2ef80e30e060c3c09b83f70baa2b5c435858d03420a341e040e38bbe0ea42fd89710baa038c1fb442f92da256c1a6c2b106990fde1a38bc28753002c1d4899d08e20d3c1a082670bf6256c15887bd051e0bdc1fb43d184be0d721d4c00b069e0c4c53b895a83bb07745e4428f8bda03e41478d9b0d750d966ce86a0852f11c449c41ef8b0e1da20bfca930eb904762258d5e820735ec0f740e3869e038a026c5530136365c1e3400b809a002c01e8471092a1c543908a0d09d21b7c4a58971136a0c3c6c383c11be6257c14681a110d5002e235804d007a125438b8d3b0752002c4b540e386161232026c03d08e2125438a84e9009a0a5c4a5877512be05fc4da404d807a11c424a87190df21c5c68985df069e17540818d3b0b522f7c06e804d0c7a1a844ac865708c6099a005c03d08e2125438a8a0d023a01340058971061e37cc435400b807a047402685df08e2125438c868f0df21c542838a0d0e2e0d3c2ea8c0507522f7c1c2864110c20af4078800b0c0a180c03284510a220f44205842f01c501362ef8471092a1c643478715141a0d3c2478753052e0b3c3ba8bb30c161f7c43585ed062603d42e3804d06c9) (q (ReplayFast.packedGroup 6 0xba413d477788e61b423b3c2c702c21ae23adcd9b0ed50dde19983768eaf0ccc0ae83728ea711c469b47478cf20d6a1cdc615073517de23986790bed1d161a58d1a87f70fec38a47438122002a3a0c471175a124239cc6d70cf2163427484491aad1cbe19d8d1a8acf0d142b340fd8666346a039c0fd00e6345a393c0f5056e04521cdc2af073518de6e586368c8b1d4c322875b17551bfe19381fe87630f941d8838e8dfb02d456245c58032004403e420b8f4a082c114821315b509a62e2826882f3134c0bc45f7855e17da23bc4770df91b6619988d28c6703742224567820a02b40ac42df978a0b7c5d444058022159a124c40504910c0619383008acf02542b340c79852031a318c3430c6218cc2318dc683d707ac6a88d408d93360411a81868d3f17a445546958f8e1f0c6c7468586660de20a7c13701f20c640a74683813e1624128467189a211641c7866b8dca1a5a2a3c12500f9089611285468307060c0ff4651836e3792277c64d09de1242326c47109250fee28384e907f518d623c82bd0c0918b601f818c8c4f071466643c997ee301c0dd8be2844b08941e4821704322c6a1e4c2251612088c1e44225844a089c10d8b008a8f189c2a38add04520f222a3c21f0a8d189e6008ae3043a30321d4c327075118861a7869519f5187e2f9829286030c041b940e58eae03921fec423092d0fee1fe83fb08a23572294c71509d2124438c85e901ea0c543424409883210242944611845a1542307c3150e8a1aba2fbc30d147917d612f8a9510a5178e2ea826482970c5c2748a0d029510262838a0d0811111e34187410dfe111c1fe45e1862e08aa2d4cb27059d111623384448883119c22043d387060f4a2d0c4791b7101be23a806e8b1735f431a456b826e13a450686151c2112162c8856a889f1c044ab414d8e0214a20a5c14b029a1214227422b8832125c11587148ad70d0431b4149941a13a4315862d090a05222b3c2351b0208ca2a3c22115bd14a638a84968a2b03644c945138d3e33d227dc60d0c3d123e55880bd16910ab6156835c88ff19c408b426b80d609aa21ec091130d0f6e2398e308567364c3bb426b8566045a115c507141a02940a6814b08a61d9a083c4730141038e3d38862813311c439c80e2812301240488099020611c424a8717053a1b54135895b020e108c634804d1205024604c8471092a1c54274894b012225e41158471092a1c54274894b0e2e0a7436a8339134631642478916845711c424a871509d2252c1358966813308ac23884950e2a13a41ed82d5141a040c04c43db85aa11fa115c471092a1c6c3a4822b0c8223d421e83db0a2625a221ec22b11ea11c424a87190df21c5c14e871509d213ec4be84210a8e279c21e8db4845714542ca81ef08e2125438b8715141a02641338c690bca241c1158c610846034228ac471092a1c5c4be851512ae14a421185468a5311c424a87190df21c5c14e871509d214a22a3c33918c2034462c89068a2b11f44c4451398d20d042ae8633112e33721edc9e3085a31a41a083db120d13ee23884950e321be438b829d0daa1c5427489d109f614542a5842108e230142ea837d0716186c3008db50c421204308860f0a2620646cc8da08a6f0ac4189835c891f108c026422b891e27344fe80f9045514a631e8471087a279c36c85e90c4e186c30085630a8a380a28ac9cf08fa281a27dca0308fa2732255c2111871122e25984c30bc111fe4c48a1b12d110f62ea89e4884f340c43143df885a124a1edc6330ac638021d3c613092a0e16117861e85e7184c2a6853684df0d4463541078122255204cc9571b0e25a203ac2fd04c901260a2834f02c201242ca8075013205844334099820e0584024834f028a165403a80f1091e17a44cd8471092a1c6437c87171a261c542ea86010c0a0afc04c422b88e2125438c86f90e2e344c38a85d5045509b620c80a50a0e283424284811b1108ae68380990c01041e0838161069e0514024859500ea268a0c2c5890eb1041e02480e78c72161c19a863280d301442fa404982c201a443780690092039c71a89be81cf03c4034804908e2125431d87190d1e26fc392810d12ea0c0c1ef88e680d301240b080690c7612ac238842d09261c5427488730bd2286c368830b10c20c0c1ef884b0f1e1f8a034c0490c7601a421680f11b7a11c424a871509d2039c35987251516236c4aa830b00a20c0c1ba40e788e2125438c86f912ce1d444da4069809218ec21680f11b7a11c424a87190df21c5c14e871509d201a43068db50baa238c32683de80d318ec21680f11b7a23ac09d85df136a28c4034897906060f7a034c471092a1c5c68984411c7a268a024c161009201a4437409988e210e45258c050e1600e426884fb075a147c1c786e50e5d01a60248471092a1c5c04c8161085a143c43380d1045501260b0834f0b5201a404c8471092a1c6437c8d030092257c02480f102c219a42b181851335012623884950e321be437a842d13ae340c34780f1021a1c5c6898161069e292c60280dd070a01244ad80d107b5012621684710656125438c86f901ce1c6c3a487150a0e283418182f105de0bcc0b0834f0bf619a4137826d0ac6109c700800d03ee061447081070091061623884950e361d2438b829d069e152c2fb85e30c36121449340498fb2) (ReplayFast.packedGroup 6 0xe2c682807503fa09b43ee86f308321c5c36a847510210e2e03a87431a0909b63a1890683fb34140428075028a1f74011801d012202bc0528b3b18d218f203ac7ed0f3201d407e87f7010a34143ee815d060607f43c48787081e263c3b041fd865e34143ee81fd100217b415b8419052d07f6042815d1a0a0c0c238898f0e9901d63cc808504da07f43ee8d0508e201d42ab8717053a1c54274860d15160c2c68d8c5907460e2c40943a39a46146448382bd0ef501d66828811104a18342ea833f18b201d43d941fd903620b43ee8d0508e2155c38c86f90e2e0a743f286a103fa20243df833b18b10e2e1e387b4851b175440f426d8986341425985db08e2125453b87190df20d0c3ee83810706346c21a840f051a11742318d630c9619042b185af0b5a13941e7826d103e1d443fe428d8fba341423884950e2a141c53b83431a3610d420783d7098612cc2ed87190df21c5c14e86d50c4612fc3658159027e027c470828d04ce18c411e855f0bca19042ca8e251aaa0fe41d083a30716204c02687b4871711c42468c050baa1c4c1c586010a3e1cb46b586f71bb615cc29a8c24886b1ffc3c38dd3104910ae13c82ee882f11bc6d74085810a1f3a16fc0f1014a106422386b6851b0d0c261802703ea040c13c82f4810b0214682427d8baa20ba136c3810f0e1e143c4840d0baa0e1c66840ed81da050a042c7ed010a0244136828d026e105c13e87230f1a1aec404427d85aa009c261827d0fae12fc0118639175210ac18582d705be2ef418381fe88571cc43eb4417810a09b414687d70fba38cc37987230e2a10d43c6426d8fde1f743f68417010a11c414681370c9a1c5438b8719141a0a7437c8461081209b46d5845508561cf2230c4170c9a1c5421aca0d0df510ae2ea878887a717544184377814a2ce2146c01d010a051401180af0fae1f74052816109161fdc59c40858f320a343eb87dd13860cbc1e9815d010a0574197861307960ccc1b982ab06ee10ac401882f063619d2215c42b0636200428c87fe885717a433a876f081e20921bbc80910761e3441688350bda0adc20785d5052d0ab60ae8376851b1e643eb832f02ba270c1568337051a01441b983d385ee1fdc3e387ed0efe17b415b86bc851b12cc25d852f0fae0ab44e683370caa1ba416a802709860cbc13e834f0702005c00e807d08c210d4215828d1992336464782d70f760c1c659428d851a1ad41e949cd897e12cc2ac42ad8fae0cbc4e682d10fae12ec4e684b30a5e130c0ae863b0bb60ab24e6c7d70c760144199815d06f11ba63eb815d0dd1270e07e87d68fcb175441a47d78fba1f5c68287ed08e210642498717053a0a3c3f249a7861a12723d0c7a1134b00f44134881868e17ec44048f785560fda43ac4671a291bee09b8874856700d437d420b88320aca0bac17504150ace1598cca893b04dc24e4755857a17a4246462d891a17543aa829d0af514662ea84710a3115e623888f68aef076c31640c7818e124a24dc577094215e20f9c323093607ca4c9c0b316a926460598a34931b1254224887692d711cc6d74951882e15b41fd41eb89fa07aa4a5c1b118a91b8608283f68c3f03e4370861e91a703ec469493b85f20ef2337c2bd1229175e2eb85cf0cdd24ae19981568e0f0d2438349279be2021a48cca7d14ea06bc53848f9983e071460b48ab88e609ae07a826a8ce30be4482454f8a9e104c677454f9276103c49a44598dee15d2018c4fd076600c426b867108b2153c6d340398402061a00dc03900351fee100874e8fc3151411847db84021d1601f818681a7034c6fa4415882a2b24561821315a506260c48de68d2b19dc094886a8caf13f44554415882a2e4c1088bba882b08a410a8b8e855b2f7c5eb85ff1769096e1028ac2846308c412d8221042a2e3212dcb93040e2e82118cac515a60824561415384b60ab20a4c3170291031603684150189029e0ad80fb02a6029c07580e904621fb43f48d8e84631d1411880a701d203ac0ad80fb02a61fec3fc8d8e88eb0f5c6cc43fb87f636ca118c6570832029c07480eb02b603ec0a98475014e03a4075815b01f6054c68d8db30e2a13a41858d6f067e1a541188ccb0f9d08c623386230462363c30a87ca8caf029c07480eb11f2056c07d81530fba1f6c6c744758fca1f846c742319ade363c34a892b0ff1029e07e88f902b603ec0a9809f1a360c2c118897f1306261c3e987d70cae11d4053897a8caf08c43a28988846323e40ad80fb02a6027c68d830b0e8a35bc19f8657046226ec4d689970d621c542838e25134508c61188919132a25944bb8dff0d612466493898d123225ba493c47512d610642774475882611d463e85070e2a1ac223ac4710bd212043b74231937226444b085e9056211d4118899c923310a427740a782b603ec0a98d6f014e02ac16e86568ceb17542f4867491f3056c07d80ad02a523de2ea874c91eb151427d48ef882223da065c2550195239e0b9816f054123861a182f091a7056c0a948ab832e35e428e4897954633841d98cd4911f024401e44e189c21562441c07b1a2d22060ce87090b0e269a088c111092921a617c88b28fef38843fb4853958a02c452c48199a6a02723f1c21517cd1f6663089868f4f0be44bb47a58baa22f23c7ce3913791e0e48c8ce28f03331c2ff8cbc85d3))))) (q (q (q (ReplayFast.packedGroup 6 0x250c49f841d126d11063d48c3a84db25c413689b2886b1624024857e85d3081c1028b1e85430a8421a8441040e0ba2220c4351882087457c4435843e08841048af2884f12e42fe8e2c87eb10d41fa8bf687f30fe421343b1820e23aa136c8bd136a1c8c4d7420f84da083a101c20304322bf2106c20d1805083e1d8820f044e1f8a107cadd041e2bba213c42717f510d661e8beb04123022106cc39041a2c3a213cc6d041e30ba20fcae51806081c5f943f987f230441018c4487f308245f743f59c1a30aa1f8c0c3016e123a1f3c42d128d0f3e26a8d648797388c2108d9487931c6437c87171a2611bc22083b30c010f1e67980f119e10ec61368c01186a083458443a38c1a0af42f485d51a0212321adc35b0dae1b741ccc4e90c8626321cac137061e16341ac439386da0dac5d3438b8b2e37aa1bbc4d7006a0e3a1b0c3610176030c522436194b202e459942e7973a299405e8ace858722541e5846708da2262160c63915010aee17385a511650a0e2cc853507d6155210dc1bb1bad085627c84cf039617fc36241b789ba036a0d8c1b7050606a62808d40833714f46f1859b09f21a9c3878572831b072c6f4418b807e075c2a3404783b20632018c4d3036a13f428f402d922a1754487402b8b6e16c42d6802d006200ac5848c77016a2d2a015c0310b5a16c42db802d040200ac5a48b05044e2ff46f880b1010d00ae01885ad0b6216dc016820100562aac1138b3d1be202fc523402b806216b42d88595005602d4585402b840200ac05a8ae904762bbc1078add1be202e451c402b87ea14d40298501057615d439f86990dce066c13f80b5035a080402384e71be234c40c58a39160600ac0d44047835a089456e836303620b3457f40318b5a16c42db802d04020854023821b058200c405d8aa8858316dc6f882c1156202dc04342c19be202ec0618a32857714046ef873b0ae908562d685b10b6e00b410082190442085459f80b5182508562db8df10b6202f400080bb1499011e59280bb156500b61008241048e011c13684e71be2085415d82c1005a0b0c1c98abc85d3081458d42c3840208241c98ab6858328dc1048a3e85772b9c1048aea805b00b413682010576082457b8afb0eba1a5c37281a90e9e2bd215dc0c3164908560238221040e03046244047840208545848c77008e30046f880bf1505085610082c1008e085461b8be7182a30cc2738df1072629e45af802d04021d3c69f82bb18610b061008b0b15de2c14574820f15ba139c6f8839314722ae4016874f1a7e2c0c15dc1ad035219ac6f342a185420aec577821316010aee114821518590a865848c350422319a136c26d043208841038bf084db09b4571820315f109b6104821b15b5082e15c88e883ff22fc44789b883fb2c3458141c786a631720e0c471125a354a0dec3170e7106ce23887b6835f11e439341a989ae0ec20bec2190c4d05e6116865a8037136c00d416591ce06a2095c6a1084d042e21283f081cf0aec476408582c20b1c1b94077826e0be43ef4047844e083461a40418b1e3222018cbfd04422b82007c031060e06b4008830700ee0d8402381ff0a861504073836d0062042c0078b6d184e307410d8084801f0db401581ad16f206cc0d78ba109b22c3c5b28a85044e0104007862918ea0eac34883eb1b75042e1b0816480ef042c01880fb035a0c1c3428363008e039c0ff84af096e150403b812b16da2dec0e08b7c825704ac5b781b716e104ae01580fb035a06cc0d781b11232315c57f8041001e13641138c5107560f3406d83e71b49042e01881ad060e004207dc10b01f60f240db81bd17fd042e08588f90382071c60d410b97c62f840e58be481f706bc0da894a81cf04040238df90156055a023c09502ad00466b88187095e00440ff403180620ccc080892b012a0c1c0558df900a2011c0f0803f03c9011e18383331256025408081ff097a0ba41838333125600c402882a1015a025408080ab1bf207fc25785410a2201441bc817d014e04ac073852b0b6e0e5416081fd01f6011c0bc40fb81f626ac4dc89c112ee082c4b240fb84da03ec211810b12c107f601f81fc8583256c43389a312da22944d041fd83fa108c02389611372042e4dd810b135d07f6288892703fa1b6c2a9826d922e241448188a5109d07f65b5869482f3213c07dc09b04d9011e211841f111500c6183892b012a07fc2a08333020202ac6fc824501fa03ec1b6812b01ce00c4288804682ab104423a404783fa212c47588dd11d2229446d403191b2011c5ea8bd900622e8a023c36d11b200ac1a78155008e2e6c5bd8b97173e14041428d410d2e1a6c34586bf02f20b0c5b785ff1aea2e92023c22115a200c6110821b157e011c01f8acd158200c451a415580562f045c28ba117622f4c28082850ca21a5c34d868b0d7e05e41608b77007e19da095c1550c76118c48540fb81fa0ccc1bc832f05a101de07d853108f601dc095426d960a2b8410d8b2483fb041427941c384c235646a04085869e2e1c5bd8b5b15822db45c286290a6a166426c86930d16194c355855504c20fac0e281c316fe2e0c1cc8a5480eb0d2c2c880ad0c6d01260fe8d0500ea0ddc136808500920c0c00b802701d90dde03a89a51a0909b62618d050966176c0b08075028a1f74011801d015e38841bb41fd8fda) (q (ReplayFast.packedGroup 6 0x210c0058870824f152c27d412584020c2208fc0bb018228ca072c0bf1555036e2ea846b0ec9035606d80d501c9046e01f8d7e81b7036c55740e5968e02d463140db960202ec58c401980321e4206ac0c101662d42045cabb162e10fc58e4087810e29fc58080bf18c50226044808a819f14d429640ab93720adc4364097875610da02ac59900a9022e2b98b00810f022c043408f909a0b7c47d408b818602f458c4087947603040434089811228ec0598a48811302dc05e8aae80ab356c3ae4031806232c402a8b1f01560f14047403180aa2c7c0558089007e31ac0458cc30102015405583ab01122c7c635808b1986025c1e68cbd09a2102c01a837d006203546218169011a02cc5aa80cf198a166c29e84f91bc6066c351818f0dce349c6f0851b072217bc0e585cf052d035601f8610812f31ac58f80c11971022e1d5815109ae0ddc11081990182025c0598737197202345aa808b188502260558b1f00aa0eac60784df0112330c63580c119720f3465e817d038a1a4c38680b31bc22d5466280cf8b5635da04bc03510320e3a044cc0f006a0eac0a88377044e066437687370cc20274046808918862d54045808f824a32e2045c3cd048a32f41c58cc480ab02ac02a8d29196101560558c6b163e07fc156808b007e0154040c2010aa101562ca80c1197216cc2d58cbd198a134402a865d031e1a6465e84f9007e02cc5de8b5500b202040c581ad039e326428e8c2303621e045048c8c80ab00fc0598b5500b235a40408431035a073c0eb83f307fe308c64c8109006a13440188a2d145e2ef40b0811f02b6049c08d8b6908ca1794047809707fa1c5427480551bc21cb43868d6b0dee1ab40d4857d0936063429d84e280ab059c1be846f075a0e1c3858055019e0392047c0b316aa00c404e8003011a195c62182410122148c467408b855a16540ff8b1f18d600c46078b9509be036c34486910d261a2c6978d3d0dee197c38686ab018232e42d985ab086232f466283f3038a13e46f0851d075a11bc0598b55145a28bc3588bbd0e2a1c64048808b07c6025c6f18c43048232b424d826109de17a43128457090e035409c408b806a28b4517809d0116023c243853b0ae9036e60784df006a036a0ffcb1f015607fc65c82ad050631ac2188993007e01642df81db01010a0e15681ff163e02ac03280310472330c1f58c6b044224d423785951972135c21880b30d620fcc5aa8719080216fc37a8cc50a2214d414183b90e6a0e7c22c42ad83fe10dc65c41ff963e04960608c6a824304940908142830f08042ae415187d20fac65c83c5196102ae5478c6b017a2c7a03ec557118500c60c381ff02a20ab43978d0b065e3134055807d0736313413f8595035a06746358c230a62106c1d5852b197a13f46a0869d0e1a00c428f8c0f09a21d3c658441b886232e412b8446873710d41698c98855b061c0ff8151055a260c19f8cad10fe258418a89ba830f05440ff8531030d015e2828057032d070e43d8899055e276a0a8c1ff0736106c0a88345195a346c1568567020a0564055807d13760c444b9407d84fe16544ff8a05082232e42188c6b00fa06b40ce852b184632f427e81c280fb221c479806b151e0f3403e8cbd007e187a0a8c41b03fe16b42a38cad02a22d5463580b3163d16b65de815d130505460a88bbc883707fc54d839b88360e6c0ff45478a8e192c4fc439b8b5a01d44c180ad11a6159c31b85fd0735192e18689dc873727dc4ed839b144917f643d85fc8c6f221444c889b10f60ef220dc4331972106c50984111439106e2198cb9084a106a2d6c15d1779070e2d681c28c531ef44804627942a00f4512461f838a303a2fec2cf193116b604d8b1e830f15740c38cc2883710cc507841b197107fe5de81ff133916964468845007a22620c3c187129a152c4a0459784322dca0c3c54d0aa6284a094c745030e010c09441ed83da25f22c7c60d0c2627ea052c905120619a40528591121915ce53f80b1168d14b628081970e7615ca103c20715910f4615883d0877f0efc29641c7993a071c64c417f82fe18122c6c91f05e101de18780768b030c7c30f457d8a0215d2266c7a5118510d61a7820a871713341c54383870610d21bbc3eb06ed05f6269817c899316042be8585009213222bfc85710a602dc4c84557857a210a206c0b3149d0f5e1eb840c886b12cc26184348aab108c0a6440d881a34ca054c3150151153e2078d551b1a125a20ec24119550ed620e83b48a8f0c5418889c4886b10d433f80488a8726ec66589608a630cfc490452f9bfe33f2291ccad06aa326228cca91174d13ce2fd83491c11139632583431b950bd61a182f489bb03d4175429f853e125226ccc4f18be0a1460c44d58c821c1a25ec59d179109ae347826a87a311c41e844bb9b920f7a25cc137063a1a9225bc2c7066218e41bc44ab817a2e5a1bfc10d08aa0dfa251c5ed056e148a128c0ad04a1122e635837117310f461ef850b07a10ece63a83b3150911d612f8ba688db097c54a40a989c60abc0544463898212d4251411188e60442105c0e710e2082c4c34461957228e40878afe85d30ba463584ab161d0ba61748c43043a2bf2201c3830806012222ec45d08c22bfc10f8b1488c308a410e8c5688bb313c58882211929079e0f388c711960c6c46b44478a9e) (ReplayFast.packedGroup 6 0x30455641bd938206f4461428b8452320a118c74b04610a0e1628372842f2b145648217157d089e5bc8bdd044e2b620eac60d053d069e30683990c3506560558960811f265422189b2807b065401e832f011e230a0b5c32f19221334319408f811e06544dc40e18be20b2c6b0408f811e0654491849d1381023e07081950bce1c545068307007a023c19885fb034e31a44d08977026e1bec1e3816b1355069e2f387190d1e1c545068c6906fe1bec69089aa81c30654070816110e10656070803d065e06540d388be832b0654070809103aa00f419788b9118a0c04459860d08e2125438b84890f4a22f411782db07c1075601e82d508e2038424a8717053a02440ca832f04fe0c1c100834f03ea231418083210d9a1b1c17f828a832b00f41978195117e03840ca81a7911e26720cac03d01c20c1c047809118d20cbc1a78471092a1c5c14e87a51166184c30d88b90a9601e2047c08f1c8d038601e83070505037e07080df0c9104c63f382a3016e02f455a411d823a11cc0ca411d88b2211a01ec131007a05740ea82c3023a26e40ea82c3007a0574098811d15ae258443688bf093226ea08ec11d032b125438a84e91186259435989c0826331a401e815d03aa0c1c047819513be04c20cac9b915ae25cc4b0886d034e22fa098c2c3023a26f44618965097625da08ec091108622f46e988b0807b0c1c0478757060e075422b808f06e60c2c193811d007a0f6c09888d4823b0b0c1b3819508360ee408e436786ce11fc4b388b10e4a217a232c2bf056a217a0eac1d508ca126c251c9b9014e0f6a24dc49b014e2704461849d9b8625da24dc08f060e05841b9830b0d3e029c238836712ce256c38f895486cf126c24e847d06cd1276462849d1369126e459847d12f111fe3a989ca88cb058422bc08f060e1b0a1b8cad7137107560b081d486cf183423885e90ede108c45c427383ee00a417782730b190c06461875311890b2e27f8456851723d411a4283811e27d20eac08f060106a66b98a0d0e2a33cc4d0411d913a285c08e89e0832b27cc4fd84670771023e0288283011d04766e48cf2811f047414582c5113e248c08e828b058a06540d482c5058e0c1c0ea86391272158c2c284a3113e0244047428b80a204740ca830712460b440b0889f115206a625188dd1b8623aa08ec2cb02c20d9c1558371023a230c1458a2503521692145cdc308b6126a08ec161051622fc15588b908ca0474243428b81220a2a1b8c19505960dc40b081ad0ebe0b42098c13114490b2e1b38195060e248c165428b8b4a0a2c31342cb8596111e4dc83db8ed222fa165c2ab07b60b1c0ea846508e601ac22384950e321a3c08b82cb023b11cc24a87190df21e9408e44659086370c43943db87b622a44618dc313810f6e309847107b622a446285e9116222e4510866c87b7370c3798715141a361c454896686cf0d9c491803d08e6125438c868f12ee38dc459436792460d9c163886086cf248c01e836712a900f64fb803d11950d9e155897712da17b421181a3052d06560ca80a7032a0cbc2d44283865e03f41684195832a0a0c16288e9032a0a0c16382ab10e20b2e4dc845b118500f601e89ec80f301e44cf419585060b141558307032a0b2c56b88bf01e223942d089b685970b2c3d2889f11820d9c22a85a0859702444c783da832b0b1416382ab032a0b1c436419590de212c43585170baa065467e428380a20b441418961050626e41418161060e248c15584df0bbe0b2c47289b7117e2b5c12e831908fd0a0e0b082cb12460aac141896311b611944b2428389f60a0c4d988c317ea26f2141c4fb055617b414183678f4a12ac46042838bda11c4155831905060a5c25d8e388507177c1b3842d05050d9e2ef8367085a1e3c5e144fb92ee23744aa8be912e9137e4fb89c513e2263c6254465885a119226bc31b12d512ae2168296851735cc078828a894718a4450449b9092024444e448b965a186459844878846383a23fcc6f06ce3222235c48d11c51196238860b0a2e124c0cac1950c05116e035844688b3227443e8555112111262ee8dc0888f11cc07886590bcd10de2b584368773125438a83b90ad61c044e443b9919a0ee446444378e02255220fc9250142254a20dc8b311620ee4462440d9206028448b43ff856a12321f9c33b05d90fa654c897e87270e4c24543cd8bd629ba0a8c3cd032205421bfc97712ea0dfc46e41f783ee0bc21f3cd531b6a15a42b285d30b9a349a063c423018d0f3607a84a280ab06e402a4151856e0542071c62101c50e0e2638382878b02b40248d8e87732eb466541318262276a1a6ca0d069908363a189fa84070834101841e87331d8c1cc876a875b2d8c639843f190108be3ad83d8818f026c063404d87fa08bc1fe84230e2e1b54026439f84ae1d1a1cdc6f3071f142c43c438b8de61c6437c8579091a03741558b60870b0d2453d42f387ce0bca0b5c09f02d50dde1c286f28583149c160400f847a003a184c34b0b2202b42c542df8aa62caa156c99b0baa2682151c40d14850a0e3c78bde838b2d640e28b3083ff175424682a307b107160598c88836311e415e828f0c5a1dac22a8db681c7038c67d41a981e22a1c035856b089211fa0cdcb9b159602f4530418f8c2a116a0beca5d09562b1a0b3c7d9112505462f686668273))) (q (ReplayFast.packedGroup 6 0x208a03bc82b0e861e7a013c01d0046005c024858913b2130c25985db004e18f4031c063106621d441040278702335c1f58b30803b008c00b84c30966176c0248381097e15643208027107a20c400e882908e21d0c66b8ce507ca124c3d18719061201dc37c883f0eaa1e2a013c0170c8212cc26185db0fee009a031c02308e2100c20584930e321be438b829d0af61a840318875101a19a44004063901619a43fe402784be3222011c0d70706209c41c827d002e130c25985db097e20dc2ac86410d19005e00b8023107209f401e800d098612cc2ed84bf104e157c04d8b2a804700f40068553104d005e01e84bf0966018c2ad80170c761eec03f401d87a620f200bc03d00c6008c00b84bf0966156c2618049004e00740648df90b22386c334827880ff130c25985db0fee3392031c03d098612cc00b84bf004e131c011801d00c6132431c855f051237e406440638092276407e803d001a12fc259855f00c60e0441980f31055018e01e801708d2003426184b30bb6007421484930e2e0a74088899b105a17543b0860d0bd2018c1e4861b01ba0bdc1148a41192201fa088c03d001a1fdc06840fd807a003426184b30bb612fc410828d0abe207404d82de81e7026c70b40df84222b1206bc7a11071032601e800d002e12cc6a4820e818b31a400640a1854208d4006409d85fa183a03bc017004e131c1e288d280db2e3c1038b98805b08dc0ba800d801a01b405382f7122201dc48a890708e20c0c016890480db01b400682f71222213c4828473005b00b411740779222228c3a1891480db24440068303120e0bdc050884f0cde24542fa891303de037c481406b88e20d92006c00d00d6029c427406b801a2444050806b00ee17ec3348563018a032437987171a26035c204806d013a244206bc911108205ac48740c980d6028453b8076818b01ac05080770cd2158c2fd8911115a1024242894480ef2454451806b014224440488077120e0cac37987190df2240c2f6890f01ae0ffc46c40778e862442035c8a3122201ac48289150de63724481406b80d601dc482409d992203742bc890e80ef244404e80a103420d1c46c825d00ee0214483409d81fe028448980a5013a241a052c161096d027648882c300ee0aac1fb8e2a80db121442a406b909e00360368917013a0b54035827f067a19a41788245151203141a78109001a177c0168b39014a228a062c09d00d62a24084890702c60b2a04ec90500d6027448380a1122211cc24a8715141a03f437d80c50bf60cc46908944818b03c4488847300d6027448380a1092a1c6434783310122043414188d8813b241404e891108e619bc05bc5090929027604e830f1209027604e88a3014224440358473016e125417c87210dbe0324062835e8193220471540b7816e13dc489891108e60f7c39086df05f20d7a05bc0c500d50276035806d1266229c05b809d018b0aac15c8dc509e502de03689331c56097c440892e813b027439086df0ce20d7a04ec5e7122101ae04e8907120601ac06480b706260c3445340b7813a240c03580c9120e244406282af01ea24442398e2f0cf2045c1ae80b7018637f206fcdd3121d03260508341013a04240358163120e0b3c322406b81420324470863106960bb46d68075009202744838903055e03d448884730212125438c87210d1e1b7c2c9811700ca190413385870bf2139411e806b0a4e0b3c0f240c9813a241c48189110bee2412062c5f7114d02761a78109001a0272050c06d122d027648a891108e6125438c868f028603740d7890281330c5c1ac406d80da243a039c4730a521252038c4711c2501b6036809900e6127c0508071120e244423384950e2a13a404e86af10a10276036809900e6127c04e40a1814e01ce4518071120e01b4005891480db01b40ad807280db213c036809d922201c44838903062a25aa035c8d90572244471588ab00d60d7408b830b01de056404f80ad0192106448e406d80da02664888467092a1c542748071120e2414248891480db01cc2b38099109e342c04f891108ce125439085930e321a3c37a87150a0e01c4483890d12121ebc3d580c507ae104c1ce8c7d00da0f741db83890cde027423b81110cba03cc06f4099909e24341d58d0b013e244420c8071120e24444a88467092a1c842c987190df20fec2b785710f5e1eac48a85e91c4e18d406481ad0bad01ce48888a301222452038c34f0b0601c4484809901420b1c23d80ff025a01cc0af89110f5a1ec416e8dc3120a0c0c19281fb05e102660af8911122a17a44278dc30bce026438c830b120a1be418180d711b20afc246415f814203f619788a28143240c48884670142228c17f815f06020c1c07e885c860f240c18082ff06521c6434783031222035c45588d8860333f448842ff9222240c17f8503114e0c0436c89288603244420c891108ce124c07e893085ff240c297891085b70cb404240fd8bd21c5438b871909d20a7437c82ff05561232038c0fd122a24442148d1d0e2a1c5c03884e9053a236402882fe81fb213c07e891108ce188c6e186b10e2a1c5c274829d05b60bfc20f86b912610bfe3068a8b0a4a187216dc91108ce188c163840c81fb03f445142cb922a002c451418f863a063c6a542c385f20e52064c8d91c560322151c2a3016602ec58942a3969e) (q (ReplayFast.packedGroup 6 0x259453b89c08133024c011810705ee26cc233839e809b01344d04093820e019c06d834f05ee04944bb89b30c2604dc187846719fa269c1d3822f0e2a2834360844d05360b84171809301ee09a46bd853880cf029c0b3834f0132059c053834f00ce038c370843480cf041c4d980a710e2039c0b382f700ce00246fb8257004625dc0f785f712c9059e0b380a7020e0d3c17b812501ce1fc43fa887112ee270431e858f1366179c188850d06b60b941d386d10e2a1c6415c84350ba217642a284510be213a437a862b0ac6166429a80091a5a0f3c2dc83b50a5626520b3c167020e26820b3c04d0045041e0ea816705ee041c0bb847100ce00244b88dd3074625540f7897883ab041c2f38717053a0a3c2fb847105ee08bc0b383bd00ce002430581ef136905de08382f702ce008c12b835f0dba190c2f3410782ce041c053817710c20e6c0114177820e029c17b84710a1e08ba0b3c107014e0af40b3887302ee1d044304177857a041c0538023009a219a0b3c107069e029c071810511ee10d2083c74301b5040e00787e081cf119c239886a81c311c40ea40db91720bdc06d80231166038438b829d099a0f62070c3fd117d036e070830301b5038645a88b9009a22fa06dc8b3117e22e446184711c7623fa03ec2b71185015e02b884310c6024409c405780ae01f437987190d1e1c5450680db116a0244078810d11be038453b82cf01c6059a070c0f112d237cc09b83190df60c2c0a3895712fe027c1dd40db8de61c8436f82bd01b621e401140db8de61c8436f82f7057a0d6402b807d02060aea04cc1030b5101f64c487431189015e23882f70c4617a404c863d00ae183424a875306ee1c5438c8721062e151427486f90dbe210c03e8d611c4e0d7c2b185110b3616e40044099860600f423880991166133400e4099860611c417b860d0e46068c14f407f8c4611c4379841b086e1c5202bc5e90c4611c424482f70faa1f4445a88630c7a183407880910bce041c515829f06ee1c5438c895700fe17342e984e90e161a3c5da8d6101c2043407385350de2067434b8057171501fe2d4809905ee036c01e836b058a0db41c9807f16f2086456c40db916a218c25c8968813316a418182d3055605dc1818a7705560bdc04c89bb1372036c4d74099860629dc31e82c90556008c17b8201040a270446181bd0131081617b8743118a210c30685e90bce0ddc38a87190a8a153427486f9001235847028e26840304fc6b74177860629dc17b89871312036c4c0402f805e05da058c3f1091e02c458241418402050463682051889050610f8140840332ac61f820918bd070e27385ba82d7070c4c14027840205aa00bc201004d003600b800c83ef07dc0064129840204a201ec03d001908463dc800c841f14c4006401184020042103c2010ee9080e10086fe83fb101400641fb871a00320fac20109e1079610084a8835f080462941a1840237c20c7c2010e9506060c0800c830708046a44175845a00320b9c2011ae105c6100855e82df08e4006416d846600320b5c183049d0596331800c82bf23944748091113d055e562821f15a5043e0878157043a081451b410f821e0874108815e821f11841028af1021e2ada0afcc2b021e2d7a0abca39042229e20a0c213185d022e0458141043a087c5908b2b087e2af20a0c3ad045207f203fc03d00fd022e377808b04422d9c657843f198104b645f89bb063e2582088c2fb10c103f617d8137031d03ce2378864802f005c13940d7802e1582069c01705b900a600b8028819311c409d801d12f1023e04789a0816f31ec6328229160d01fe0068011046101e60fa800c80ef0c0c4b989bb063a0c6c45f832f12c100965dc8229159d0086152803d00120ebc010836f1742002401e82590019008601e800d075e0964641400f8606055c0a0800e802b00543e987e900ee1f2c01287f900421e5409b8270804301dc3e580250ff20c443f480a70efa11cc05b80a70041009603b87cb0fd201e4012879480f301e43f44025804a029c3e185f70ef901de3f480770f2a01e63a187f280ef1fa40b8817305ea029c3fc877d0c1a11cc24a87150e4213a436f84e30f860fcc19d830511ce0034155887880cf11b41ef40258bf605bc0b98349020a0aa2010c7f3057a1df200ac06700ee0d8c01e817102de0054231824e802b005c260802500ce01dc1b68015004212d4262836302ca00f4006817102da05cc1fa87c107f20a043e1407782da00f400681710405019e01e800d02e205b44a74009801226da031cc59001900264de8009137e018c4608077130a01fc4378473057a01cc4b185671352106424987190df21e3c6e0400980f201dc4c2807f10de26f415e8473091201d44d4841909261c5438c867d0df21a3c004896301ea06bc68185c70bda19cc54e88ab00ce133c4d884390e160e8428f872d1ad6362c0cb829105260c34069400980ee26f44c287430c820024460407f814e01e6460806380c601de1a780791379018e4c287431379012600b81710e39009e3a580a080470c14006401d85f608ba00bc049002e008c00e8817102620442ea8875101e276400b801d102e204c2ea8811098612cc2ed84bf0ab219043468814803b1fdc011801d070601dc02485890806102c24b8717053a1b544ec80270c36120430683ed00c6) (ReplayFast.packedGroup 6 0x27c2ca806b02ca009c1fe87150e32141c27486f900e625dc4b787cd10c21f242f486090c0a0f5c2a781bf09f215bc22984870bae25c2039c4230622124468f89ab08a206fa013c02300d60594053809d01ce009c38a84e912da12444d0406b814e027407380231a12027c12b80c7071e009e24984191331008e1a7809d0016008c013896712ca11c403583171162029c07180b900e6257205cc0270016259c03583171162029c42f834f01c60c2c04e8a99015a25640ac80ef05d501ae01389650016259c3a9809c804f008c12b800b013a01ac01389c1118a11c406d406b8046095c1a7800b013a029c07180e700d627044398673132e2a644d6807388320e3c249406b862a19e41ae402380160274011806b00e602e44d18103118a0ff40fc831301f20d3438a40b980e602e404e806b029a230c23880e480e7002c04e806b01720d3c00780a701c6039c2d484930e2a1c64390867d09d21be434786df00e618f40e34073814e0c2c19f815300e625dc66589c080e703cc665807310c103ce475815110e502e60358023013a002c2118419134626844cc847d153222e2035c09d00d6108c4ad406b92ca002c4b3809d001e13bc4aa875300f20c2c1784023869e002c04e800f004601ac4b3896512ba17a4238863d0da210c405c895a8047027400580230a2203cc1fe87190df201ac4b389650bd211c4305860080d70274005806a81e7268c4d0895b056206ca011c58900160d3c011840b0c7a16f2011c00b013a125c38a84e900d6259c4b284910e861d4c4aa88b1061601e4011406b80d603cc08f80a7020d01ae09289c100d6029c3a184cc824b259c4cb8873055e137208fc7010e2a0ff4358898a820f22c445b8315082d040e4b388c5135a0c4c11540f3862a17cc6d7877701e5039618a8dae813b111c005834f0c7a26e4007809d001626ec053886d057a24ec4b98077801e083a026c143040e02c2005c04d020626e41a7800b00ee003c54480770686003c470804d020616a44b08587018a139411e82fd04ae136203bc04d1372040c43682bd001e25cc07282f90bbe2b5c6638c970b5235b42d782f91372003c2ef89af15ae01dc65b4103809a128a072c86d117e05ec4b9404d809a029c07281ef0b5103960f78107009a029c07384950e2e0a74072811f0af60c3442d8102823f25dc4aa81a300d5041e02680a701ce125439086df0e321a3c37c87150cfa039408382f910c225dc47e88dd03de05444aa4107809a029c07384950e421b7c1ac834f009a029c0f780e2820725c443585f712bd03de157870481cb0134053804d069e039c24a82670e421b7c00788e1069e17ec071887900f1036e33c8536809b036c3a181ef009a1d0c4bb89650c8e283438a83fd1341013602680c481b7230c0f788b10f4a01aa06bc6c9017501a6007806881ab00ec21740c9840600f205dc94f02d902e62088cb906a631e204ec2fd04ae31aa041c22502dd01de30982bd0c3a06c43b680c31525019e5478aa50c322a82010c02100ce2a9c0608b3280cf02ec37e400180ce0004041809d148d019e03b8066816b0a8c5fb80d504462bfa058c0b1042e08742cb40b1842e2e641118b6e814b060c04081c2813b0fc408f409997722b3c1118b74810702ec05a8a3880ef02e40584067891e030c072405b8b96129a02bcd3d03e1008e2c4825080432e7456780b31669003e0078021088d002e45f81630015008600780211306029c43682f7040225840b580570046095c4dc84790bda0dc40bf40578042003c053820102d6258417b8973137217b40ff89ae804f095c04e40218042009c007803d0c7226e44dd860d060601dc6a389730ee60a7447f899c804f0bdc0138393001e009c02888e504aa00f2013c027027e0de2013c00f066622fc185802710da0c0c4b98df30d0e0cd419687790a85009e251800f804e019c4c38067004e003c4c482f70c1a03da007c067004e003c02b80db00ea25fc0538419092e1c6437c805b04ce29dc4c085e501c6123202bc067004e261c0a2800f004e019c02b8267012217941c5898080b7019c4c380278606003e00789770132032437987190d1e009c06d815d014e195443080ef00b5009e04c800f12ee1bcc38c868f01920244013886101e2016e086802111ba014430340278132003c4bb80910192008431c80a512aa17b419a8083071625c2007c0c90132040c00780db026e041c0108161066a00f400a8639014a035c2c3860712ca12b425789b300a224f407c802717da06ac02d8360820f00f409b887108e603c417980090c721d7c4b289b3127a0e945f6400f8206026401e80c905ee0574053833710e2003c23981068207026408180db02ba032419b800f08e200f417b81078fc20e9a081c099012204dc23880c9007a005417b86130de60e9c38a85450a9a1f84360800903d218e4171830b044e035c160801081930bdc08180c9138211c409d822e8193040c0648dc301b5040e17b897712f218340d1826481930264053832f019225dc4e0896509ae21c2064c09902ba0cbc01e82f708e21a7c06489790c1a1b441bb830b0205032604c803d019202641978471007a1bac305801c81ef178c4c0409980ce25a44c3847100ce0bdc630822e8127029c43186b11a3a25ec20c83e880cf019c06d8107069e024c04c8313062e)))) (q (q (ReplayFast.packedGroup 6 0x72c2524019807a005e00081868017006403640058086050a000c001004600141b4800a8003005c0008023007a006600c821d04b5006606f8b8c802f005c005c00f00020bc400540178046000401e800f05d20da4036400b802e003c0008023007a0ba4011803d0016079400c800f06d2050a00cc00b0002008c01e800f002e063c0f2808100a200fc1ba85b5010e32440878110802f0004008c00f0175002e0088001003a002c011803d001e00b40a0801700a201a41b981e702c2031c03f811c80230004011803d001e00141b48414800b008c000803d001e0ba2000c02300220144000803d001e00141038c908027003c0584011804600f4002800103d20074007816119220dec1b986070252037407581e5005609041218327002211742bf80a500f6102c047847109261c5c6898013088a09b2009c5ff166e02dc0598ad0802322fc4dd89b901fa25ca002c001004600f400781610161000600e800b004600f400780450002014400280b10106150400983750b6216d40f0823d002202d2009c23b0192077c0f0852b00310016011803d000a15042768170800b0074007802300020144002800b008a00f422e801180220654048811c802322c403e8842800b00f41b98241064e15fc01f81af003e03b2000c00b004600f40078001002200e40b98327002612c421540018046002c00780830a820004064800500d50006011800f010600f404a85c5000202242da8440800b002c00e8045009a008c00782d106e6018c07d8191000a08f411f806f0b6a101c03888bf12c226ec055858080e3008c01e8255001604740488465168a22ea037c01d0016008c01e800f181616ec096840b023a039c32680910e3222c4135884280c7008c00e800b007a003c28885b1181604b408e80e70d3e1bcc2328cec809b239446d889f0762212a013cc6b05162c3a00ec0270045002e011832f088e008c00782db0016008c01e800f1c660cb400e83730122268443885e70136108c38b87210daa164c0aa8d991356120c1e389d9013e26540658062803b008c71980e70556014400e88eb11d217a424a87190df211aa00ec02300a20aac005803d001e0074048804c803b116c438400b917e008c005889f001e0cb404288431186039c15f84950e321a3c037810c8017008c00780511c8e231445f800b10860584042876701fe220c18588b3116e230c2148070801722f4007802300a2391c46288c30bd211cc3c9879704fe00f40058cfd0e2a1c5c38c84e9053a1be41968733099a098c6028a8b0c1a358400e860108760c8430d84f909a21b4c2a4872a80df03c4011832f118611540378419099a0a5a037c023065e230c23988bb017218e4444406b85a20dd2022c023001e18e4022406380460cbc048806302be06144d54063828a024406381a912ed01162d489c68047002c4be80230016260a011c00b07fa1c6437c8023116a029c4318473008a255c4c387d902550116022800b004622d4684809f014e159c4bf854f07fa1c5428387710742114422983d7068a041443187190d1e018c46f819d130e01ac2fd863c80d7002c23983fd0e321a3c37c87170daa108c3ea87d10b2a0a9c4c082ab052e182408a85d7087e14d40354063801604344c3402387fa1c6437a86f90846002c0118063013e07e44bd809312ae01cc4b48dc313121c244c388df18c201ba039c00b0126255c0118063013e07e44bd858907fa1c842c9842304221d6404d80728127002c031809f004601141fe8715141a108c0a68d87131225a4242845f04a501ce06588de80c70ff438a8a0d0016018c4b48dc3029e26240f7895680c7002c1fe87170daa1c5421180931b32018c062833900e5024e0058023008a0ff438a8a0d0906051c07c89570fd618f2031c3fd0e2e1b542118d9900c5008e0a283fd0e2e1b5438a8507141a002c007897f081223bc2b1813712d20554062802300e7113c4c440458016260c0058093116a01144c4887f0ebe25a44ab8d87141a1c541fe897c808b002c04988b5001e370c4b4804512fe10642048497029a158c38b89570daa008c0aa897c808b024c4ec800b00e6003c4c0804503da2f1a039c00b00e5024e00580e301261c5c14e809d0a8a038430d409d8016024c38c86f90e2a13a4053886308e6002c4c380db013a16e2071c00b0c1a2a6c4c440e180161f6206dc00b130e218c2888a9d12ae1d7c4c485e90fb2180204ec00b0ac6161c6a9898880e710f445a406b881e2a5a013c32f014e003c2d4875680470ce410881fb033a06940fe80ae8017009c011809d001601ac46189c1037a0c5c2f08271089626ac09b897713420ff438a814b067201e4341406b80d6027400580270e862314266875306a20382035c027013a002c035807308e21d0c05cc8c5099a1122039c8c3138206f4474831711e101ae035809d00160d3c31e80270046003c1648703193202e403940c7918a02444e040b9867231741a98c9c80e721a404887a680d70274005834f0c7a009c007816302722ef417c87c50e0614641d48869041a0f044bb402780460d3c005800f004e01ac31e834504de31c2035c02700460d3c005800f06aa0d5c1a2863d1959009e01185670046342404f80a7013a002c0738027138226b420c84930e2a141c4d181bf08a204ec14b4027814e027407380231a12) (q (ReplayFast.packedGroup 6 0xba003c57f0022022c12280870026000c05e8abf1582018c6f34003811600140018011000e29542bf8245010e140452c8a3500a208745298d2b0d1235ac0cb804b009d001e2bf80050142000e52c8051146a08742bf818100b205d452b808d0006299c0148a5504960734043817d0b36378c42c801c800728d452c8051043a01640ba8a57011a05a40c0801f011607640e8817d14aa0d5c00180870a0214f46f186a30d32065c6a0800704fe34340898a6300b617042e48d2709b629b202dc05104ee0b5439440038b6615fc200824d0a7e04640cd862305b20a14001405994de29a402c8a59003e15fc02d82450b6e01ac043405b94d229640388a668053299c52c8051146a087400f808b02ea295c537821d0afe00542da80090b36021c200824d03360b6401c87110d461a640448dd1009600a408080ae809f15fc04a8a5900a228d410e801f002a090403c819b00720b5c52d8081000a034c06c851504ea09ec02d804303c6077c14c8427096216cc1df401f803e0274061807a804310b44ce401f8042007c008402585b200e2010cb9d009e0014045801f172201f40128acf00420b9c046824d0496076c0eb8bbf17022f245d782d9050a07aa012cbcd173a013c002801f172201f456782e7011a076c0eb8de317922ebc69e83570d52063200fc01f004a00b200fc08f16ea2b3c03e808b173a00841738085000a007c11e8bbf1a562f345c083530d121a2c2808d6b0d5619441308baf0b360772012c595004a05d45ce82e7179600140ed80a6804b00940bc8bca814f167c25e409d946a29640608a64812703c402c408b835a0012032c25d005900e601c806512a900e601c80ba80cb02ec045809d12e602ec03280010012039412f8cf50e361d24049409d805a02ec4bc8977013a0194306825f0152029c4b9842d038215b44b7856712a9029e032810901ad02762ca80b108ea02ea045c08b12e5024e4b9842d070a09142b185a30a8a0162032c06512e5022e4bb8743116501964308971011602040ad80648117037414a81a312ed00e601c897304fe00b405382bb07a225da03ac54b005900e6430803912e501964bb8091116500e600080f500120abc01c80dd0212019406b808080cb0024216825f013a0abc07a827f08e633d438c868f022e01940458009085a01d421980c918f1022e004825f085a25240588c79026202b4219402b891600aa043cba314d602f456a407b94b20b9c05f8ac4808f024c02385b880d71664004404f84b200b2026c04f019e188c026405f805a097412f80c6800b000400280c90126177c0718bde800b0014024c08b0171001600280b900d50016035857f010203a40758123000a0904024805f01c2382c2ef804d17be01ec071408584820042035c06b0afe0904002406b8afe0054040817d0002001404a806b01a6039a002c087000a0042035c0850afe0174079812f0c5e03242ef80e300d632a2079c0e702f903c611e857e81df13f40da8dd480070c8c36786991a82064c250800303e503b60218b5d002100c60008030807f153401f401f848a004200cc019003d01ae00c806a81cf006410540e580321352071c0190fb1038600c82cc81bf00643ce40db80321e6a06bc01902c5032e00c897c8193006432040c78032237a05dc01912d102e600c82d2816f00644c040b58032261a058c0190c7d02ae00c88d0814b006445a403f85fa00fa050c23d0021027e2768558813b03dc68e409b84be00b2018c0190c8200c204cc0191305011618b89bb062e1d0c4e0401980320112026c0010c75003e007804c8127003c457408f801e0262045c00f0241019e0078066800b003c0024025801e0092006c00f0019022600781f6810f003c06b4085801e1912041c00f193d0206007814280ff003c5cc4051801e297a01ec00f1971009e0078cbc8047003c6354019801e00f404080190046014403f813d001e1fec1778a09004d020601e802d0a9a006401f82fb078625b203fc36900a101f60078bb88063003c018406189a606d4030407b801e146201fc00f18ce00fc03d8b52807f003c01f8cbf00e7091402c40638d2e1a2c0174059801e028201fc00f18ce00fc65a80c1163500fe0078c67007e2a3405e8b1a807f003c050800f18ce010c58d8073184200fc031800f00b201f2039c00f1636319c059823d16a500fe0078b1b18ce00fc031c0b316a500fe007804300fe02046b586a918ce325401f80730ac601641208cab06aa098403181db1bd902060078c670a02325403986511bbe32ac1208b5280ff003c021803f18ce068465d84f900fe075c0e78c95184202045a98083198208543968d6b0ca21072041c043007e07d2040c00f0086086c34e870d042a07d4660407f8fb6010a03ec18b177501ce007807316a6319c03dc0b3163501ce007807b151a319c03980a080f7010c0078c67014208f461081bb0aee32ea039c00f037208f461040718b3a00b2037c00f004501b60eb811a80d7255c46f82b5130d009e045802d0786266a011c023004d01a6122813080c7319c65d859b197d002e007800a80a3003c01e8019009b01345dd8ba1043a2b4a026c04d0452055a026cb9904422b22022c0190087003c041403988e6144a016c0010011008e0118b2d043e00ae0078b1e8047088410e800f1985007e0008640803b) (ReplayFast.packedGroup 5 0x133402c86a1000d005606d80df000a02ac03b8079050d004e03a801700d603442ff8ca48023230c05a802700e600a2005c01300b5001e462801f1161000e00c8003002e01ba001c0030086177c010802500060034003801b0136005400180110bbe0084012800d000e006c028800b15ca2cbc01982451569002e2ef8021004a000c006800700360144032809b002200ac00584cb006a02cc01681c51682017c0db81d30d221a4c06580b7168606643868387004500b62ef8021001a009400180070036026c008824501c6339a015ccd3164601440598cd5048a2d5a011c4fd006d006e63a8c0301aa1a4434981990e1a300c63a800918f200b401d80231912185c63f84cf00360e4402483d503a6018460e40078042003400185df000e31fc6448c75150a0ecc60184cf0076072467486910d2606643868037002213e40348c86802b038c6714007802200ac0288131048a001a001c0210bbe000c00a8c7f09da01b4015cb29017a2a7a001c5df00420e5c01584ed19f200bc02e806d0a66011c025802319122c3c61c8c75011a000c09e8b650082006c05b86e305f2015a025c051000f001c59740478766014444b402b8056012c02981d7008d014e015804b0092011e05e8066804b00842ef8545002a01c402540218bbe0084025804303b2017a010c0250a8200840ec8010806f0e442ea85208067003401b8053006608fc60e40338066005c0234053801a2c3c01bc01700ca02cc59180370d1235ac10d823f15d9011e02980ee805b011c016402f805e00b203cc3e7005901de093802c80e70f2c0164025804a00b2010c021005901ae085802c80c7388c016405d9bb200b202dc91b005901666da802c80ab159401640518b3600b2027c421005901362d1802c807f169c0164039805a159c01c4027805a009c01f4009801200b2025cc890046186464140478b2a025a01cc595086500be2ca809e805301dc01c40278b2a061a012c59509c100862ca8248803f28a401c401d867600e200ac783004d004e17c80b4801f0b5443480a480030004340400d872e010c275800b800203b2004c4250041001e05e8aa2800b031401c40038026022c00180070012002c043800d000a2e845bd8595009a0f32002c08b000a003c0c08595017a2b4c5608055009a011a009c00d003e16d41e6400d81920f32005c007003e002c2d584ed17f1002e039857e801315fc12583cd0afe001400381d10006007c0438093047a13b42da800b00120604009807f171a15fc02e8015048e067c0cd800d0049004e05e859b15a1001e2bf8011047a15fc008808b048a021c0038b7b16de004c00181890116))) (q (ReplayFast.packedGroup 3 0x1c54274800f00221abc00289c080230044007800707fa1c5c36a871509d2009c0278075100a201c002804513c209c40a588770292069c24181350266028c2f885c300aa0fb415983ee8023003c0038019003e01141fe871b0e921c5c36a871509d2013c03a809b009a00fc27c89c104e2052c43b8055034e120c09a81330146170c26783ed07de0df401a87f10c9d003e3a18007800e003c02780110c9a1c6c3a48717000600640098028801f013c008864d0e2e0a7403a861300c6038c30d4007809e00443268717053a001c007805a800f013c008864d0e361d2438c86f90e2e0a7438a84e908e2000c00c8013002a) (q (ReplayFast.packedGroup 2 0x33427a4007801200144dc8007057a00640018005094619ec006803d01060be4005400d80721692005c5a5003a19ea003c099000b001400383fd0e2e0a740054007800a001c02780190c9a1c544478a2b001a19945e383e315b100160038005001e223c05b804f0c9a1c5c03a8db0801f02d4002c02707fa) (ReplayFast.packedGroup 1 0x8003000a032c01380291171000e001899d01222682002c0cb05f200c2001c0190bbe0ab45ef4001800a26e403a80190006001c6528001000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22859 : (runProg 6 (evenMask 217) (s22859,get4 s22859 0) p22859).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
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
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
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
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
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
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6709 := (m.poolC false [57, 63] [40] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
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
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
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
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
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
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h62 h64 h70 h78 h87 h88 h90 h110 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u110 (R u109 Z2313 109) 110)
  have u105 := (R u110 (R u109 Z2314 109) 110)
  have u101 := (R u110 (R u109 Z2315 109) 110)
  have u125 := (R u110 (R u109 Z2316 109) 110)
  have u77 := (R u110 (R u109 Z2317 109) 110)
  have u46 := (R u110 Z2329 110)
  have u112 := (R u110 (R u109 (R u78 Z2359 78) 109) 110)
  have u106 := (R u110 (R u109 (R u78 Z2362 78) 109) 110)
  have u102 := (R u110 (R u109 (R u78 Z2364 78) 109) 110)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s22859 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4492 u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1095,(R Z5764 u102 102),Z1095,Z1095⟩,⟨Z2032,(R Z7430 u88 88),Z2032,Z2032⟩,(R Z3073 u64 64)⟩,⟨⟨(R Z190 u72 72),(R Z5004 u102 102),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1361,(R Z6823 u88 88),Z1361,Z1361⟩,⟨(R u45 Z2309 45),(R Z7683 u88 88),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3463⟩,⟨⟨(R u107 Z551 107),(R (R Z5409 u112 112) u124 124),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1547,(R (R Z6973 u70 70) u88 88),Z1547,Z1547⟩,(R u49 Z2588 49),Z3686⟩,⟨⟨Z921,(R (R (R Z5611 u26 26) u90 90) u106 106),Z921,Z921⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7314 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2818,Z4077⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4612 u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1111,(R (R (R Z5854 u106 106) u112 112) u124 124),Z1111,Z1111⟩,⟨Z2063,Z7535,Z2063,Z2063⟩,(R (R u62 (R Z3184 u46 46) 62) u64 64)⟩,⟨⟨(R u8 Z302 8),(R Z5203 u112 112),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1407,(R Z6880 u64 64),Z1407,Z1407⟩,⟨(R u49 Z2495 49),Z7761,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3519⟩,⟨⟨Z605,(R Z5449 u112 112),Z605,Z605⟩,⟨(R Z1593 u23 23),(R Z7018 u70 70),(R Z1593 u23 23),(R Z1593 u23 23)⟩,Z2652,Z3764⟩,⟨⟨Z970,(R (R (R (R Z5629 u26 26) u90 90) u102 102) u124 124),Z970,Z970⟩,⟨(R u43 Z1801 43),(R (R Z7339 u16 16) u88 88),(R u43 Z1801 43),(R u43 Z1801 43)⟩,(R Z2861 u64 64),(R Z4236 u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4922,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z1188 87),(R Z6729 u70 70),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R Z2176 u46 46),Z7601,(R Z2176 u46 46),(R Z2176 u46 46)⟩,(R (R (R Z3316 u112 112) u124 124) u126 126)⟩,⟨⟨(R u8 Z369 8),(R (R Z5243 u26 26) u90 90),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R Z1434 u26 26),(R (R Z6918 u16 16) u70 70),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u113 Z2517 113),Z7792,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3589⟩,⟨⟨(R u110 (R u78 Z716 78) 110),(R (R Z5483 u102 102) u112 112),(R u110 (R u78 Z716 78) 110),(R u110 (R u78 Z716 78) 110)⟩,⟨(R u87 Z1613 87),(R Z7081 u64 64),(R u87 Z1613 87),(R u87 Z1613 87)⟩,(R u113 Z2714 113),Z3823⟩,⟨⟨Z1000,(R (R (R Z5651 u26 26) u90 90) u124 124),Z1000,Z1000⟩,⟨Z1870,(R Z7373 u16 16),Z1870,Z1870⟩,Z2893,(R (R Z4421 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4980 u26 26) u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1223 u23 23),(R Z6771 u16 16),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u107 Z2239 107),(R Z7653 u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3380⟩,⟨⟨Z474,(R (R (R Z5344 u26 26) u90 90) u102 102),Z474,Z474⟩,⟨Z1489,(R Z6940 u70 70),Z1489,Z1489⟩,⟨(R u113 Z2549 113),(R Z7847 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3620⟩,⟨⟨(R u78 Z815 78),(R (R (R Z5593 u26 26) u90 90) u112 112),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1652,(R Z7229 u88 88),Z1652,Z1652⟩,(R (R Z2786 u102 102) u126 126),Z3868⟩,⟨⟨(R Z1037 u88 88),(R Z5706 u124 124),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1949,(R Z7399 u88 88),Z1949,Z1949⟩,(R (R (R Z2996 u90 90) u106 106) u124 124),(R (R (R Z4446 u26 26) u90 90) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4512,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1099,(R Z5789 u102 102),Z1099,Z1099⟩,⟨(R (R Z2048 u101 101) u111 111),Z7449,(R (R Z2048 u101 101) u111 111),(R (R Z2048 u101 101) u111 111)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u1 Z195 1),(R Z5021 u102 102),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1371,Z6842,Z1371,Z1371⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7687 u64 64) u88 88),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3488⟩,⟨⟨Z565,(R (R Z5434 u26 26) u90 90),Z565,Z565⟩,⟨(R (R Z1567 u90 90) u126 126),(R (R Z6978 u70 70) u88 88),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,(R u113 Z2605 113),Z3713⟩,⟨⟨(R Z931 u90 90),(R (R Z5616 u26 26) u90 90),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1746,(R Z7318 u16 16),Z1746,Z1746⟩,(R u87 Z2823 87),(R Z4100 u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4636 u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1115,Z6007,Z1115,Z1115⟩,⟨(R u8 Z2067 8),(R Z7567 u88 88),(R u8 Z2067 8),(R u8 Z2067 8)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u87 Z342 87),(R Z5216 u106 106),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1412,(R Z6886 u70 70),Z1412,Z1412⟩,⟨(R u49 Z2500 49),(R Z7768 u64 64),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3545⟩,⟨⟨Z612,Z5457,Z612,Z612⟩,⟨Z1601,(R (R Z7030 u64 64) u70 70),Z1601,Z1601⟩,Z2670,Z3773⟩,⟨⟨Z982,(R (R Z5634 u26 26) u90 90),Z982,Z982⟩,⟨(R u107 Z1818 107),(R (R Z7352 u16 16) u64 64),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2868,(R Z4304 u124 124)⟩⟩,⟨⟨⟨(R Z87 u70 70),Z4936,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R u87 Z1192 87),Z6739,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u43 Z2213 43),Z7619,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3321⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R Z5255 u124 124),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1447,(R (R Z6923 u16 16) u70 70),Z1447,Z1447⟩,⟨(R u113 Z2521 113),Z7803,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3601⟩,⟨⟨(R Z747 u16 16),(R Z5495 u106 106),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1617,(R Z7112 u88 88),Z1617,Z1617⟩,(R u62 Z2743 62),Z3829⟩,⟨⟨Z1005,(R Z5660 u124 124),Z1005,Z1005⟩,⟨Z1879,(R Z7383 u16 16),Z1879,Z1879⟩,(R u113 Z2928 113),(R (R Z4425 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u8 Z152 8),(R (R Z4984 u26 26) u90 90),(R u8 Z152 8),(R u8 Z152 8)⟩,⟨(R Z1278 u26 26),(R Z6775 u16 16),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u43 Z2244 43),(R Z7658 u88 88),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3412⟩,⟨⟨(R u78 Z486 78),(R (R (R Z5349 u26 26) u90 90) u124 124),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1497,(R (R Z6947 u70 70) u88 88),Z1497,Z1497⟩,(R u113 Z2553 113),Z3637⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5598 u26 26) u90 90),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1661,(R Z7264 u64 64),Z1661,Z1661⟩,Z2792,Z3876⟩,⟨⟨Z1042,(R Z5717 u102 102),Z1042,Z1042⟩,⟨Z1959,Z7412,Z1959,Z1959⟩,(R u43 Z3005 43),(R (R (R Z4450 u26 26) u90 90) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4560 u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1103,(R Z5819 u102 102),Z1103,Z1103⟩,⟨(R u8 Z2053 8),Z7464,(R u8 Z2053 8),(R u8 Z2053 8)⟩,(R u62 (R u45 Z3113 45) 62)⟩,⟨⟨(R u1 Z206 1),(R (R Z5033 u102 102) u124 124),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1384,Z6857,Z1384,Z1384⟩,⟨(R (R Z2456 u46 46) u64 64),(R Z7732 u64 64),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,Z3495⟩,⟨⟨(R Z586 u16 16),(R (R (R Z5438 u26 26) u90 90) u112 112),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1576,(R Z6992 u70 70),Z1576,Z1576⟩,Z2628,Z3735⟩,⟨⟨Z936,(R (R (R Z5620 u26 26) u90 90) u112 112),Z936,Z936⟩,⟨Z1755,(R Z7326 u16 16),Z1755,Z1755⟩,(R u87 Z2833 87),Z4195⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4680 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1139,(R Z6709 u64 64),Z1139,Z1139⟩,⟨(R (R (R Z2097 u72 72) u102 102) u112 112),(R Z7571 u88 88),(R (R (R Z2097 u72 72) u102 102) u112 112),(R (R (R Z2097 u72 72) u102 102) u112 112)⟩,(R (R Z3260 u111 111) u125 125)⟩,⟨⟨(R u8 Z354 8),(R (R Z5235 u26 26) u90 90),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1420,(R Z6895 u70 70),Z1420,Z1420⟩,⟨(R u113 Z2508 113),(R Z7781 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3555⟩,⟨⟨Z617,(R Z5461 u124 124),Z617,Z617⟩,⟨Z1605,(R (R Z7036 u64 64) u70 70),Z1605,Z1605⟩,(R Z2678 u124 124),Z3795⟩,⟨⟨Z991,(R (R (R Z5639 u26 26) u90 90) u106 106),Z991,Z991⟩,⟨Z1850,(R Z7358 u16 16),Z1850,Z1850⟩,Z2877,(R (R Z4320 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4954,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R u87 Z1198 87) u88 88),Z6758,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R u43 Z2222 43),(R Z7645 u88 88),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3327⟩,⟨⟨(R u1 Z411 1),Z5276,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R Z1463 u90 90) u124 124),(R (R Z6927 u16 16) u70 70),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u49 Z2525 49),Z7821,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3610⟩,⟨⟨Z758,(R Z5503 u124 124),Z758,Z758⟩,⟨Z1626,Z7139,Z1626,Z1626⟩,(R u62 Z2751 62),Z3854⟩,⟨⟨Z1019,Z5671,Z1019,Z1019⟩,⟨Z1886,(R (R Z7387 u16 16) u64 64),Z1886,Z1886⟩,(R u62 Z2952 62),(R (R Z4429 u26 26) u90 90)⟩⟩,⟨⟨⟨Z161,(R (R (R Z4988 u26 26) u90 90) u124 124),Z161,Z161⟩,⟨Z1296,Z6783,Z1296,Z1296⟩,⟨(R u43 Z2248 43),(R (R Z7666 u64 64) u88 88),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3432⟩,⟨⟨(R u43 Z519 43),(R Z5368 u112 112),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R Z1516 u77 77) u125 125),(R Z6961 u70 70),(R (R Z1516 u77 77) u125 125),(R (R Z1516 u77 77) u125 125)⟩,(R u113 Z2557 113),Z3649⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5602 u26 26) u90 90) u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1670,(R Z7297 u16 16),Z1670,Z1670⟩,Z2804,Z3881⟩,⟨⟨Z1067,(R (R Z5738 u106 106) u112 112),Z1067,Z1067⟩,⟨(R Z1969 u46 46),Z7419,(R Z1969 u46 46),(R Z1969 u46 46)⟩,(R u43 Z3016 43),(R (R (R Z4457 u26 26) u90 90) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4585,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1107,(R (R Z5838 u106 106) u112 112),Z1107,Z1107⟩,⟨(R u8 Z2058 8),(R Z7503 u88 88),(R u8 Z2058 8),(R u8 Z2058 8)⟩,(R u62 Z3176 62)⟩,⟨⟨(R u8 Z260 8),(R (R Z5048 u112 112) u124 124),(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1389,Z6871,Z1389,Z1389⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7740 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3501⟩,⟨⟨(R Z591 u16 16),Z5443,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1584,(R Z7003 u70 70),Z1584,Z1584⟩,Z2648,Z3760⟩,⟨⟨Z960,(R (R (R Z5625 u26 26) u90 90) u102 102),Z960,Z960⟩,⟨(R Z1780 u102 102),(R (R Z7334 u16 16) u88 88),(R Z1780 u102 102),(R Z1780 u102 102)⟩,Z2844,(R (R Z4204 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4700 u112 112) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1147 u70 70) u88 88),(R (R Z6719 u70 70) u88 88),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7577 u64 64) u88 88),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3299⟩,⟨⟨(R u8 Z360 8),(R (R (R Z5239 u26 26) u90 90) u102 102),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1430,(R (R Z6905 u70 70) u88 88),Z1430,Z1430⟩,⟨(R u113 Z2512 113),(R Z7786 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3575⟩,⟨⟨(R Z639 u14 14),(R Z5475 u106 106),(R Z639 u14 14),(R Z639 u14 14)⟩,⟨(R u87 Z1609 87),(R Z7066 u16 16),(R u87 Z1609 87),(R u87 Z1609 87)⟩,(R u49 Z2688 49),Z3817⟩,⟨⟨Z995,(R (R (R (R Z5644 u26 26) u90 90) u112 112) u124 124),Z995,Z995⟩,⟨Z1862,(R Z7364 u16 16),Z1862,Z1862⟩,(R Z2888 u88 88),(R Z4351 u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4961 u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u8 Z1217 8),(R (R Z6767 u16 16) u88 88),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u107 Z2228 107),(R Z7649 u88 88),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3339⟩,⟨⟨(R u65 Z440 65),(R (R Z5314 u26 26) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1468,(R (R (R Z6931 u16 16) u64 64) u70 70),Z1468,Z1468⟩,⟨(R u49 Z2529 49),Z7833,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3615⟩,⟨⟨(R (R Z776 u77 77) u111 111),(R (R Z5589 u26 26) u90 90),(R (R Z776 u77 77) u111 111),(R (R Z776 u77 77) u111 111)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z7172 u64 64),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,(R (R Z2781 u102 102) u126 126),Z3861⟩,⟨⟨Z1030,(R Z5698 u112 112),Z1030,Z1030⟩,⟨(R u45 Z1898 45),(R Z7392 u16 16),(R u45 Z1898 45),(R u45 Z1898 45)⟩,(R u62 Z2963 62),(R (R (R Z4440 u26 26) u90 90) u102 102)⟩⟩,⟨⟨⟨Z183,(R Z4996 u106 106),Z183,Z183⟩,⟨(R Z1304 u90 90),(R Z6806 u88 88),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u43 Z2252 43),(R (R Z7677 u64 64) u88 88),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3439⟩,⟨⟨(R u43 Z531 43),(R Z5393 u102 102),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u62 Z1523 62),(R Z6967 u70 70),(R u62 Z1523 62),(R u62 Z1523 62)⟩,(R u49 Z2576 49),Z3672⟩,⟨⟨(R Z905 u26 26),(R (R Z5607 u26 26) u90 90),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R Z1676 u88 88),(R (R Z7306 u16 16) u64 64),(R Z1676 u88 88),(R Z1676 u88 88)⟩,(R Z2812 u23 23),Z3886⟩,⟨⟨Z1077,(R Z5746 u112 112),Z1077,Z1077⟩,⟨Z2018,(R Z7425 u88 88),Z2018,Z2018⟩,(R u107 Z3042 107),(R (R Z4466 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4496 u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1096,(R Z5767 u102 102),Z1096,Z1096⟩,⟨(R (R Z2043 u101 101) u111 111),(R (R Z7433 u64 64) u88 88),(R (R Z2043 u101 101) u111 111),(R (R Z2043 u101 101) u111 111)⟩,(R Z3074 u64 64)⟩,⟨⟨(R Z192 u72 72),Z5005,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1362,(R Z6825 u88 88),Z1362,Z1362⟩,⟨(R u45 Z2310 45),(R (R Z7684 u64 64) u88 88),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3464⟩,⟨⟨(R u107 Z554 107),(R (R Z5431 u26 26) u90 90),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u78 Z1548 78),(R (R Z6975 u70 70) u88 88),(R u78 Z1548 78),(R u78 Z1548 78)⟩,(R u49 Z2590 49),Z3707⟩,⟨⟨Z922,(R (R (R Z5612 u26 26) u90 90) u112 112),Z922,Z922⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7315 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u87 Z2820 87),Z4079⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4620,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1112,(R (R Z5856 u106 106) u112 112),Z1112,Z1112⟩,⟨(R u8 Z2064 8),(R Z7538 u64 64),(R u8 Z2064 8),(R u8 Z2064 8)⟩,Z3211⟩,⟨⟨(R u8 Z305 8),(R (R Z5209 u26 26) u90 90),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1408,(R Z6882 u64 64),Z1408,Z1408⟩,⟨(R u49 Z2496 49),Z7764,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3521⟩,⟨⟨Z607,Z5450,Z607,Z607⟩,⟨(R Z1594 u23 23),(R (R Z7021 u64 64) u70 70),(R Z1594 u23 23),(R Z1594 u23 23)⟩,Z2664,Z3765⟩,⟨⟨Z971,(R (R (R Z5631 u26 26) u90 90) u102 102),Z971,Z971⟩,⟨(R u43 Z1802 43),(R (R Z7340 u16 16) u88 88),(R u43 Z1802 43),(R u43 Z1802 43)⟩,(R Z2864 u64 64),Z4240⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4924 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 Z1189 87),(R (R Z6730 u64 64) u70 70),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R Z2177 u46 46),(R Z7604 u64 64),(R Z2177 u46 46),(R Z2177 u46 46)⟩,Z3317⟩,⟨⟨(R u8 Z372 8),(R (R (R Z5244 u26 26) u90 90) u124 124),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R Z1435 u26 26),(R (R Z6919 u16 16) u70 70),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u113 Z2518 113),(R Z7793 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3591⟩,⟨⟨(R u78 (R (R Z718 u70 70) u77 77) 78),(R Z5489 u112 112),(R u78 (R (R Z718 u70 70) u77 77) 78),(R u78 (R (R Z718 u70 70) u77 77) 78)⟩,⟨Z1614,(R Z7094 u64 64),Z1614,Z1614⟩,(R u113 Z2720 113),Z3825⟩,⟨⟨Z1001,(R Z5655 u102 102),Z1001,Z1001⟩,⟨Z1875,(R Z7375 u16 16),Z1875,Z1875⟩,(R u49 Z2895 49),(R (R Z4422 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4981 u26 26) u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1254,(R Z6772 u16 16),Z1254,Z1254⟩,⟨(R u107 Z2240 107),(R Z7654 u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3392⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (R (R Z5346 u26 26) u90 90) u106 106),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1490,(R Z6942 u70 70),Z1490,Z1490⟩,⟨(R u113 Z2550 113),(R Z7848 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3632⟩,⟨⟨(R (R Z828 u72 72) u112 112),(R (R Z5594 u26 26) u90 90),(R (R Z828 u72 72) u112 112),(R (R Z828 u72 72) u112 112)⟩,⟨Z1655,(R Z7234 u88 88),Z1655,Z1655⟩,Z2787,Z3873⟩,⟨⟨(R Z1038 u88 88),(R Z5709 u102 102),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1950,Z7401,Z1950,Z1950⟩,(R (R (R (R Z2998 u90 90) u106 106) u124 124) u126 126),(R (R (R Z4447 u26 26) u90 90) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4520,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1100,(R Z5792 u102 102),Z1100,Z1100⟩,⟨Z2049,Z7453,Z2049,Z2049⟩,(R Z3078 u64 64)⟩,⟨⟨(R u1 Z199 1),(R Z5024 u112 112),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1374,Z6850,Z1374,Z1374⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7695,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3489⟩,⟨⟨Z567,(R (R (R Z5435 u26 26) u90 90) u102 102),Z567,Z567⟩,⟨Z1572,(R (R Z6979 u70 70) u88 88),Z1572,Z1572⟩,(R u113 Z2614 113),Z3716⟩,⟨⟨Z932,(R (R (R Z5617 u26 26) u90 90) u102 102),Z932,Z932⟩,⟨Z1748,(R (R Z7319 u16 16) u64 64),Z1748,Z1748⟩,Z2827,Z4108⟩⟩,⟨⟨⟨Z35,(R (R Z4640 u102 102) u124 124),Z35,Z35⟩,⟨Z1126,(R (R Z6289 u16 16) u64 64),Z1126,Z1126⟩,⟨(R u8 Z2068 8),(R Z7568 u88 88),(R u8 Z2068 8),(R u8 Z2068 8)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u87 Z343 87),(R Z5217 u112 112),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1413,(R (R Z6889 u70 70) u88 88),Z1413,Z1413⟩,⟨(R u49 Z2505 49),Z7772,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3546⟩,⟨⟨Z613,(R Z5458 u106 106),Z613,Z613⟩,⟨Z1602,(R Z7032 u70 70),Z1602,Z1602⟩,Z2673,Z3774⟩,⟨⟨Z986,(R (R (R Z5635 u26 26) u90 90) u124 124),Z986,Z986⟩,⟨Z1837,(R Z7353 u16 16),Z1837,Z1837⟩,Z2869,(R (R Z4317 u26 26) u90 90)⟩⟩,⟨⟨⟨Z88,(R (R Z4939 u26 26) u90 90),Z88,Z88⟩,⟨(R u87 Z1193 87),Z6742,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u43 Z2214 43),(R Z7632 u64 64),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3322⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R Z5263 u112 112),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1456,(R (R Z6924 u16 16) u70 70),Z1456,Z1456⟩,⟨Z2522,(R Z7807 u64 64),Z2522,Z2522⟩,Z3602⟩,⟨⟨(R Z748 u16 16),(R (R Z5496 u106 106) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u87 Z1618 87),(R Z7114 u88 88),(R u87 Z1618 87),(R u87 Z1618 87)⟩,(R u62 Z2748 62),Z3830⟩,⟨⟨Z1007,Z5662,Z1007,Z1007⟩,⟨Z1880,(R Z7384 u16 16),Z1880,Z1880⟩,(R u113 Z2934 113),(R (R Z4426 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u8 Z158 8),(R (R (R Z4985 u26 26) u90 90) u106 106),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R Z1279 u26 26),(R Z6776 u16 16),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u43 Z2245 43),(R (R Z7659 u64 64) u88 88),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3413⟩,⟨⟨(R u78 Z496 78),(R (R Z5351 u26 26) u90 90),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1503,(R Z6955 u70 70),Z1503,Z1503⟩,(R u113 Z2554 113),Z3639⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5599 u26 26) u90 90),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1663,Z7279,Z1663,Z1663⟩,Z2793,Z3878⟩,⟨⟨(R Z1063 u23 23),(R Z5725 u102 102),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1962,Z7413,Z1962,Z1962⟩,(R u43 Z3007 43),(R (R (R Z4451 u26 26) u90 90) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4568 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1104,(R (R Z5828 u102 102) u112 112),Z1104,Z1104⟩,⟨Z2054,Z7475,Z2054,Z2054⟩,(R u62 (R u45 Z3115 45) 62)⟩,⟨⟨(R u1 Z213 1),(R (R Z5042 u106 106) u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1385,Z6863,Z1385,Z1385⟩,⟨(R (R Z2457 u16 16) u46 46),Z7733,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,Z3496⟩,⟨⟨(R Z587 u16 16),(R (R Z5439 u26 26) u90 90),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1578,(R Z6995 u70 70),Z1578,Z1578⟩,Z2633,Z3756⟩,⟨⟨(R Z957 u23 23),(R (R Z5621 u26 26) u90 90),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1756,(R Z7328 u16 16),Z1756,Z1756⟩,Z2834,(R (R Z4201 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4684 u106 106) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1142 u70 70) u88 88),(R Z6713 u70 70),(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨(R (R (R Z2099 u72 72) u102 102) u112 112),(R Z7572 u88 88),(R (R (R Z2099 u72 72) u102 102) u112 112),(R (R (R Z2099 u72 72) u102 102) u112 112)⟩,(R (R Z3261 u111 111) u125 125)⟩,⟨⟨(R u8 Z356 8),(R (R Z5236 u26 26) u90 90),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1421,(R Z6897 u70 70),Z1421,Z1421⟩,⟨(R u113 Z2509 113),Z7782,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3557⟩,⟨⟨(R u45 Z631 45),Z5463,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u87 Z1606 87),(R (R Z7056 u16 16) u88 88),(R u87 Z1606 87),(R u87 Z1606 87)⟩,Z2681,Z3800⟩,⟨⟨Z992,(R (R (R (R Z5640 u26 26) u90 90) u106 106) u124 124),Z992,Z992⟩,⟨Z1853,(R Z7360 u16 16),Z1853,Z1853⟩,Z2878,(R Z4340 u102 102)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4955,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R u87 Z1199 87) u88 88),(R Z6764 u16 16),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R u43 Z2223 43),(R Z7646 u88 88),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3328⟩,⟨⟨(R u1 Z414 1),(R (R Z5298 u106 106) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1465 u90 90) u124 124),(R (R Z6928 u16 16) u70 70),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u49 Z2526 49),(R Z7826 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3612⟩,⟨⟨(R (R Z772 u77 77) u111 111),(R Z5507 u124 124),(R (R Z772 u77 77) u111 111),(R (R Z772 u77 77) u111 111)⟩,⟨Z1627,Z7141,Z1627,Z1627⟩,(R u62 Z2754 62),Z3858⟩,⟨⟨Z1023,(R Z5672 u102 102),Z1023,Z1023⟩,⟨Z1887,(R Z7388 u16 16),Z1887,Z1887⟩,(R u62 Z2957 62),(R (R Z4430 u26 26) u90 90)⟩⟩,⟨⟨⟨Z176,(R (R Z4990 u26 26) u90 90),Z176,Z176⟩,⟨Z1299,Z6787,Z1299,Z1299⟩,⟨(R u43 Z2249 43),(R Z7669 u88 88),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3433⟩,⟨⟨(R u43 Z521 43),(R Z5377 u112 112),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R (R Z1517 u77 77) u125 125),(R Z6962 u70 70),(R (R Z1517 u77 77) u125 125),(R (R Z1517 u77 77) u125 125)⟩,(R u113 Z2558 113),Z3651⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5603 u26 26) u90 90) u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1672 u88 88),(R Z7298 u16 16),(R Z1672 u88 88),(R Z1672 u88 88)⟩,(R Z2809 u23 23),Z3882⟩,⟨⟨(R Z1068 u23 23),(R (R Z5740 u106 106) u124 124),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1996,(R Z7422 u64 64),Z1996,Z1996⟩,(R u43 Z3018 43),(R (R (R Z4458 u26 26) u90 90) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4588,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1108,(R Z5842 u106 106),Z1108,Z1108⟩,⟨(R u8 Z2059 8),(R Z7507 u88 88),(R u8 Z2059 8),(R u8 Z2059 8)⟩,(R (R u62 (R Z3179 u46 46) 62) u64 64)⟩,⟨⟨(R u8 Z263 8),(R Z5050 u112 112),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1391,Z6872,Z1391,Z1391⟩,⟨(R u49 Z2490 49),Z7746,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3503⟩,⟨⟨Z596,Z5445,Z596,Z596⟩,⟨Z1585,(R Z7005 u70 70),Z1585,Z1585⟩,Z2649,Z3761⟩,⟨⟨(R Z962 u23 23),(R (R (R (R Z5626 u26 26) u90 90) u102 102) u106 106),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R (R Z1782 u102 102) u106 106),(R (R Z7335 u16 16) u88 88),(R (R Z1782 u102 102) u106 106),(R (R Z1782 u102 102) u106 106)⟩,Z2847,Z4213⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4708 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z1185 87),(R Z6722 u70 70),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z7584,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R (R (R Z3311 u112 112) u124 124) u126 126)⟩,⟨⟨(R u8 Z363 8),(R (R Z5240 u26 26) u90 90),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1431,(R Z6908 u70 70),Z1431,Z1431⟩,⟨(R u113 Z2513 113),Z7787,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3578⟩,⟨⟨(R u78 Z709 78),(R Z5476 u112 112),(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1610,(R (R Z7067 u16 16) u64 64),Z1610,Z1610⟩,(R u49 Z2692 49),Z3818⟩,⟨⟨Z996,(R (R (R Z5646 u26 26) u90 90) u112 112),Z996,Z996⟩,⟨Z1863,(R Z7366 u16 16),Z1863,Z1863⟩,(R Z2889 u88 88),Z4356⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4962,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u8 Z1218 8),(R Z6768 u16 16),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u107 Z2229 107),(R Z7650 u88 88),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3341⟩,⟨⟨(R u65 Z446 65),(R (R Z5340 u26 26) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1469,(R Z6933 u70 70),Z1469,Z1469⟩,⟨(R u49 Z2530 49),Z7838,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3616⟩,⟨⟨(R u78 Z804 78),(R (R (R Z5590 u26 26) u90 90) u102 102),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z7174 u16 16),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,(R Z2782 u126 126),Z3863⟩,⟨⟨Z1031,(R (R Z5699 u112 112) u124 124),Z1031,Z1031⟩,⟨(R u45 Z1904 45),(R Z7393 u16 16),(R u45 Z1904 45),(R u45 Z1904 45)⟩,(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R Z4442 u26 26) u90 90)⟩⟩,⟨⟨⟨Z187,(R Z4997 u112 112),Z187,Z187⟩,⟨(R Z1305 u90 90),Z6812,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u107 Z2277 107),(R Z7678 u88 88),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3445⟩,⟨⟨(R u107 Z545 107),(R Z5400 u124 124),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u62 Z1528 62),(R Z6968 u70 70),(R u62 Z1528 62),(R u62 Z1528 62)⟩,(R u49 Z2578 49),Z3680⟩,⟨⟨Z906,(R (R Z5608 u26 26) u90 90),Z906,Z906⟩,⟨(R Z1677 u88 88),(R (R Z7308 u16 16) u88 88),(R Z1677 u88 88),(R Z1677 u88 88)⟩,(R Z2813 u23 23),Z4064⟩,⟨⟨(R u87 Z1082 87),(R Z5751 u124 124),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2020,(R Z7426 u88 88),Z2020,Z2020⟩,(R u107 Z3044 107),(R (R Z4468 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4501 u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1097,(R Z5769 u112 112),Z1097,Z1097⟩,⟨(R (R Z2044 u101 101) u111 111),Z7440,(R (R Z2044 u101 101) u111 111),(R (R Z2044 u101 101) u111 111)⟩,(R Z3075 u64 64)⟩,⟨⟨(R Z193 u72 72),(R Z5007 u112 112),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1365,(R (R Z6828 u64 64) u88 88),Z1365,Z1365⟩,⟨(R u45 Z2311 45),(R Z7685 u88 88),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3465⟩,⟨⟨(R u107 Z557 107),(R (R Z5432 u26 26) u90 90),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u78 Z1553 78),(R (R Z6976 u70 70) u88 88),(R u78 Z1553 78),(R u78 Z1553 78)⟩,(R u49 Z2591 49),Z3708⟩,⟨⟨Z925,(R (R Z5613 u26 26) u90 90),Z925,Z925⟩,⟨Z1731,(R Z7316 u16 16),Z1731,Z1731⟩,Z2821,Z4088⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4628 u102 102) u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1113,(R (R Z5867 u112 112) u124 124),Z1113,Z1113⟩,⟨(R u8 Z2065 8),Z7562,(R u8 Z2065 8),(R u8 Z2065 8)⟩,Z3226⟩,⟨⟨(R u8 Z309 8),Z5210,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1409,(R Z6883 u64 64),Z1409,Z1409⟩,⟨(R u49 Z2497 49),(R Z7765 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3522⟩,⟨⟨Z608,(R Z5451 u124 124),Z608,Z608⟩,⟨Z1599,(R Z7023 u70 70),Z1599,Z1599⟩,Z2666,Z3767⟩,⟨⟨(R u87 Z979 87),(R (R (R Z5632 u26 26) u90 90) u106 106),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1807,(R (R Z7341 u16 16) u88 88),Z1807,Z1807⟩,(R Z2865 u64 64),Z4280⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4932 u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z1190 87),(R Z6732 u16 16),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R Z2178 u46 46),Z7608,(R Z2178 u46 46),(R Z2178 u46 46)⟩,Z3318⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (R Z5246 u26 26) u90 90),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1444,(R (R (R Z6920 u16 16) u70 70) u88 88),Z1444,Z1444⟩,⟨(R u113 Z2519 113),(R Z7795 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3598⟩,⟨⟨Z724,(R Z5491 u124 124),Z724,Z724⟩,⟨(R u87 Z1615 87),(R Z7108 u88 88),(R u87 Z1615 87),(R u87 Z1615 87)⟩,Z2734,Z3826⟩,⟨⟨Z1002,(R Z5658 u112 112),Z1002,Z1002⟩,⟨Z1876,(R (R Z7376 u16 16) u64 64),Z1876,Z1876⟩,(R u49 Z2902 49),(R (R Z4423 u26 26) u90 90)⟩⟩,⟨⟨⟨Z141,(R (R Z4982 u26 26) u90 90),Z141,Z141⟩,⟨(R Z1275 u26 26),(R Z6773 u16 16),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R (R u107 (R Z2241 u105 105) 107) u111 111),(R Z7655 u88 88),(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R u107 (R Z2241 u105 105) 107) u111 111)⟩,Z3395⟩,⟨⟨(R Z481 u14 14),(R (R (R Z5347 u26 26) u90 90) u112 112),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1493,(R (R Z6945 u64 64) u70 70),Z1493,Z1493⟩,⟨(R u113 Z2551 113),(R Z7851 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3633⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5595 u26 26) u90 90) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1657,(R (R Z7237 u64 64) u88 88),Z1657,Z1657⟩,Z2789,Z3874⟩,⟨⟨(R Z1040 u88 88),(R Z5711 u106 106),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1955,Z7406,Z1955,Z1955⟩,Z2999,(R (R (R Z4448 u26 26) u90 90) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4532 u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1101,Z5798,Z1101,Z1101⟩,⟨Z2050,Z7457,Z2050,Z2050⟩,(R u62 (R u45 Z3108 45) 62)⟩,⟨⟨(R u1 Z200 1),(R (R Z5031 u102 102) u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1375,Z6852,Z1375,Z1375⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7704 u64 64),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3491⟩,⟨⟨Z568,(R (R Z5436 u26 26) u90 90),Z568,Z568⟩,⟨Z1573,(R (R Z6980 u70 70) u88 88),Z1573,Z1573⟩,(R u113 Z2617 113),Z3719⟩,⟨⟨(R Z933 u90 90),(R (R Z5618 u26 26) u90 90),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1749,(R (R Z7320 u16 16) u88 88),Z1749,Z1749⟩,(R u87 Z2829 87),Z4120⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4648 u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1128,(R Z6597 u64 64),Z1128,Z1128⟩,⟨(R u8 Z2069 8),(R Z7569 u88 88),(R u8 Z2069 8),(R u8 Z2069 8)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u87 Z346 87),(R Z5219 u124 124),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1418,(R Z6891 u70 70),Z1418,Z1418⟩,⟨(R u113 Z2506 113),(R Z7775 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3551⟩,⟨⟨Z614,(R Z5459 u112 112),Z614,Z614⟩,⟨(R u87 Z1603 87),(R (R Z7033 u64 64) u70 70),(R u87 Z1603 87),(R u87 Z1603 87)⟩,(R Z2675 u124 124),Z3793⟩,⟨⟨Z989,(R (R Z5637 u26 26) u90 90),Z989,Z989⟩,⟨Z1840,(R Z7354 u16 16),Z1840,Z1840⟩,Z2871,(R (R Z4318 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4949 u124 124),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z1194 87),Z6744,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u43 Z2218 43),(R Z7639 u88 88),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z3323⟩,⟨⟨Z406,(R Z5265 u124 124),Z406,Z406⟩,⟨(R (R Z1461 u90 90) u124 124),(R (R Z6925 u16 16) u70 70),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u49 Z2523 49),(R Z7817 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3608⟩,⟨⟨(R Z749 u16 16),(R Z5499 u112 112),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1621,(R (R Z7117 u64 64) u88 88),Z1621,Z1621⟩,(R u62 Z2749 62),Z3831⟩,⟨⟨Z1017,(R Z5664 u102 102),Z1017,Z1017⟩,⟨Z1882,(R Z7385 u16 16),Z1882,Z1882⟩,(R u62 Z2947 62),(R (R Z4427 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u8 Z159 8),(R (R (R Z4986 u26 26) u90 90) u112 112),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1292,(R Z6777 u16 16),Z1292,Z1292⟩,⟨(R u43 Z2246 43),(R Z7663 u88 88),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3415⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z5352,(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨(R Z1514 u125 125),(R (R Z6958 u64 64) u70 70),(R Z1514 u125 125),(R Z1514 u125 125)⟩,(R u113 Z2555 113),Z3641⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5600 u26 26) u90 90) u102 102),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1664,(R Z7293 u16 16),Z1664,Z1664⟩,Z2795,Z3879⟩,⟨⟨(R Z1064 u23 23),(R (R Z5727 u102 102) u112 112),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R Z1964 u46 46),Z7414,(R Z1964 u46 46),(R Z1964 u46 46)⟩,(R u43 Z3009 43),(R (R (R Z4452 u26 26) u90 90) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4576,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1105,(R (R Z5831 u102 102) u112 112),Z1105,Z1105⟩,⟨(R u8 Z2056 8),(R Z7489 u88 88),(R u8 Z2056 8),(R u8 Z2056 8)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u65 Z232 65),(R (R Z5044 u106 106) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1387,Z6869,Z1387,Z1387⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),Z7737,(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,Z3498⟩,⟨⟨(R Z588 u16 16),(R (R (R Z5440 u26 26) u90 90) u124 124),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1579,(R Z6997 u70 70),Z1579,Z1579⟩,Z2645,Z3758⟩,⟨⟨(R Z958 u23 23),(R (R (R Z5622 u26 26) u90 90) u124 124),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R (R Z1778 u102 102) u106 106),(R (R Z7331 u16 16) u64 64),(R (R Z1778 u102 102) u106 106),(R (R Z1778 u102 102) u106 106)⟩,Z2840,(R (R Z4202 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4692 u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1145 u70 70) u88 88),(R (R Z6715 u16 16) u70 70),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨(R (R Z2100 u72 72) u112 112),(R Z7574 u88 88),(R (R Z2100 u72 72) u112 112),(R (R Z2100 u72 72) u112 112)⟩,(R Z3262 u111 111)⟩,⟨⟨(R u8 Z357 8),(R (R Z5237 u26 26) u90 90),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1422,(R (R Z6900 u64 64) u70 70),Z1422,Z1422⟩,⟨(R u113 Z2510 113),Z7783,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3559⟩,⟨⟨(R u45 Z633 45),(R Z5473 u102 102),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u87 Z1607 87),(R Z7062 u16 16),(R u87 Z1607 87),(R u87 Z1607 87)⟩,(R u49 Z2682 49),Z3810⟩,⟨⟨Z993,(R (R (R Z5642 u26 26) u90 90) u106 106),Z993,Z993⟩,⟨Z1858,(R (R Z7361 u16 16) u64 64),Z1858,Z1858⟩,Z2880,(R Z4348 u106 106)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4959,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u8 Z1213 8),(R Z6765 u16 16),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u43 Z2224 43),(R Z7647 u88 88),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3333⟩,⟨⟨(R u1 Z417 1),(R (R Z5304 u112 112) u124 124),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1466,(R (R Z6929 u16 16) u70 70),Z1466,Z1466⟩,⟨(R u49 Z2527 49),(R Z7831 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3613⟩,⟨⟨(R (R Z773 u77 77) u111 111),(R (R Z5587 u26 26) u90 90),(R (R Z773 u77 77) u111 111),(R (R Z773 u77 77) u111 111)⟩,⟨Z1630,(R Z7144 u64 64),Z1630,Z1630⟩,Z2757,Z3859⟩,⟨⟨Z1024,(R Z5683 u102 102),Z1024,Z1024⟩,⟨Z1889,(R Z7389 u16 16),Z1889,Z1889⟩,(R u62 Z2958 62),(R (R Z4431 u26 26) u90 90)⟩⟩,⟨⟨⟨Z177,Z4991,Z177,Z177⟩,⟨(R Z1301 u90 90),Z6796,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u43 Z2250 43),(R (R Z7672 u64 64) u88 88),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3434⟩,⟨⟨(R u43 Z522 43),(R Z5382 u102 102),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R Z1518 u77 77) u125 125),(R Z6964 u70 70),(R (R Z1518 u77 77) u125 125),(R (R Z1518 u77 77) u125 125)⟩,Z2574,Z3654⟩,⟨⟨Z883,(R (R Z5604 u26 26) u90 90),Z883,Z883⟩,⟨(R Z1673 u88 88),(R Z7301 u16 16),(R Z1673 u88 88),(R Z1673 u88 88)⟩,(R Z2810 u23 23),Z3883⟩,⟨⟨(R u87 Z1070 87),(R Z5742 u106 106),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z2006,(R Z7423 u88 88),Z2006,Z2006⟩,(R u107 Z3037 107),(R (R (R Z4459 u26 26) u90 90) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4592 u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1109,(R Z5843 u112 112),Z1109,Z1109⟩,⟨Z2060,(R (R Z7511 u64 64) u88 88),Z2060,Z2060⟩,(R (R u62 (R Z3181 u46 46) 62) u64 64)⟩,⟨⟨(R Z272 u14 14),(R Z5055 u124 124),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1394,(R Z6873 u64 64),Z1394,Z1394⟩,⟨(R u49 Z2491 49),(R Z7747 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3506⟩,⟨⟨Z599,Z5447,Z599,Z599⟩,⟨Z1588,(R Z7007 u70 70),Z1588,Z1588⟩,Z2650,Z3762⟩,⟨⟨(R u87 Z967 87),(R (R (R (R Z5627 u26 26) u90 90) u102 102) u112 112),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u43 Z1789 43),(R (R Z7337 u16 16) u88 88),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2853,Z4215⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4712 u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 Z1186 87),(R Z6725 u70 70),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z7593,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R (R (R Z3313 u112 112) u124 124) u126 126)⟩,⟨⟨(R u8 Z365 8),(R (R (R Z5241 u26 26) u90 90) u106 106),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1432,(R Z6913 u70 70),Z1432,Z1432⟩,⟨(R u113 Z2515 113),(R Z7790 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3581⟩,⟨⟨(R u110 (R u78 Z710 78) 110),(R Z5478 u124 124),(R u110 (R u78 Z710 78) 110),(R u110 (R u78 Z710 78) 110)⟩,⟨Z1611,(R Z7070 u88 88),Z1611,Z1611⟩,(R u49 Z2694 49),Z3820⟩,⟨⟨Z998,(R (R (R Z5647 u26 26) u90 90) u124 124),Z998,Z998⟩,⟨Z1866,(R (R Z7369 u16 16) u64 64),Z1866,Z1866⟩,(R Z2891 u88 88),Z4365⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4963 u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u8 Z1220 8),(R Z6769 u16 16),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u107 Z2230 107),(R (R Z7651 u64 64) u88 88),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3375⟩,⟨⟨Z459,(R (R Z5341 u26 26) u90 90),Z459,Z459⟩,⟨Z1471,(R (R Z6934 u70 70) u88 88),Z1471,Z1471⟩,⟨(R u49 Z2531 49),(R Z7839 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3618⟩,⟨⟨(R u78 Z806 78),(R (R Z5591 u26 26) u90 90),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z7184 u16 16),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R (R Z2784 u102 102) u126 126),Z3864⟩,⟨⟨Z1035,(R Z5701 u112 112),Z1035,Z1035⟩,⟨(R u45 Z1905 45),(R (R Z7394 u16 16) u64 64),(R u45 Z1905 45),(R u45 Z1905 45)⟩,(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R Z4444 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z188 u72 72),(R Z4999 u124 124),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1306,(R Z6819 u88 88),Z1306,Z1306⟩,⟨(R u45 Z2306 45),(R Z7680 u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3460⟩,⟨⟨(R u107 Z547 107),(R (R Z5403 u106 106) u112 112),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u62 Z1534 62),(R (R Z6970 u64 64) u70 70),(R u62 Z1534 62),(R u62 Z1534 62)⟩,(R u49 Z2579 49),Z3683⟩,⟨⟨(R Z907 u26 26),(R (R (R Z5609 u26 26) u90 90) u102 102),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7310 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2815,(R (R Z4070 u26 26) u90 90)⟩,⟨⟨(R u87 Z1083 87),(R (R Z5762 u102 102) u106 106),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2021,(R Z7428 u88 88),Z2021,Z2021⟩,(R u107 Z3045 107),Z4480⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4503 u124 124),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1098,(R Z5778 u106 106),Z1098,Z1098⟩,⟨(R Z2047 u111 111),Z7448,(R Z2047 u111 111),(R Z2047 u111 111)⟩,Z3076⟩,⟨⟨Z194,(R Z5016 u112 112),Z194,Z194⟩,⟨Z1369,Z6833,Z1369,Z1369⟩,⟨(R (R u45 Z2312 45) u46 46),(R (R Z7686 u64 64) u88 88),(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,Z3467⟩,⟨⟨(R u107 Z558 107),(R (R Z5433 u26 26) u90 90),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u78 Z1559 78),(R (R Z6977 u70 70) u88 88),(R u78 Z1559 78),(R u78 Z1559 78)⟩,(R u113 Z2602 113),Z3712⟩,⟨⟨(R Z930 u90 90),(R (R (R Z5614 u26 26) u90 90) u124 124),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1742,(R Z7317 u16 16),Z1742,Z1742⟩,(R u87 Z2822 87),(R Z4092 u102 102)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4632 u102 102) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1114,Z6005,Z1114,Z1114⟩,⟨Z2066,(R Z7563 u64 64),Z2066,Z2066⟩,(R Z3232 u64 64)⟩,⟨⟨(R u87 Z340 87),Z5211,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1411,(R (R Z6885 u16 16) u70 70),Z1411,Z1411⟩,⟨(R u49 Z2499 49),Z7766,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3525⟩,⟨⟨Z609,Z5455,Z609,Z609⟩,⟨(R u87 Z1600 87),(R (R Z7026 u64 64) u70 70),(R u87 Z1600 87),(R u87 Z1600 87)⟩,Z2667,Z3769⟩,⟨⟨(R u87 Z980 87),(R (R (R Z5633 u26 26) u90 90) u112 112),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u107 Z1815 107),(R (R (R Z7342 u16 16) u64 64) u88 88),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R Z2866 u64 64),Z4300⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4934 u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z1191 87),(R Z6736 u88 88),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u43 Z2212 43),Z7614,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3320⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R Z5253 u112 112),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1445,(R (R Z6922 u16 16) u70 70),Z1445,Z1445⟩,⟨(R u113 Z2520 113),(R Z7796 u64 64),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3599⟩,⟨⟨(R Z746 u16 16),(R (R Z5494 u106 106) u112 112),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u87 Z1616 87),(R Z7109 u88 88),(R u87 Z1616 87),(R u87 Z1616 87)⟩,(R u62 Z2742 62),Z3828⟩,⟨⟨Z1004,Z5659,Z1004,Z1004⟩,⟨Z1877,(R (R Z7382 u16 16) u64 64),Z1877,Z1877⟩,Z2916,(R (R Z4424 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u8 Z146 8),(R (R (R Z4983 u26 26) u90 90) u102 102),(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R Z1276 u26 26),(R Z6774 u16 16),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u43 Z2243 43),(R Z7656 u88 88),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3399⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R Z5348 u26 26) u90 90),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1494,(R Z6946 u70 70),Z1494,Z1494⟩,⟨(R u113 Z2552 113),(R Z7852 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3635⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5597 u26 26) u90 90),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1658,Z7261,Z1658,Z1658⟩,Z2790,Z3875⟩,⟨⟨(R Z1041 u88 88),Z5716,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1956,(R Z7411 u88 88),Z1956,Z1956⟩,(R u43 Z3002 43),(R (R (R Z4449 u26 26) u90 90) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4556,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1102,(R (R Z5818 u102 102) u112 112),Z1102,Z1102⟩,⟨Z2051,(R Z7460 u64 64),Z2051,Z2051⟩,(R u62 (R u45 Z3111 45) 62)⟩,⟨⟨(R u1 Z201 1),(R Z5032 u102 102),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1383,(R Z6855 u64 64),Z1383,Z1383⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7718,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3493⟩,⟨⟨Z579,(R (R (R Z5437 u26 26) u90 90) u106 106),Z579,Z579⟩,⟨Z1575,(R (R (R Z6981 u64 64) u70 70) u88 88),Z1575,Z1575⟩,Z2626,Z3733⟩,⟨⟨(R Z934 u90 90),(R (R (R Z5619 u26 26) u90 90) u106 106),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1754,(R Z7323 u16 16),Z1754,Z1754⟩,Z2830,Z4193⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4676 u106 106) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1130,(R Z6599 u64 64),Z1130,Z1130⟩,⟨Z2081,(R Z7570 u88 88),Z2081,Z2081⟩,Z3246⟩,⟨⟨(R Z348 u72 72),Z5221,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1419,(R Z6892 u70 70),Z1419,Z1419⟩,⟨(R u113 Z2507 113),Z7778,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3553⟩,⟨⟨Z616,Z5460,Z616,Z616⟩,⟨Z1604,(R (R Z7035 u64 64) u70 70),Z1604,Z1604⟩,(R Z2676 u124 124),Z3794⟩,⟨⟨Z990,(R (R (R (R Z5638 u26 26) u90 90) u106 106) u112 112),Z990,Z990⟩,⟨Z1849,(R Z7356 u16 16),Z1849,Z1849⟩,Z2874,(R (R Z4319 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4953 u26 26) u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R u87 Z1196 87) u88 88),(R Z6747 u64 64),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R u43 Z2221 43),(R Z7643 u88 88),(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z3325⟩,⟨⟨(R u1 Z408 1),(R Z5269 u102 102),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1462 u90 90) u124 124),(R (R Z6926 u16 16) u70 70),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u49 Z2524 49),Z7819,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3609⟩,⟨⟨Z750,(R (R Z5500 u112 112) u124 124),Z750,Z750⟩,⟨Z1625,Z7131,Z1625,Z1625⟩,Z2750,Z3835⟩,⟨⟨Z1018,(R Z5666 u106 106),Z1018,Z1018⟩,⟨Z1884,(R Z7386 u16 16),Z1884,Z1884⟩,Z2949,(R (R Z4428 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u8 Z160 8),(R (R Z4987 u26 26) u90 90),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1293,(R (R Z6778 u16 16) u64 64),Z1293,Z1293⟩,⟨(R u43 Z2247 43),(R Z7665 u88 88),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3417⟩,⟨⟨Z512,(R Z5365 u102 102),Z512,Z512⟩,⟨(R (R Z1515 u77 77) u125 125),(R (R Z6959 u70 70) u88 88),(R (R Z1515 u77 77) u125 125),(R (R Z1515 u77 77) u125 125)⟩,(R u113 Z2556 113),Z3644⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5601 u26 26) u90 90),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1667,(R (R Z7295 u16 16) u88 88),Z1667,Z1667⟩,Z2801,Z3880⟩,⟨⟨(R Z1065 u23 23),(R Z5728 u102 102),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R Z1967 u46 46),Z7415,(R Z1967 u46 46),(R Z1967 u46 46)⟩,(R u43 Z3011 43),(R (R Z4456 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4580 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1106,(R (R Z5836 u102 102) u124 124),Z1106,Z1106⟩,⟨Z2057,(R Z7502 u88 88),Z2057,Z2057⟩,(R u62 Z3165 62)⟩,⟨⟨(R u8 Z251 8),(R Z5046 u106 106),(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1388,Z6870,Z1388,Z1388⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z7739,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,Z3500⟩,⟨⟨(R Z590 u16 16),(R (R Z5442 u26 26) u90 90),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1582,(R Z7002 u70 70),Z1582,Z1582⟩,Z2646,Z3759⟩,⟨⟨(R Z959 u23 23),(R (R Z5624 u26 26) u90 90),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R (R Z1779 u102 102) u106 106),(R (R Z7333 u16 16) u88 88),(R (R Z1779 u102 102) u106 106),(R (R Z1779 u102 102) u106 106)⟩,Z2841,(R (R Z4203 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4696 u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1146 u70 70),(R Z6718 u70 70),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R (R (R Z2101 u72 72) u102 102) u112 112),(R Z7575 u88 88),(R (R (R Z2101 u72 72) u102 102) u112 112),(R (R (R Z2101 u72 72) u102 102) u112 112)⟩,(R (R Z3263 u111 111) u125 125)⟩,⟨⟨(R u8 Z359 8),(R (R Z5238 u26 26) u90 90),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1423,(R Z6904 u70 70),Z1423,Z1423⟩,⟨(R u113 Z2511 113),Z7785,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3572⟩,⟨⟨(R u45 Z634 45),Z5474,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1608,(R Z7063 u16 16),Z1608,Z1608⟩,(R u49 Z2687 49),Z3816⟩,⟨⟨Z994,(R (R (R Z5643 u26 26) u90 90) u112 112),Z994,Z994⟩,⟨Z1859,(R Z7362 u16 16),Z1859,Z1859⟩,Z2883,(R Z4349 u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4960 u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u8 Z1215 8),(R Z6766 u16 16),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u43 Z2225 43),(R Z7648 u88 88),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3337⟩,⟨⟨(R u65 Z434 65),(R Z5306 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1467,(R (R Z6930 u16 16) u70 70),Z1467,Z1467⟩,⟨(R u49 Z2528 49),(R Z7832 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3614⟩,⟨⟨(R (R Z774 u77 77) u111 111),(R (R Z5588 u26 26) u90 90),(R (R Z774 u77 77) u111 111),(R (R Z774 u77 77) u111 111)⟩,⟨Z1636,(R Z7157 u64 64),Z1636,Z1636⟩,Z2773,Z3860⟩,⟨⟨Z1029,(R (R Z5693 u106 106) u112 112),Z1029,Z1029⟩,⟨(R u45 Z1892 45),(R (R Z7391 u16 16) u64 64),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2960,(R (R Z4432 u26 26) u90 90)⟩⟩,⟨⟨⟨Z182,Z4992,Z182,Z182⟩,⟨(R Z1302 u90 90),Z6800,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u43 Z2251 43),(R Z7674 u88 88),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3437⟩,⟨⟨(R u43 Z525 43),(R (R Z5392 u102 102) u112 112),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1519,(R Z6965 u70 70),Z1519,Z1519⟩,Z2575,Z3670⟩,⟨⟨(R Z904 u26 26),(R (R (R Z5605 u26 26) u90 90) u124 124),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R Z1675 u88 88),(R Z7303 u16 16),(R Z1675 u88 88),(R Z1675 u88 88)⟩,(R Z2811 u23 23),Z3885⟩,⟨⟨Z1076,(R (R Z5744 u112 112) u124 124),Z1076,Z1076⟩,⟨Z2017,(R Z7424 u88 88),Z2017,Z2017⟩,(R u107 Z3041 107),(R (R (R Z4460 u26 26) u90 90) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4600 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1110,(R (R Z5853 u106 106) u112 112),Z1110,Z1110⟩,⟨(R u8 Z2062 8),Z7526,(R u8 Z2062 8),(R u8 Z2062 8)⟩,(R (R u62 (R Z3182 u46 46) 62) u64 64)⟩,⟨⟨Z300,(R (R Z5195 u26 26) u90 90),Z300,Z300⟩,⟨Z1395,(R Z6877 u64 64),Z1395,Z1395⟩,⟨(R u49 Z2492 49),(R Z7758 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3517⟩,⟨⟨Z602,(R Z5448 u106 106),Z602,Z602⟩,⟨Z1591,(R (R Z7008 u64 64) u70 70),Z1591,Z1591⟩,Z2651,Z3763⟩,⟨⟨(R u87 Z969 87),(R (R (R Z5628 u26 26) u90 90) u102 102),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u43 Z1792 43),(R (R Z7338 u16 16) u88 88),(R u43 Z1792 43),(R u43 Z1792 43)⟩,Z2856,(R Z4224 u102 102)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4720,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 Z1187 87),(R Z6727 u70 70),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2175,Z7597,Z2175,Z2175⟩,(R (R Z3315 u112 112) u124 124)⟩,⟨⟨(R u8 Z366 8),(R (R (R Z5242 u26 26) u90 90) u112 112),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1433,(R (R Z6917 u16 16) u70 70),Z1433,Z1433⟩,⟨(R u113 Z2516 113),Z7791,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3585⟩,⟨⟨(R u110 (R u78 Z713 78) 110),(R Z5481 u102 102),(R u110 (R u78 Z713 78) 110),(R u110 (R u78 Z713 78) 110)⟩,⟨(R u87 Z1612 87),Z7078,(R u87 Z1612 87),(R u87 Z1612 87)⟩,(R u113 Z2708 113),Z3821⟩,⟨⟨Z999,(R (R Z5649 u26 26) u90 90),Z999,Z999⟩,⟨Z1869,(R Z7371 u16 16),Z1869,Z1869⟩,(R Z2892 u88 88),Z4368⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4979 u26 26) u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u8 Z1221 8),(R Z6770 u16 16),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u107 Z2238 107),(R Z7652 u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3378⟩,⟨⟨Z463,(R (R Z5342 u26 26) u90 90),Z463,Z463⟩,⟨Z1477,(R Z6937 u70 70),Z1477,Z1477⟩,⟨(R u49 Z2532 49),(R Z7845 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3619⟩,⟨⟨Z809,(R (R (R Z5592 u26 26) u90 90) u106 106),Z809,Z809⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z7215 u88 88),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,(R (R Z2785 u102 102) u126 126),Z3866⟩,⟨⟨(R Z1036 u88 88),Z5704,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1913,(R (R Z7397 u16 16) u64 64),Z1913,Z1913⟩,(R (R (R (R Z2995 u90 90) u106 106) u124 124) u126 126),(R (R (R Z4445 u26 26) u90 90) u106 106)⟩⟩,⟨⟨⟨(R Z189 u72 72),Z5001,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1360,(R Z6820 u88 88),Z1360,Z1360⟩,⟨(R u45 Z2308 45),(R (R Z7681 u64 64) u88 88),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3462⟩,⟨⟨(R u107 Z548 107),(R Z5407 u106 106),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R Z1540 u14 14) u26 26),(R (R Z6972 u70 70) u88 88),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,(R u49 Z2587 49),Z3684⟩,⟨⟨(R Z908 u26 26),(R (R Z5610 u26 26) u90 90),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z7313 u16 16),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R u87 Z2817 87),(R (R Z4072 u26 26) u90 90)⟩,⟨⟨Z1093,(R (R Z5763 u102 102) u112 112),Z1093,Z1093⟩,⟨Z2029,(R Z7429 u88 88),Z2029,Z2029⟩,Z3067,(R Z4484 u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22859 ok22859)
