import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
private def s39642 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178789) (lf 8781713118765142343716) (lf 57349)) (node (lf 15637717129) (lf 131954482479200) (lf 15637717129) (lf 15637717129)) (node (lf 7969930299079227113608) (lf 1117009263874277460) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577847527) (lf 8707655911099364409352) (lf 16577847527) (lf 16577847527))) (node (node (lf 13490004103) (lf 3490133) (lf 140749300006960) (lf 13490004103)) (node (lf 532529) (lf 1116976278525444120) (lf 532529) (lf 532529)) (node (lf 8191291231262545068174) (lf 1004396185324437524) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69826438324303) (lf 6567833600744187363340) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1243039678253408260) (lf 878301993096364056) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 136902151184567) (lf 900819987475267638) (lf 136902151184567) (lf 136902151184567)) (node (lf 1777863) (lf 950373881993625642) (lf 1777863) (lf 1777863)) (node (lf 9224480056519836713138) (lf 8707800029585975410702) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12550627475) (lf 1116994973108994106) (lf 12550627475) (lf 12550627475)) (node (lf 17248559265) (lf 7600977398250670227520) (lf 17248559265) (lf 17248559265)) (node (lf 1810645) (lf 1062965523690389572) (lf 1810645) (lf 1810645)) (node (lf 16846250171) (lf 1062947379332612146) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1597579) (lf 3506477) (lf 1153049059096592422) (lf 1597579)) (node (lf 129205167022219) (lf 8855148807692109463576) (lf 129205167022219) (lf 129205167022219)) (node (lf 8634004080183119200394) (lf 1004399483054063624) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16712016103) (lf 8560226073697495678984) (lf 16712016103) (lf 16712016103))) (node (node (lf 13624500363) (lf 3514795) (lf 1153055656837546032) (lf 13624500363)) (node (lf 12282388627) (lf 9150422816960100646942) (lf 12282388627) (lf 12282388627)) (node (lf 62128917192781) (lf 122607358967856) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114718439) (lf 1044912086343712780) (lf 17114718439) (lf 17114718439))) (node (node (lf 3691192343) (lf 878304192522305566) (lf 3691192343) (lf 3691192343)) (node (lf 67624059232307) (lf 9371900852629469298742) (lf 67624059232307) (lf 67624059232307)) (node (lf 8120901717) (lf 122607358148656) (lf 8120901717) (lf 8120901717)) (node (lf 8121147507) (lf 1153014973027663892) (lf 8121147507) (lf 8121147507))) (node (node (lf 1288081172555055118) (lf 105559559266368) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 46734412128261) (lf 1116998268757999680) (lf 46734412128261) (lf 46734412128261)) (node (lf 942183) (lf 140753864745076) (lf 942183) (lf 942183)) (node (lf 17114816759) (lf 140750643003460) (lf 17114816759) (lf 17114816759)))) (node (node (node (lf 13221568645) (lf 3440961) (lf 1153022671085568042) (lf 13221568645)) (node (lf 7315365937) (lf 837753100017549336) (lf 7315365937) (lf 7315365937)) (node (lf 130305886871749) (lf 1004392886252634124) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449960491) (lf 6272559594774731063308) (lf 7449960491) (lf 7449960491))) (node (node (lf 13892706443) (lf 3375473) (lf 140750642249788) (lf 13892706443)) (node (lf 101167016476820) (lf 918821191845249054) (lf 101167016476820) (lf 101167016476820)) (node (lf 696403) (lf 17181179987) (lf 696403) (lf 696403)) (node (lf 13577312605488242360368) (lf 1153055654421626892) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 31337759301653) (lf 837769597188259894) (lf 31337759301653) (lf 31337759301653)) (node (lf 12953542839) (lf 7822320309438543102010) (lf 12953542839) (lf 12953542839)) (node (lf 1007709) (lf 1062965522482430002) (lf 1007709) (lf 1007709)) (node (lf 16577781943) (lf 1044925284241702948) (lf 16577781943) (lf 16577781943))) (node (node (lf 1368227) (lf 109957605818403) (lf 1368227) (lf 1368227)) (node (lf 1630279) (lf 954873078608461896) (lf 1630279) (lf 1630279)) (node (lf 1990819) (lf 7674512142180183867400) (lf 1990819) (lf 1990819)) (node (lf 3227907) (lf 6789167521225479897124) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11208302727) (lf 3244363) (lf 1153049059365027882) (lf 11208302727)) (node (lf 16040468647) (lf 9150485864056349065240) (lf 16040468647) (lf 16040468647)) (node (lf 8707854109071898132620) (lf 87970460360718) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584194637) (lf 8560027917512914272268) (lf 7584194637) (lf 7584194637))) (node (node (lf 10035389090457404407816) (lf 3391869) (lf 8707908145663846449220) (lf 10035389090457404407816)) (node (lf 9076626847213796245654) (lf 7600896327959819272246) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9002984002601856041108) (lf 140752454975524) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507057660081) (lf 7674593210272011567118) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 7969714099905612644488) (lf 1116999922186387510) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1499295) (lf 8855392020763685584954) (lf 1499295) (lf 1499295)) (node (lf 1826971) (lf 114354779979836) (lf 1826971) (lf 1826971)) (node (lf 141303956283577) (lf 1062942981286101034) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 15503646887) (lf 1144026468625399884) (lf 15503646887) (lf 15503646887)) (node (lf 44535120437257) (lf 9371900864724097204300) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241477) (lf 8707601867903835865096) (lf 15638241477) (lf 15638241477)) (node (lf 3195157) (lf 8707691955289546227748) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326245) (lf 765703200144965670) (lf 77978150488493595035746308)) (node (lf 828759099600830600) (lf 1117024662070427760) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8560262142083443753096) (lf 1117024657037197408) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 66527500755017) (lf 7674647250169005228040) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 13490135177) (lf 3473751) (lf 1153029268558086192) (lf 13490135177)) (node (lf 1581233) (lf 6863008537417445982238) (lf 1581233) (lf 1581233)) (node (lf 1712209) (lf 122605479100436) (lf 1712209) (lf 1712209)) (node (lf 140203907735787) (lf 7674638245168773726220) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14295408787) (lf 918841536568459288) (lf 14295408787) (lf 14295408787)) (node (lf 1581241) (lf 7822338321638029361206) (lf 1581241) (lf 1581241)) (node (lf 2023635) (lf 1062972119015325738) (lf 2023635) (lf 2023635)) (node (lf 7852679253) (lf 87970862825492) (lf 7852679253) (lf 7852679253))) (node (node (lf 10805747853) (lf 1144016568389754938) (lf 10805747853) (lf 10805747853)) (node (lf 141300197630113) (lf 9150503900445091135552) (lf 141300197630113) (lf 141300197630113)) (node (lf 1040479) (lf 1098994321514725456) (lf 1040479) (lf 1040479)) (node (lf 1711434936395595836) (lf 1062950677867495480) (lf 1711434936395595836) (lf 1711434936395595836)))) (node (node (node (lf 872488965) (lf 3359031) (lf 792726996932493354) (lf 872488965)) (node (lf 3288686605) (lf 7379517368183718068248) (lf 3288686605) (lf 3288686605)) (node (lf 59928820162629) (lf 950367282642059272) (lf 59928820162629) (lf 59928820162629)) (node (lf 16712016101) (lf 1153035862943596552) (lf 16712016101) (lf 16712016101))) (node (node (lf 5167489029) (lf 3309923) (lf 882806686598266936) (lf 5167489029)) (node (lf 16308920467) (lf 7822284265248361283614) (lf 16308920467) (lf 16308920467)) (node (lf 6510223433) (lf 14966587452) (lf 6510223433) (lf 6510223433)) (node (lf 1974385) (lf 140746884087820) (lf 1974385) (lf 1974385))) (node (node (lf 84022336846697872777953286) (lf 918841536971112478) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12550824107) (lf 9150666024534118629430) (lf 12550824107) (lf 12550824107)) (node (lf 6510288921) (lf 1004417077924724784) (lf 6510288921) (lf 6510288921)) (node (lf 8523800691) (lf 882786895388966932) (lf 8523800691) (lf 8523800691))) (node (node (lf 10805829775) (lf 1080969471201927232) (lf 10805829775) (lf 10805829775)) (node (lf 97926681115943859833552900) (lf 9372062987713613070400) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925349) (lf 630578718649188360) (lf 1925349) (lf 1925349)) (node (lf 141304358969537) (lf 140751448309840) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 11074183301) (lf 3178821) (lf 1062942977796046890) (lf 11074183301)) (node (lf 7315169293) (lf 7379562404179991855128) (lf 7315169293) (lf 7315169293)) (node (lf 130306155323589) (lf 950356287794053132) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726059) (lf 738678309214519308) (lf 15906726059) (lf 15906726059))) (node (node (lf 927828394254614662) (lf 3178869) (lf 140751447654460) (lf 927828394254614662)) (node (lf 134152767963284) (lf 927828391100006430) (lf 134152767963284) (lf 134152767963284)) (node (lf 1728659) (lf 1004396186398179364) (lf 1728659) (lf 1728659)) (node (lf 132507192107217) (lf 828750301896310798) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10330573011789929414664) (lf 878307492667850806) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1581239) (lf 9371846811632964010042) (lf 1581239) (lf 1581239)) (node (lf 1007691) (lf 950373882933149752) (lf 1007691) (lf 1007691)) (node (lf 66528306077753) (lf 792724804620124198) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1315106069256880132) (lf 1080973874818842696) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 98531217785703672605851654) (lf 1080973869248675912) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315726437) (lf 882793497022201864) (lf 7315726437) (lf 7315726437)) (node (lf 3318163) (lf 8707628904894762926116) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355835527) (lf 3440973) (lf 801737494722134064) (lf 13355835527)) (node (lf 1400999) (lf 918817893310365720) (lf 1400999) (lf 1400999)) (node (lf 61028331806735) (lf 1004396184921784334) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507057873101) (lf 747674507984289804) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1204243) (lf 3506557) (lf 1153049061915164752) (lf 1204243)) (node (lf 66524279136281) (lf 9150422830154240180278) (lf 66524279136281) (lf 66524279136281)) (node (lf 974937) (lf 116009617293350) (lf 974937) (lf 974937)) (node (lf 141303419117745) (lf 792711603769704462) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 7969822190145161560200) (lf 878307492936286266) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1144019870952112286) (lf 1116994970223116346) (lf 1144019870952112286) (lf 1144019870952112286)) (node (lf 2056395) (lf 127558314950716) (lf 2056395) (lf 2056395)) (node (lf 9187586568371679461560) (lf 801737501433020464) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 11208532105) (lf 1117005970372755534) (lf 11208532105) (lf 11208532105)) (node (lf 99135754527527676485877828) (lf 9150666036628746534988) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906676901) (lf 1153012773199069192) (lf 15906676901) (lf 15906676901)) (node (lf 3326229) (lf 1062939679261163556) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1335429) (lf 3260711) (lf 828753594928267302) (lf 1335429)) (node (lf 1044936280432230536) (lf 1144050655733727352) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 5302214667) (lf 950336496316022792) (lf 5302214667) (lf 5302214667)) (node (lf 13282196226605860044900) (lf 936823494652952584) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 2885804043) (lf 3440987) (lf 1153035865627951152) (lf 2885804043)) (node (lf 1466419) (lf 7822239229252087496734) (lf 1466419) (lf 1466419)) (node (lf 53331750412361) (lf 1062965520469164052) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507192058063) (lf 9002803818478277361676) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10268876933) (lf 107212585041944) (lf 10268876933) (lf 10268876933)) (node (lf 2039993) (lf 9371864823832450269238) (lf 2039993) (lf 2039993)) (node (lf 1826967) (lf 1099000916034355242) (lf 1826967) (lf 1826967)) (node (lf 13724918087124272316500) (lf 6272631656766815633428) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 990879889287708812) (lf 918839882200645667) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 581699) (lf 8855365002464456196160) (lf 581699) (lf 581699)) (node (lf 1826975) (lf 140753059340392) (lf 1826975) (lf 1826975)) (node (lf 2089087) (lf 114359947362364) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2483134469) (lf 3277113) (lf 8707655929791062081578) (lf 2483134469)) (node (lf 7315218469) (lf 8855256894083166552088) (lf 7315218469) (lf 7315218469)) (node (lf 100344827939109294114947140) (lf 1062965519663857672) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175145161) (lf 720654015100207116) (lf 16175145161) (lf 16175145161))) (node (node (lf 112159649513604) (lf 3228009) (lf 1071957873766400056) (lf 112159649513604)) (node (lf 16443187379) (lf 9371810767442782191646) (lf 16443187379) (lf 16443187379)) (node (lf 132505178595533) (lf 116012436684880) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129856913489) (lf 8560226075896518934540) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12282175639) (lf 89620801650718) (lf 12282175639) (lf 12282175639)) (node (lf 16845856939) (lf 7527136375461634375738) (lf 16845856939) (lf 16845856939)) (node (lf 14564368585) (lf 1062972119417978928) (lf 14564368585) (lf 14564368585)) (node (lf 16712130803) (lf 140747420958740) (lf 16712130803) (lf 16712130803))) (node (node (lf 12953329823) (lf 1144019866924613667) (lf 12953329823) (lf 12953329823)) (node (lf 117111478853765) (lf 8855355999663247949896) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925351) (lf 9002641686692668473352) (lf 1925351) (lf 1925351)) (node (lf 141304291852480) (lf 1071986464424575084) (lf 141304291852480) (lf 141304291852480)))) (node (node (node (lf 1006706695) (lf 3342661) (lf 7674728333653995716650) (lf 1006706695)) (node (lf 11068532865973654683660) (lf 864774697781821464) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 130306155323533) (lf 122604942229516) (lf 130306155323533) (lf 130306155323533)) (node (lf 16846250155) (lf 936836692819181580) (lf 16846250155) (lf 16846250155))) (node (node (lf 3288457225) (lf 3375481) (lf 1071986461069115452) (lf 3288457225)) (node (lf 31339772698647) (lf 1080950779504492574) (lf 31339772698647) (lf 31339772698647)) (node (lf 102762089264516544363790356) (lf 116009483075620) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192074417) (lf 1071944681774759950) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 88520954929301) (lf 954863187500105782) (lf 88520954929301) (lf 88520954929301)) (node (lf 2089153) (lf 9150503897146556252218) (lf 2089153) (lf 2089153)) (node (lf 1827037) (lf 1062972119954849848) (lf 1827037) (lf 1827037)) (node (lf 13872496543863466164280) (lf 140748629737510) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1324087979878400006) (lf 927853686511222860) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 15503843527) (lf 9372026963314640552008) (lf 15503843527) (lf 15503843527)) (node (lf 7852630117) (lf 1098966279136378888) (lf 7852630117) (lf 7852630117)) (node (lf 3211529) (lf 7231916400593078714404) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4899020807) (lf 3408207) (lf 8707691961886615994416) (lf 4899020807)) (node (lf 1958059) (lf 8855364980474223640600) (lf 1958059) (lf 1958059)) (node (lf 100948774286038799349235726) (lf 122605076447246) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1080994218402152652) (lf 765688906493804556) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 7748434236364146507923) (lf 3408255) (lf 1153052360450097232) (lf 7748434236364146507923)) (node (lf 1405189058262908952) (lf 7600923349557583544374) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 679959) (lf 950356289807319082) (lf 679959) (lf 679959)) (node (lf 9445818464107209818288) (lf 7674674275065304383502) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 3959676955) (lf 927843783054671907) (lf 3959676955) (lf 3959676955)) (node (lf 175926223011896) (lf 9372062984415078187066) (lf 175926223011896) (lf 175926223011896)) (node (lf 1810525) (lf 129757338239036) (lf 1810525) (lf 1810525)) (node (lf 1040507) (lf 936845490254381104) (lf 1040507) (lf 1040507))) (node (node (lf 15637815463) (lf 116561319559252) (lf 15637815463) (lf 15637815463)) (node (lf 128106595147973) (lf 8855392031758801862734) (lf 128106595147973) (lf 128106595147973)) (node (lf 1892455) (lf 7674611221371986198536) (lf 1892455) (lf 1892455)) (node (lf 3424537) (lf 7674728330355460833316) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1335431) (lf 3195179) (lf 1062940778772791334) (lf 1335431)) (node (lf 10994736881380117200906) (lf 7379409281792660979736) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 13758980235) (lf 116009215262728) (lf 13758980235) (lf 13758980235)) (node (lf 13282196226605860028488) (lf 1098953083654209544) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 13624254603) (lf 3408225) (lf 8781713125362212110384) (lf 13624254603)) (node (lf 11289920815357227327522) (lf 7379535385880762466334) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 7583965263) (lf 122606687879206) (lf 7583965263) (lf 7583965263)) (node (lf 16175194319) (lf 8707691942095406694412) (lf 16175194319) (lf 16175194319))) (node (node (lf 1745045) (lf 1144021517937393688) (lf 1745045) (lf 1745045)) (node (lf 16711622809) (lf 9371873831031705026614) (lf 16711622809) (lf 16711622809)) (node (lf 9076798002143725928598) (lf 1004400585250062384) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16712114389) (lf 8560036929110215540756) (lf 16712114389) (lf 16712114389))) (node (node (lf 120957017686156) (lf 954868685058244672) (lf 120957017686156) (lf 120957017686156)) (node (lf 1663171) (lf 8855392024062220468288) (lf 1663171) (lf 1663171)) (node (lf 1585320401457348688) (lf 140753327775852) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 14093884496544902529118) (lf 134151156957244) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 4630814725) (lf 3506491) (lf 801734196187250730) (lf 4630814725)) (node (lf 4094042149) (lf 7379535382582227583000) (lf 4094042149) (lf 4094042149)) (node (lf 100344827939109294114897932) (lf 140752454746120) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449976939) (lf 639588116927201292) (lf 7449976939) (lf 7449976939))) (node (node (lf 2080497671) (lf 3211631) (lf 936856480001851452) (lf 2080497671)) (node (lf 12416491669) (lf 8855337962174994251806) (lf 12416491669) (lf 12416491669)) (node (lf 1080978823360118984) (lf 129757338665068) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 62129722695729) (lf 1153049057351761932) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12282224791) (lf 1080971123556745246) (lf 12282224791) (lf 12282224791)) (node (lf 4362575931) (lf 8855301948771138011194) (lf 4362575931) (lf 4362575931)) (node (lf 14564270233) (lf 1099000916437008432) (lf 14564270233) (lf 14564270233)) (node (lf 17114783987) (lf 792723705108496420) (lf 17114783987) (lf 17114783987))) (node (node (lf 319523) (lf 918844288233209928) (lf 319523) (lf 319523)) (node (lf 7822338331541218279556) (lf 927851480844189768) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990891) (lf 639585917903945736) (lf 1990891) (lf 1990891)) (node (lf 3162371) (lf 6272640672762163413028) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4764852231) (lf 3408201) (lf 8560226092389193351210) (lf 4764852231)) (node (lf 11879669903) (lf 7600959361861928157208) (lf 11879669903) (lf 11879669903)) (node (lf 130306960629901) (lf 1062965519932293132) (lf 130306960629901) (lf 130306960629901)) (node (lf 7584194667) (lf 6789140486433576091660) (lf 7584194667) (lf 7584194667))) (node (node (lf 5435924489) (lf 3506553) (lf 140753863868476) (lf 5435924489)) (node (lf 11437512780695877238806) (lf 9372026940224896368670) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 134704470204565) (lf 1062965521542905892) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507057856721) (lf 738668408241160206) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 101715631349897) (lf 100062001127478) (lf 101715631349897) (lf 101715631349897)) (node (lf 17114292407) (lf 8855364999165921312826) (lf 17114292407) (lf 17114292407)) (node (lf 1810587) (lf 140749837164600) (lf 1810587) (lf 1810587)) (node (lf 141303956300021) (lf 93469226270762) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 1499303) (lf 112163273048140) (lf 1499303) (lf 1499303)) (node (lf 57729259987013) (lf 8855365009061525962828) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852564517) (lf 738665109706276872) (lf 7852564517) (lf 7852564517)) (node (lf 3375377) (lf 8781442902787499622436) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4899151881) (lf 3375445) (lf 1044931877553012784) (lf 4899151881)) (node (lf 16040386703) (lf 8855392002071987912728) (lf 16040386703) (lf 16040386703)) (node (lf 131405666967751) (lf 140752454795278) (lf 131405666967751) (lf 131405666967751)) (node (lf 1957999) (lf 8707628891700623392780) (lf 1957999) (lf 1957999))) (node (node (lf 1243006692703223812) (lf 3539327) (lf 1153052362060709992) (lf 1243006692703223812)) (node (lf 12416639129) (lf 9150449851752004452406) (lf 12416639129) (lf 12416639129)) (node (lf 974871) (lf 116009885728810) (lf 974871) (lf 974871)) (node (lf 7986896947) (lf 1044913185855340558) (lf 7986896947) (lf 7986896947))) (node (node (lf 1532059) (lf 954870335869190202) (lf 1532059) (lf 1532059)) (node (lf 12953526433) (lf 900825485033406528) (lf 12953526433) (lf 12953526433)) (node (lf 6241820749) (lf 134155384815676) (lf 6241820749) (lf 6241820749)) (node (lf 17114816755) (lf 1098975076840013872) (lf 17114816755) (lf 17114816755))) (node (node (lf 11879620745) (lf 1144030864524427348) (lf 11879620745) (lf 11879620745)) (node (lf 128107132035269) (lf 1144027563506270286) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449927719) (lf 792708305234821128) (lf 7449927719) (lf 7449927719)) (node (lf 3440927) (lf 8707800041680603316260) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 155653) (lf 3195173) (lf 9003074047650059616292) (lf 155653)) (node (lf 12416589961) (lf 136352529055840) (lf 12416589961) (lf 12416589961)) (node (lf 8560226109437932765320) (lf 1144030862041153620) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040911015) (lf 8781442887394336833544) (lf 16040911015) (lf 16040911015))) (node (node (lf 10268778629) (lf 3359063) (lf 7674728336952530599984) (lf 10268778629)) (node (lf 7583834161) (lf 1143997876692320280) (lf 7583834161) (lf 7583834161)) (node (lf 8781650092566125297806) (lf 950356288330924052) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13503584177088541573222) (lf 6789194529629104635916) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 10268876947) (lf 878304192119652376) (lf 10268876947) (lf 10268876947)) (node (lf 12416639129) (lf 8855337975369133785142) (lf 12416639129) (lf 12416639129)) (node (lf 2023641) (lf 1004417077522071594) (lf 2023641) (lf 2023641)) (node (lf 2007157) (lf 1153035863346249742) (lf 2007157) (lf 2007157))) (node (node (lf 10805797013) (lf 1116999922454822970) (lf 10805797013) (lf 10805797013)) (node (lf 106115288670369) (lf 7822338327135587500096) (lf 106115288670369) (lf 106115288670369)) (node (lf 1810637) (lf 140751649931332) (lf 1810637) (lf 1810637)) (node (lf 1144052310303654074) (lf 140749435043890) (lf 1144052310303654074) (lf 1144052310303654074)))) (node (node (node (lf 1597587) (lf 3162419) (lf 1153051258119880742) (lf 1597587)) (node (lf 1053944578863022218) (lf 9371657641756916432920) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1679437) (lf 950360685572194312) (lf 1679437) (lf 1679437)) (node (lf 15638257865) (lf 8707800026287440527368) (lf 15638257865) (lf 15638257865))) (node (node (lf 7453250302387237781643) (lf 3539297) (lf 1044932977064640562) (lf 7453250302387237781643)) (node (lf 16308953267) (lf 7379562407478526738462) (lf 16308953267) (lf 16308953267)) (node (lf 6510223437) (lf 122607493185586) (lf 6510223437) (lf 6510223437)) (node (lf 16040911055) (lf 1062926485121630220) (lf 16040911055) (lf 16040911055))) (node (node (lf 2080563219) (lf 878307491057238046) (lf 2080563219) (lf 2080563219)) (node (lf 67623924949035) (lf 1080963973644025910) (lf 67623924949035) (lf 67623924949035)) (node (lf 5973385241) (lf 950367285326413872) (lf 5973385241) (lf 5973385241)) (node (lf 8523817079) (lf 792714902304587796) (lf 8523817079) (lf 8523817079))) (node (node (lf 1288081172555022350) (lf 107215269396544) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 97926090784102505085681668) (lf 1144019866924875840) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 942187) (lf 5239505895649074839560) (lf 942187) (lf 942187)) (node (lf 17114816751) (lf 1044949473497514064) (lf 17114816751) (lf 17114816751)))) (node (node (node (lf 10000375941) (lf 3506497) (lf 882798990016872490) (lf 10000375941)) (node (lf 7315267597) (lf 8855274908481676066840) (lf 7315267597) (lf 7315267597)) (node (lf 112713566560397) (lf 950350790235832332) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040960235) (lf 6493920523659648335884) (lf 16040960235) (lf 16040960235))) (node (node (lf 10671480967) (lf 3457393) (lf 1044949469739221052) (lf 10671480967)) (node (lf 134152768077988) (lf 8855355976573503766558) (lf 134152768077988) (lf 134152768077988)) (node (lf 1745107) (lf 17181597856) (lf 1745107) (lf 1745107)) (node (lf 13577312604388730732592) (lf 738678309348737038) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 31337759301641) (lf 837769590745808950) (lf 31337759301641) (lf 31337759301641)) (node (lf 1581243) (lf 900822186498523194) (lf 1581243) (lf 1581243)) (node (lf 761883) (lf 140751649783858) (lf 761883) (lf 761883)) (node (lf 9372063017957968363702) (lf 1062939682751217700) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1400995) (lf 109962102308936) (lf 1400995) (lf 1400995)) (node (lf 5302198343) (lf 8855392028460266979400) (lf 5302198343) (lf 5302198343)) (node (lf 1597603) (lf 765699906710355976) (lf 1597603) (lf 1597603)) (node (lf 3252619) (lf 765702100633337892) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13355786375) (lf 3342667) (lf 8781713122063677227050) (lf 13355786375)) (node (lf 1450127) (lf 9371846792941266337816) (lf 1450127) (lf 1450127)) (node (lf 8707854107422429315212) (lf 122606285078542) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315693645) (lf 8707601870102859120652) (lf 7315693645) (lf 7315693645))) (node (node (lf 1225023082331226124) (lf 3416479) (lf 1153051260133146692) (lf 1225023082331226124)) (node (lf 1515577) (lf 7822257256844736544822) (lf 1515577) (lf 1515577)) (node (lf 9003002017000365523092) (lf 950352991003951142) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303419314385) (lf 765690006005432334) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 7969822190145161576596) (lf 1144014371850010678) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 2089143) (lf 9150539925943575281722) (lf 2089143) (lf 2089143)) (node (lf 1728715) (lf 116012436029500) (lf 1728715) (lf 1728715)) (node (lf 9445854497302812360920) (lf 1071950180540858410) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 15503515783) (lf 954876383787122766) (lf 15503515783) (lf 15503515783)) (node (lf 48933166948361) (lf 1080976068271931468) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638241445) (lf 1153011673687425032) (lf 15638241445) (lf 15638241445)) (node (lf 3227925) (lf 882795691481989156) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1106053) (lf 3162407) (lf 792724797909237798) (lf 1106053)) (node (lf 1044936280432230564) (lf 1144046255204073507) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1663051) (lf 1144046255204073568) (lf 1663051) (lf 1663051)) (node (lf 66528037642341) (lf 7674674271766769500168) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 900803497552822404) (lf 3539287) (lf 8560226095687728234544) (lf 900803497552822404)) (node (lf 1974449) (lf 7084369466302363254814) (lf 1974449) (lf 1974449)) (node (lf 44535523156041) (lf 950367283447365652) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507192090831) (lf 8560081960708442816524) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10268876933) (lf 927848735823216664) (lf 10268876933) (lf 10268876933)) (node (lf 12953526425) (lf 918834385984782390) (lf 12953526425) (lf 12953526425)) (node (lf 1728663) (lf 1071972721200316458) (lf 1728663) (lf 1728663)) (node (lf 8121131109) (lf 1062937482922655764) (lf 8121131109) (lf 8121131109))) (node (node (lf 14832377997) (lf 1144021520219095098) (lf 14832377997) (lf 14832377997)) (node (lf 1153027619828400288) (lf 9371864829330008408128) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 778271) (lf 140751650029648) (lf 778271) (lf 778271)) (node (lf 1711434936395464764) (lf 1098979474886524984) (lf 1711434936395464764) (lf 1711434936395464764)))) (node (node (node (lf 1409359877) (lf 3424567) (lf 7231916403891613597738) (lf 1409359877)) (node (lf 7315267627) (lf 7527091320773662916632) (lf 7315267627) (lf 7315267627)) (node (lf 44535388872717) (lf 950373879711924232) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638241481) (lf 8707908112678497615880) (lf 15638241481) (lf 15638241481))) (node (node (lf 630797) (lf 3342691) (lf 936849882932019256) (lf 630797)) (node (lf 8929061901273685835922) (lf 864777996316704798) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 7583965257) (lf 107762877620292) (lf 7583965257) (lf 7583965257)) (node (lf 62129856946281) (lf 7674728317161321299980) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10268893331) (lf 927848736225869854) (lf 10268893331) (lf 10268893331)) (node (lf 12550824091) (lf 9372026953419035902006) (lf 12550824091) (lf 12550824091)) (node (lf 8120901705) (lf 1044951123838697520) (lf 8120901705) (lf 8120901705)) (node (lf 8523800679) (lf 936830091722719252) (lf 8523800679) (lf 8523800679))) (node (node (lf 10671579279) (lf 1080971125838446656) (lf 10671579279) (lf 10671579279)) (node (lf 117111747322053) (lf 7600977402648716738632) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990885) (lf 7231754255613330292744) (lf 1990885) (lf 1990885)) (node (lf 141304358904001) (lf 1062977066146562152) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 13221666949) (lf 3195205) (lf 1071950177185005610) (lf 13221666949)) (node (lf 7315365901) (lf 7527136356769936703512) (lf 7315365901) (lf 7315365901)) (node (lf 114912724033677) (lf 1004399483322499084) (lf 114912724033677) (lf 114912724033677)) (node (lf 16846282987) (lf 765699906978791436) (lf 16846282987) (lf 16846282987))) (node (node (lf 1006739465) (lf 3277173) (lf 1062977062656868412) (lf 1006739465)) (node (lf 1499191) (lf 954849988864278558) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 950356289404665892) (lf 1744981) (lf 1744981)) (node (lf 132507192107185) (lf 87970460172302) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10330573028832560988180) (lf 900827140072210486) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12953510047) (lf 7822338323837052616762) (lf 12953510047) (lf 12953510047)) (node (lf 614427) (lf 1004417078461595704) (lf 614427) (lf 614427)) (node (lf 66528305946681) (lf 91270203015206) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1351813) (lf 1117002671837872200) (lf 1351813) (lf 1351813)) (node (lf 13893181639) (lf 1117002666804510792) (lf 13893181639) (lf 13893181639)) (node (lf 7852597349) (lf 936836692550746120) (lf 7852597349) (lf 7852597349)) (node (lf 3326211) (lf 8781415881189735350308) (lf 3326211) (lf 3326211)))) (node (node (node (lf 7305658333200028598407) (lf 3457357) (lf 1153019372953288752) (lf 7305658333200028598407)) (node (lf 11476983951) (lf 8855355973274968883224) (lf 11476983951) (lf 11476983951)) (node (lf 61028197556295) (lf 1004399483456716814) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507057823949) (lf 6494019602851450667020) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 3422724115) (lf 3539325) (lf 8781713142954398154832) (lf 3422724115)) (node (lf 66524816023577) (lf 9371783759039157452854) (lf 66524816023577) (lf 66524816023577)) (node (lf 729111) (lf 1062965521677123622) (lf 729111) (lf 729111)) (node (lf 9445818464107210014928) (lf 7674638246268285353998) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1269787) (lf 900822190994817082) (lf 1269787) (lf 1269787)) (node (lf 1581121) (lf 1144016568389992506) (lf 1581121) (lf 1581121)) (node (lf 1663131) (lf 129749620514876) (lf 1663131) (lf 1663131)) (node (lf 9445854497302006923448) (lf 828759099197292592) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 15637733541) (lf 1144027568137027662) (lf 15637733541) (lf 15637733541)) (node (lf 99135164195684672269221896) (lf 9372026965513663807564) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443547845) (lf 6494019600652427411464) (lf 16443547845) (lf 16443547845)) (node (lf 3277079) (lf 1071946878650122276) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1597573) (lf 3309863) (lf 882796790993616934) (lf 1597573)) (node (lf 1044936280432214152) (lf 1144050657881211000) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 99740291179273090748661770) (lf 1004379691844468744) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13282160193960349040712) (lf 1044909887320457224) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 9597722763) (lf 3473755) (lf 8707908134668730171440) (lf 9597722763)) (node (lf 63225878470707) (lf 819742000042917918) (lf 63225878470707) (lf 63225878470707)) (node (lf 5436465225) (lf 140751649538068) (lf 5436465225) (lf 5436465225)) (node (lf 16175194343) (lf 1153018271025725452) (lf 16175194343) (lf 16175194343))) (node (node (lf 14295441557) (lf 1080971123154092056) (lf 14295441557) (lf 14295441557)) (node (lf 16711622809) (lf 7822347328837284118582) (lf 16711622809) (lf 16711622809)) (node (lf 2023623) (lf 140751649718314) (lf 2023623) (lf 2023623)) (node (lf 16712114419) (lf 738671706776043540) (lf 16712114419) (lf 16712114419))) (node (node (lf 120957017735316) (lf 918841539252813888) (lf 120957017735316) (lf 120957017735316)) (node (lf 614467) (lf 9150512907644345892928) (lf 614467) (lf 614467)) (node (lf 12986944728738600517712) (lf 140753059438696) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1720444884832141406) (lf 127554087092284) (lf 1720444884832141406) (lf 1720444884832141406)))) (node (node (node (lf 4630618117) (lf 3309881) (lf 8781442906086034505770) (lf 4630618117)) (node (lf 4093992973) (lf 9150404799263056248856) (lf 4093992973) (lf 4093992973)) (node (lf 100344237589254090412032012) (lf 1071972718918615048) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16712016073) (lf 6051171644292049518604) (lf 16712016073) (lf 16712016073))) (node (node (lf 1171471) (lf 3309929) (lf 140749836877880) (lf 1171471)) (node (lf 12013838485) (lf 7600959365160463040542) (lf 12013838485) (lf 12013838485)) (node (lf 132505178595529) (lf 122609506451536) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856913457) (lf 8707800028486463782924) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10671546515) (lf 86867861594142) (lf 10671546515) (lf 10671546515)) (node (lf 102816351084699) (lf 7600923351756606799930) (lf 102816351084699) (lf 102816351084699)) (node (lf 16711885013) (lf 1071972721602969648) (lf 16711885013) (lf 16711885013)) (node (lf 17114800375) (lf 8707800032884510294036) (lf 17114800375) (lf 17114800375))) (node (node (lf 12953329817) (lf 1144019869408149568) (lf 12953329817) (lf 12953329817)) (node (lf 125908377247941) (lf 9150503904843137646664) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990887) (lf 1152998479547695112) (lf 1990887) (lf 1990887)) (node (lf 141304291786944) (lf 1099008062188847212) (lf 141304291786944) (lf 141304291786944)))) (node (node (node (lf 2617319431) (lf 3211591) (lf 8560172049193664806954) (lf 2617319431)) (node (lf 11068532865974057336844) (lf 8855301930079440338968) (lf 11068532865974057336844) (lf 11068532865974057336844)) (node (lf 130306960629957) (lf 950367282910494732) (lf 130306960629957) (lf 130306960629957)) (node (lf 15772246187) (lf 1062937482385784844) (lf 15772246187) (lf 15772246187))) (node (node (lf 5435940873) (lf 3408249) (lf 1099008059235991612) (lf 5435940873)) (node (lf 11437512781245968695318) (lf 1116979577060327454) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 102762974726248130400632852) (lf 122606552842276) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419363537) (lf 1098966279539032078) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 101715631349911) (lf 954870335600754742) (lf 101715631349911) (lf 101715631349911)) (node (lf 17114341535) (lf 9371864826031473524794) (lf 17114341535) (lf 17114341535)) (node (lf 1810643) (lf 1071979319209607224) (lf 1810643) (lf 1810643)) (node (lf 13872496543863466033208) (lf 792727003643379754) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1324114369164140578) (lf 954875276826345507) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 13893165191) (lf 9372062992111659581512) (lf 13893165191) (lf 13893165191)) (node (lf 7315693637) (lf 140748226887688) (lf 7315693637) (lf 7315693637)) (node (lf 3293449) (lf 7674638258362913259556) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1677795333) (lf 3440975) (lf 1153022671488221232) (lf 1677795333)) (node (lf 16040419471) (lf 9150512885654113337368) (lf 16040419471) (lf 16040419471)) (node (lf 100949364644900102929465358) (lf 950373880114577422) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 131957302051020) (lf 7231889365801174908940) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 1220629) (lf 3441023) (lf 8781713156148537688168) (lf 1220629)) (node (lf 1405189058732695576) (lf 7822284278442500816950) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 778263) (lf 1004399485335765034) (lf 778263) (lf 778263)) (node (lf 9445818464106941382832) (lf 1153022669206519822) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1302683) (lf 927843783054745658) (lf 1302683) (lf 1302683)) (node (lf 175926223011888) (lf 7527172407557188288576) (lf 175926223011888) (lf 175926223011888)) (node (lf 6510321749) (lf 130856044576828) (lf 6510321749) (lf 6510321749)) (node (lf 1007723) (lf 1044931881311469616) (lf 1007723) (lf 1007723))) (node (node (lf 12416508041) (lf 1080980471888609364) (lf 12416508041) (lf 12416508041)) (node (lf 110514274869385) (lf 9150539936938691559502) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449944167) (lf 8560054936911655288840) (lf 7449944167) (lf 7449944167)) (node (lf 3490073) (lf 8560172045895129923620) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1597575) (lf 3244331) (lf 1071947978161750054) (lf 1597575)) (node (lf 12550758539) (lf 7526983234382605828120) (lf 12550758539) (lf 12550758539)) (node (lf 15772278987) (lf 950350789967396872) (lf 15772278987) (lf 15772278987)) (node (lf 136905372803303) (lf 140746615652360) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10403045515) (lf 3440993) (lf 9003074054247129382960) (lf 10403045515)) (node (lf 11289920813158002606098) (lf 7822257243650597011486) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 53331750395977) (lf 116009886548010) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203773485263) (lf 1153022669072302092) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 14295408773) (lf 819744752982736926) (lf 14295408773) (lf 14295408773)) (node (lf 1531963) (lf 954863183003811894) (lf 1531963) (lf 1531963)) (node (lf 1777753) (lf 950360688256548912) (lf 1777753) (lf 1777753)) (node (lf 16443547861) (lf 6494019607249497178132) (lf 16443547861) (lf 16443547861))) (node (node (lf 1302559) (lf 954870336271843392) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 9150539929242110165056) (lf 1613893) (lf 1613893)) (node (lf 1585320401457315920) (lf 140753327874156) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 141304358985967) (lf 17181179964) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 9463472261) (lf 3350935) (lf 1153019372550635562) (lf 9463472261)) (node (lf 3288637453) (lf 7527109335172172431384) (lf 3288637453) (lf 3288637453)) (node (lf 114912724082885) (lf 950337596096102412) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315742795) (lf 7674485122781442850828) (lf 7315742795) (lf 7315742795))) (node (node (lf 5301854223) (lf 3285391) (lf 1044942872669356092) (lf 5301854223)) (node (lf 16443187365) (lf 9150485867354883948574) (lf 16443187365) (lf 16443187365)) (node (lf 131955422773452) (lf 130856044986478) (lf 131955422773452) (lf 131955422773452)) (node (lf 62129722499121) (lf 8781713105571002810380) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12282159239) (lf 1116999920575774750) (lf 12282159239) (lf 12282159239)) (node (lf 4362575931) (lf 9150449853951027707962) (lf 4362575931) (lf 4362575931)) (node (lf 16711884953) (lf 140751649767472) (lf 16711884953) (lf 16711884953)) (node (lf 16577880247) (lf 90170691387428) (lf 16577880247) (lf 16577880247))) (node (node (lf 352291) (lf 927851485340483656) (lf 352291) (lf 352291)) (node (lf 8412634141899923931268) (lf 8855365006862502707272) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925315) (lf 7674485120582419595272) (lf 1925315) (lf 1925315)) (node (lf 3187075) (lf 6494001601647080685604) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4765048839) (lf 3424585) (lf 8707800044979138199594) (lf 4765048839)) (node (lf 16040468651) (lf 7822320290746845429784) (lf 16040468651) (lf 16040468651)) (node (lf 8707854109071898132676) (lf 1098994316951322636) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 893035) (lf 738667308729532428) (lf 893035) (lf 893035))) (node (node (lf 5436219405) (lf 3187075) (lf 8707800059272789360708) (lf 5436219405)) (node (lf 12416639155) (lf 7084387493895012302902) (lf 12416639155) (lf 12416639155)) (node (lf 9003002018649834406084) (lf 1062972118612672548) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507057856689) (lf 8707601871202370748430) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 119307817394313) (lf 107214598307894) (lf 119307817394313) (lf 119307817394313)) (node (lf 1532063) (lf 9150512904345811009594) (lf 1532063) (lf 1532063)) (node (lf 1827027) (lf 140752455139384) (lf 1827027) (lf 1827027)) (node (lf 136905775554793) (lf 882798996190953514) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1368199) (lf 1080976073842098252) (lf 1368199) (lf 1368199)) (node (lf 57729796874311) (lf 954875277631717452) (lf 57729796874311) (lf 57729796874311)) (node (lf 6778560549) (lf 7231862342004387381256) (lf 6778560549) (lf 6778560549)) (node (lf 3457297) (lf 9002803831672416895012) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9740205143286557491204) (lf 3391829) (lf 1062946276330930224) (lf 9740205143286557491204)) (node (lf 1958031) (lf 9150539907251877609496) (lf 1958031) (lf 1958031)) (node (lf 114912858267791) (lf 122606285127700) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129856929871) (lf 8781415867995595816972) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1243039678253408274) (lf 107212987195422) (lf 1153055660595642472) (lf 1243039678253408274)) (node (lf 16711622839) (lf 9371810780636921724982) (lf 16711622839) (lf 16711622839)) (node (lf 103367511432038938879508502) (lf 122606955495466) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16846332147) (lf 1062927584633257998) (lf 16846332147) (lf 16846332147))) (node (node (lf 10671579283) (lf 102265520914490) (lf 10671579283) (lf 10671579283)) (node (lf 17248559289) (lf 8855337980866691924032) (lf 17248559289) (lf 17248559289)) (node (lf 761941) (lf 17181597756) (lf 761941) (lf 761941)) (node (lf 17114816747) (lf 140749300826160) (lf 17114816747) (lf 17114816747))) (node (node (lf 15637815461) (lf 1144030866671910996) (lf 15637815461) (lf 15637815461)) (node (lf 114912455598217) (lf 9372026966613175435342) (lf 114912455598217) (lf 114912455598217)) (node (lf 6912794663) (lf 7231916385199915925512) (lf 6912794663) (lf 6912794663)) (node (lf 3473695) (lf 8781587017975575740452) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 286725) (lf 3260709) (lf 1153051257985663012) (lf 286725)) (node (lf 15637881009) (lf 139648916504672) (lf 15637881009) (lf 15637881009)) (node (lf 8560262138234951729288) (lf 9150666041026793046100) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9076870068535266164902) (lf 1153018270757289992) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 110511187370117) (lf 3408215) (lf 8560172052492199690288) (lf 110511187370117)) (node (lf 925745) (lf 9150666008041444212760) (lf 925745) (lf 925745)) (node (lf 8781650092566125265038) (lf 1004399483859370004) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13503521126143666995278) (lf 792710504258076684) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 10268876947) (lf 878307490654584856) (lf 10268876947) (lf 10268876947)) (node (lf 16711622839) (lf 9150485880549023481910) (lf 16711622839) (lf 16711622839)) (node (lf 1777815) (lf 1044951123436044330) (lf 1777815) (lf 1777815)) (node (lf 8121131123) (lf 765699907515662356) (lf 8121131123) (lf 8121131123))) (node (node (lf 10805797005) (lf 1144016568389681187) (lf 10805797005) (lf 10805797005)) (node (lf 141300197695665) (lf 918839883542921280) (lf 141300197695665) (lf 141300197695665)) (node (lf 794719) (lf 1062965524495695952) (lf 794719) (lf 794719)) (node (lf 7852630077) (lf 101165807665208) (lf 7852630077) (lf 7852630077)))) (node (node (node (lf 7158066364012550996100) (lf 3195187) (lf 6567833617236861780010) (lf 7158066364012550996100)) (node (lf 3288686629) (lf 6863008534118911098904) (lf 3288686629) (lf 3288686629)) (node (lf 59928820162635) (lf 116007604027400) (lf 59928820162635) (lf 59928820162635)) (node (lf 136905372803301) (lf 8781587002582412951560) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1155085) (lf 3162467) (lf 1062947375842558002) (lf 1155085)) (node (lf 12550824083) (lf 7527136360068471586846) (lf 12550824083) (lf 12550824083)) (node (lf 7583965261) (lf 122607895838776) (lf 7583965261) (lf 7583965261)) (node (lf 17114718415) (lf 1071933684510588940) (lf 17114718415) (lf 17114718415))) (node (node (lf 2080563207) (lf 900809546275553310) (lf 2080563207) (lf 2080563207)) (node (lf 11585104750433446281242) (lf 1116992771199860790) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 6510288969) (lf 1004410480854859824) (lf 6510288969) (lf 6510288969)) (node (lf 8121147495) (lf 8707655917696434176020) (lf 8121147495) (lf 8121147495))) (node (node (lf 88521357615247) (lf 1080969471201902627) (lf 88521357615247) (lf 88521357615247)) (node (lf 97926681079912863791333380) (lf 9150666030031676768320) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 106994141370981130044981282) (lf 6272523563778688778248) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445881521099734106334) (lf 1062963872007028816) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 11074117765) (lf 3522881) (lf 936842186350624810) (lf 11074117765)) (node (lf 4093943821) (lf 9150422813661565763608) (lf 4093943821) (lf 4093943821)) (node (lf 130305886871693) (lf 950352989259120652) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846266603) (lf 666609714691473420) (lf 16846266603) (lf 16846266603))) (node (node (lf 13892706439) (lf 3482023) (lf 1062963868517138492) (lf 13892706439)) (node (lf 134152768077972) (lf 9150503881753393463326) (lf 134152768077972) (lf 134152768077972)) (node (lf 1728707) (lf 17181696160) (lf 1728707) (lf 1728707)) (node (lf 132507192107241) (lf 765699907113009166) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 31337759285257) (lf 878304194132918326) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953542815) (lf 8855337977568157040698) (lf 12953542815) (lf 12953542815)) (node (lf 680011) (lf 116010825252920) (lf 680011) (lf 680011)) (node (lf 2039929) (lf 140748495519780) (lf 2039929) (lf 2039929))) (node (node (lf 1466531) (lf 109957605818435) (lf 1466531) (lf 1466531)) (node (lf 5302181895) (lf 9150539933640156676168) (lf 5302181895) (lf 5302181895)) (node (lf 8929278100447367282850) (lf 792721504474628104) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260675) (lf 7674611236765148987428) (lf 3260675) (lf 3260675)))) (node (node (node (lf 10134610055) (lf 3375437) (lf 1153051258388316202) (lf 10134610055)) (node (lf 1958065) (lf 7600977376260437671960) (lf 1958065) (lf 1958065)) (node (lf 8707854109071898083468) (lf 1004392886386851854) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 893029) (lf 8781388846397831544844) (lf 893029) (lf 893029))) (node (node (lf 1225023082331226120) (lf 3441021) (lf 8707908152260916215888) (lf 1225023082331226120)) (node (lf 35737953558553) (lf 837769592691966006) (lf 35737953558553) (lf 35737953558553)) (node (lf 729171) (lf 950356289538883622) (lf 729171) (lf 729171)) (node (lf 141303419314353) (lf 7674611224670521081870) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 7969822186296669536392) (lf 1144021519950659638) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 17114259615) (lf 9371900854828492554298) (lf 17114259615) (lf 17114259615)) (node (lf 2056403) (lf 122609505796156) (lf 2056403) (lf 2056403)) (node (lf 9445854497302812360888) (lf 1098971778305130538) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 11879637157) (lf 113262784675918) (lf 11879637157) (lf 11879637157)) (node (lf 57729259970569) (lf 1117004865827766348) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443613413) (lf 747672308961034248) (lf 16443613413) (lf 16443613413)) (node (lf 3277077) (lf 936838887815741476) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1138821) (lf 3211559) (lf 7674638259462424887334) (lf 1138821)) (node (lf 1044931881714614408) (lf 1144046255204073539) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 5302231115) (lf 1144050653250650208) (lf 5302231115) (lf 5302231115)) (node (lf 66528037642313) (lf 1153022668803866632) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1138699) (lf 3359067) (lf 8707800048277673082928) (lf 1138699)) (node (lf 16174817457) (lf 7379517371482252951582) (lf 16174817457) (lf 16174817457)) (node (lf 53331750412365) (lf 950373880517230612) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175194347) (lf 8707655913298387664908) (lf 16175194347) (lf 16175194347))) (node (node (lf 1253525) (lf 954870333587488792) (lf 1253525) (lf 1253525)) (node (lf 16711688377) (lf 8855355989767643299894) (lf 16711688377) (lf 16711688377)) (node (lf 1827015) (lf 1071979318270083114) (lf 1827015) (lf 1827015)) (node (lf 8121131093) (lf 140748226986004) (lf 8121131093) (lf 8121131093))) (node (node (lf 14832279693) (lf 900825489529700416) (lf 14832279693) (lf 14832279693)) (node (lf 1597507) (lf 7822347334334842257472) (lf 1597507) (lf 1597507)) (node (lf 1827023) (lf 1062977069569114216) (lf 1827023) (lf 1827023)) (node (lf 1711434935858593852) (lf 140749837697080) (lf 1711434935858593852) (lf 1711434935858593852)))) (node (node (node (lf 2483101701) (lf 3506487) (lf 7674638261661448142890) (lf 2483101701)) (node (lf 4093992997) (lf 7822239225953552613400) (lf 4093992997) (lf 4093992997)) (node (lf 59928820162573) (lf 1004417075240370184) (lf 59928820162573) (lf 59928820162573)) (node (lf 136905372803273) (lf 1153051256106614792) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 13758472331) (lf 3178857) (lf 1044936275599523896) (lf 13758472331)) (node (lf 12416606373) (lf 8855301933377975222302) (lf 12416606373) (lf 12416606373)) (node (lf 7584096337) (lf 116011631378500) (lf 7584096337) (lf 7584096337)) (node (lf 62129856946257) (lf 8707745985290935238668) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10671562903) (lf 954870333990141982) (lf 10671562903) (lf 10671562903)) (node (lf 16845856947) (lf 9372062982216054931510) (lf 16845856947) (lf 16845856947)) (node (lf 5973286937) (lf 1044957720908464176) (lf 5973286937) (lf 5973286937)) (node (lf 8523800631) (lf 1044916484390223892) (lf 8523800631) (lf 8523800631))) (node (node (lf 8191075032088930599054) (lf 1116998271643877440) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 125907840344261) (lf 7822338331533634011208) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876163) (lf 7674476113383164837896) (lf 1876163) (lf 1876163)) (node (lf 141303956250817) (lf 1071984265401319528) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 13221798021) (lf 3260741) (lf 1098971775351881770) (lf 13221798021)) (node (lf 11068316686594471133196) (lf 7600923333064909127704) (lf 11068316686594471133196) (lf 11068316686594471133196)) (node (lf 130306960662733) (lf 950360685840629772) (lf 130306960662733) (lf 130306960662733)) (node (lf 16040943819) (lf 792721504743063564) (lf 16040943819) (lf 16040943819))) (node (node (lf 3288457229) (lf 3342709) (lf 1071984262045827132) (lf 3288457229)) (node (lf 31339772796967) (lf 8855392005370522796062) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327135043605) (lf 1004399484933111844) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419363561) (lf 936836692953399310) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10330573028832560988168) (lf 918841538581725238) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 17114341559) (lf 918836585008037946) (lf 17114341559) (lf 17114341559)) (node (lf 1007643) (lf 1044951124375568440) (lf 1007643) (lf 1007643)) (node (lf 66527500640313) (lf 1044926383753330726) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1876133) (lf 1144024267454660680) (lf 1876133) (lf 1876133)) (node (lf 15503794375) (lf 1144024264971386952) (lf 15503794375) (lf 15503794375)) (node (lf 7047258181) (lf 1044923083607834632) (lf 7047258181) (lf 7047258181)) (node (lf 3350935) (lf 1153014974101405732) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122313) (lf 3490125) (lf 828759092486406192) (lf 1122313)) (node (lf 16040419495) (lf 9150503878454858579992) (lf 16040419495) (lf 16040419495)) (node (lf 61028197556239) (lf 1004403881503293454) (lf 61028197556239) (lf 61028197556239)) (node (lf 1080994218402152652) (lf 6567806579146423091212) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 12013707411) (lf 3359103) (lf 9003074071839315427408) (lf 12013707411)) (node (lf 1405158271937331224) (lf 7379562420672666271798) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 680007) (lf 1098994318696153126) (lf 680007) (lf 680007)) (node (lf 9445818464107210014896) (lf 1153018271159943182) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 2080595987) (lf 900827140340645946) (lf 2080595987) (lf 2080595987)) (node (lf 35738222010417) (lf 9150666026733141884986) (lf 35738222010417) (lf 35738222010417)) (node (lf 2056347) (lf 129756532932668) (lf 2056347) (lf 2056347)) (node (lf 9445854496202495295672) (lf 96767761154096) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 12416589991) (lf 116554675683363) (lf 12416589991) (lf 12416589991)) (node (lf 99135754527527676485877768) (lf 9372062994310682837068) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443547813) (lf 765686707470549000) (lf 16443547813) (lf 16443547813)) (node (lf 3375385) (lf 1098968476816998436) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1138823) (lf 3326247) (lf 936839987327369254) (lf 1138823)) (node (lf 1400875) (lf 6862900447727854010392) (lf 1400875) (lf 1400875)) (node (lf 13893214411) (lf 950340894362599432) (lf 13893214411) (lf 13893214411)) (node (lf 13282196222757368004680) (lf 1062924286098374664) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 10403029131) (lf 3318163) (lf 8781695110963702595632) (lf 10403029131)) (node (lf 63225878437907) (lf 8855256897381701435422) (lf 63225878437907) (lf 63225878437907)) (node (lf 62128917192783) (lf 116009483894820) (lf 62128917192783) (lf 62128917192783)) (node (lf 140203907735759) (lf 801717703512834060) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1220741) (lf 1116999920173121560) (lf 1220741) (lf 1220741)) (node (lf 16711688377) (lf 927841585239539766) (lf 16711688377) (lf 16711688377)) (node (lf 1630359) (lf 140752455024682) (lf 1630359) (lf 1630359)) (node (lf 16443662549) (lf 6494001592850987663380) (lf 16443662549) (lf 16443662549))) (node (node (lf 120957017735308) (lf 927847087293972544) (lf 120957017735308) (lf 120957017735308)) (node (lf 1614019) (lf 9371873836529263165504) (lf 1614019) (lf 1614019)) (node (lf 12986944728738600517712) (lf 1071986467847127148) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1720444884832075870) (lf 129753110380604) (lf 1720444884832075870) (lf 1720444884832075870)))) (node (node (node (lf 2483200005) (lf 3359035) (lf 9002803834970951778346) (lf 2483200005)) (node (lf 7315365931) (lf 9371765728147973521432) (lf 7315365931) (lf 7315365931)) (node (lf 100344827885064449117683724) (lf 140746615840776) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9150666052579048063176) (lf 6272532573176966791180) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 2080497675) (lf 3342697) (lf 1153035866164822072) (lf 2080497675)) (node (lf 16443138213) (lf 7822320294045380313118) (lf 16443138213) (lf 16443138213)) (node (lf 132505178579145) (lf 127557510103144) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856716849) (lf 1153035863212032012) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12282159251) (lf 107212987695134) (lf 12282159251) (lf 12282159251)) (node (lf 138001260109995) (lf 7822284280641524072506) (lf 138001260109995) (lf 138001260109995)) (node (lf 14564368537) (lf 1071979318672736304) (lf 14564368537) (lf 14564368537)) (node (lf 16712130791) (lf 1153051256911921172) (lf 16712130791) (lf 16712130791))) (node (node (lf 105563922088088) (lf 1144019866924638272) (lf 105563922088088) (lf 105563922088088)) (node (lf 117111747289221) (lf 9371864833728054919240) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892547) (lf 720654014831771656) (lf 1892547) (lf 1892547)) (node (lf 1157564758855909568) (lf 140753327358060) (lf 1157564758855909568) (lf 1157564758855909568)))) (node (node (node (lf 4764803079) (lf 3293511) (lf 8707746001783609655338) (lf 4764803079)) (node (lf 11879669927) (lf 9150449835259330035736) (lf 11879669927) (lf 11879669927)) (node (lf 121509793800333) (lf 950373879980359692) (lf 121509793800333) (lf 121509793800333)) (node (lf 9224444023324234301610) (lf 6272631652368769122316) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5436219407) (lf 3424633) (lf 140753326932028) (lf 5436219407)) (node (lf 93696104703966975552176150) (lf 1144001175227203614) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 134704738771141) (lf 950373881590972452) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507191877809) (lf 140748226936846) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 88520954912905) (lf 100062001020963) (lf 88520954912905) (lf 88520954912905)) (node (lf 1532087) (lf 7822347331036307374138) (lf 1532087) (lf 1532087)) (node (lf 1810635) (lf 140749837066296) (lf 1810635) (lf 1810635)) (node (lf 13872496543862660726840) (lf 801734202898137130) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1324114368157466630) (lf 954875276826345539) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 15503777927) (lf 7822347340931912024140) (lf 15503777927) (lf 15503777927)) (node (lf 7315693605) (lf 6272631650169745866760) (lf 7315693605) (lf 7315693605)) (node (lf 3326217) (lf 8560081973902582349860) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4899020805) (lf 3457359) (lf 882802288551755824) (lf 4899020805)) (node (lf 1368207) (lf 9371873814539030609944) (lf 1368207) (lf 1368207)) (node (lf 100949364644900102929432590) (lf 1004417075643023374) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 130307833233612) (lf 7674611223571009454092) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 46730922074131) (lf 3473791) (lf 9003074085033454960744) (lf 46730922074131)) (node (lf 12953526455) (lf 864791190456238134) (lf 12953526455) (lf 12953526455)) (node (lf 974919) (lf 950357389318963242) (lf 974919) (lf 974919)) (node (lf 9445818463007429755056) (lf 882783596854083598) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1269907) (lf 927848738104918074) (lf 1269907) (lf 1269907)) (node (lf 175926222979120) (lf 7600959383852160712768) (lf 175926222979120) (lf 175926222979120)) (node (lf 6510321741) (lf 130856849883196) (lf 6510321741) (lf 6510321741)) (node (lf 1007675) (lf 1062946279820984368) (lf 1007675) (lf 1007675))) (node (node (lf 15637880999) (lf 1117009266760155220) (lf 15637880999) (lf 15637880999)) (node (lf 114912455614601) (lf 9371900865823608832078) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047274567) (lf 8707628889501600137224) (lf 7047274567) (lf 7047274567)) (node (lf 3359007) (lf 8707745998485074772004) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204363) (lf 3375405) (lf 140748628918310) (lf 1204363)) (node (lf 15772115115) (lf 7822131139562495524888) (lf 15772115115) (lf 15772115115)) (node (lf 13893197963) (lf 950352988990685192) (lf 13893197963) (lf 13893197963)) (node (lf 16175145191) (lf 7674728314962298044424) (lf 16175145191) (lf 16175145191))) (node (node (lf 11476787339) (lf 3473761) (lf 1153051258790969392) (lf 11476787339)) (node (lf 11289920815357025861650) (lf 837756398552432670) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 62127843418185) (lf 122606956314666) (lf 62127843418185) (lf 62127843418185)) (node (lf 17114718443) (lf 882782497342455820) (lf 17114718443) (lf 17114718443))) (node (node (lf 1237015) (lf 878301993499017246) (lf 1237015) (lf 1237015)) (node (lf 33539064487979) (lf 8855392018564662329398) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510288981) (lf 1004403883784994864) (lf 6510288981) (lf 6510288981)) (node (lf 1117027414004498644) (lf 765693304540315668) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10551960965571011592206) (lf 105559559241763) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 46734412161093) (lf 9371900858127027437632) (lf 46734412161093) (lf 46734412161093)) (node (lf 843877) (lf 140753462091886) (lf 843877) (lf 843877)) (node (lf 17249067259) (lf 936856485370658884) (lf 17249067259) (lf 17249067259)))) (node (node (node (lf 10000343173) (lf 3375425) (lf 828755793951522858) (lf 10000343173)) (node (lf 7315267621) (lf 7600896311467144855576) (lf 7315267621) (lf 7315267621)) (node (lf 130306155323595) (lf 122606285062156) (lf 130306155323595) (lf 130306155323595)) (node (lf 7315742763) (lf 8707502790911056789516) (lf 7315742763) (lf 7315742763))) (node (node (lf 9961593097067773902854) (lf 3309935) (lf 1062957271447273532) (lf 9961593097067773902854)) (node (lf 16443187349) (lf 9371846796239801221150) (lf 16443187349) (lf 16443187349)) (node (lf 131955422773448) (lf 130856850292846) (lf 131955422773448) (lf 131955422773448)) (node (lf 62129454063665) (lf 9003074034455920082956) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 6715326495144419672198) (lf 1144021518340046878) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 499771) (lf 9371810782835944980538) (lf 499771) (lf 499771)) (node (lf 1117012018828214424) (lf 140752455073840) (lf 1117012018828214424) (lf 1117012018828214424)) (node (lf 17114783975) (lf 882795697656070180) (lf 17114783975) (lf 17114783975))) (node (node (lf 417827) (lf 927851487487967304) (lf 417827) (lf 417827)) (node (lf 8412670170696942895236) (lf 9150512912042392404040) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925283) (lf 1152999579059339272) (lf 1925283) (lf 1925283)) (node (lf 3195139) (lf 747687702123823140) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9597689991) (lf 3457353) (lf 1153035865225297962) (lf 9597689991)) (node (lf 1450151) (lf 900803494800850968) (lf 1450151) (lf 1450151)) (node (lf 8117504253868195217548) (lf 140751649472524) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584194637) (lf 7231862344203410636812) (lf 7584194637) (lf 7584194637))) (node (node (lf 5436219401) (lf 3219847) (lf 8781587035567761784900) (lf 5436219401)) (node (lf 12416639127) (lf 7379535399074901999670) (lf 12416639127) (lf 12416639127)) (node (lf 8117540287063797563540) (lf 1071979317867429924) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141303419347153) (lf 1153011674090078222) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 119309428072601) (lf 1080963977066709046) (lf 119309428072601) (lf 119309428072601)) (node (lf 2089147) (lf 9371873833230728282170) (lf 2089147) (lf 2089147)) (node (lf 1827019) (lf 116011630624828) (lf 1827019) (lf 1827019)) (node (lf 141303956283625) (lf 936842191719497770) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1892519) (lf 1117004870861127756) (lf 1892519) (lf 1892519)) (node (lf 57729259986953) (lf 8855392030659290234956) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906709733) (lf 7674584199774221926408) (lf 15906709733) (lf 15906709733)) (node (lf 3522833) (lf 1153018272636338212) (lf 3522833) (lf 3522833)))) (node (node (node (lf 10268778631) (lf 3424597) (lf 1071953475719888944) (lf 10268778631)) (node (lf 1071953479747289230) (lf 9371900836136794882072) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 131405666967695) (lf 950350790772703252) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129856897103) (lf 9002776796880513089548) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 10182981044251920580612) (lf 113262784528419) (lf 1153052362329145452) (lf 10182981044251920580612)) (node (lf 12953526455) (lf 7600959378354602573878) (lf 12953526455) (lf 12953526455)) (node (lf 1777875) (lf 950367284923760682) (lf 1777875) (lf 1777875)) (node (lf 16443662515) (lf 140747018305550) (lf 16443662515) (lf 16443662515))) (node (node (lf 10671579275) (lf 107214866743354) (lf 10671579275) (lf 10671579275)) (node (lf 12953460897) (lf 9150485886046581620800) (lf 12953460897) (lf 12953460897)) (node (lf 761933) (lf 17181696060) (lf 761933) (lf 761933)) (node (lf 17114816699) (lf 97867272781874) (lf 17114816699) (lf 17114816699))) (node (node (lf 12416491657) (lf 131948912312355) (lf 12416491657) (lf 12416491657)) (node (lf 128106595131529) (lf 9372062995410194464846) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040927463) (lf 7674638242969750470664) (lf 16040927463) (lf 16040927463)) (node (lf 3490079) (lf 1153035864822644772) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 155655) (lf 3309861) (lf 6494019617145101828134) (lf 155655)) (node (lf 15637815433) (lf 139651063988320) (lf 15637815433) (lf 15637815433)) (node (lf 8560262142083443769480) (lf 9372026969911710318676) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1908841) (lf 801715504489578504) (lf 1908841) (lf 1908841))) (node (node (lf 13490004101) (lf 3424599) (lf 8707746005082144538672) (lf 13490004101)) (node (lf 7583834161) (lf 9372026936926361485336) (lf 7583834161) (lf 7583834161)) (node (lf 8781650092016033906830) (lf 116008409333780) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13503584176538450182222) (lf 7231916387398939181068) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1220755) (lf 900827138058944536) (lf 1220755) (lf 1220755)) (node (lf 136901614297241) (lf 9371846809433940754486) (lf 136901614297241) (lf 136901614297241)) (node (lf 1728711) (lf 1062965521945559082) (lf 1728711) (lf 1728711)) (node (lf 66528306159701) (lf 792721505279934484) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10403094669) (lf 1144016570873266234) (lf 10403094669) (lf 10403094669)) (node (lf 141300197695649) (lf 8855355995265201438784) (lf 141300197695649) (lf 141300197695649)) (node (lf 778319) (lf 1071972723750453328) (lf 778319) (lf 778319)) (node (lf 1711434936395595868) (lf 1044936279357980728) (lf 1711434936395595868) (lf 1711434936395595868)))) (node (node (node (lf 1089541) (lf 3309875) (lf 6789194546121779052586) (lf 1089541)) (node (lf 4094042155) (lf 7084369463003828371480) (lf 4094042155) (lf 4094042155)) (node (lf 59928551710789) (lf 122604673794056) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175145189) (lf 9002947931467330224136) (lf 16175145189) (lf 16175145189))) (node (node (lf 5167489035) (lf 3195235) (lf 140749434224690) (lf 5167489035)) (node (lf 16308986035) (lf 7600923336363444011038) (lf 16308986035) (lf 16308986035)) (node (lf 62128917192777) (lf 14161281084) (lf 62128917192777) (lf 62128917192777)) (node (lf 9372026984762366017742) (lf 1098955282677465100) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 3691241495) (lf 900827138461597726) (lf 3691241495) (lf 3691241495)) (node (lf 11585104750433446215706) (lf 1144014369366736950) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 8120967257) (lf 950373882396278832) (lf 8120967257) (lf 8120967257)) (node (lf 8121147447) (lf 1153018271562596372) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805829783) (lf 1080969474624847936) (lf 10805829783) (lf 10805829783)) (node (lf 97926681115941660810297348) (lf 9372026958916594040896) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892581) (lf 6493884492663606050824) (lf 1892581) (lf 1892581)) (node (lf 141304358969585) (lf 1071971071261786192) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 13221601413) (lf 3547567) (lf 1044928579018129450) (lf 13221601413)) (node (lf 7315365925) (lf 9371783742546483036184) (lf 7315365925) (lf 7315365925)) (node (lf 121510062301381) (lf 1004396184787566604) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906726091) (lf 7231790286609372577804) (lf 15906726091) (lf 15906726091))) (node (node (lf 13892837519) (lf 3506545) (lf 1071971067906097212) (lf 13892837519)) (node (lf 134152365310100) (lf 9371864810638310735902) (lf 134152365310100) (lf 134152365310100)) (node (lf 1990867) (lf 950352990869733412) (lf 1990867) (lf 1990867)) (node (lf 141303419363565) (lf 792721504877281294) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10330428896601853558792) (lf 864791194952532022) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 17114341563) (lf 9150485882748046737466) (lf 17114341563) (lf 17114341563)) (node (lf 679963) (lf 950367285863284792) (lf 679963) (lf 679963)) (node (lf 66528440295481) (lf 765703206855852070) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1351717) (lf 109964249792584) (lf 1351717) (lf 1351717)) (node (lf 6912794631) (lf 9371900862525073948744) (lf 6912794631) (lf 6912794631)) (node (lf 1876069) (lf 87970057519112) (lf 1876069) (lf 1876069)) (node (lf 3293443) (lf 8560054952304818077732) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208351879) (lf 3391821) (lf 1153055656434892842) (lf 11208351879)) (node (lf 16040468623) (lf 7822338305145354944536) (lf 16040468623) (lf 16040468623)) (node (lf 1695823) (lf 950352989393338382) (lf 1695823) (lf 1695823)) (node (lf 893005) (lf 1153011673955860492) (lf 893005) (lf 893005))) (node (node (lf 1225023082331209736) (lf 3473789) (lf 8781695128555888640080) (lf 1225023082331209736)) (node (lf 66524816023607) (lf 8855274924974350483510) (lf 66524816023607) (lf 66524816023607)) (node (lf 729159) (lf 1004399485067329574) (lf 729159) (lf 729159)) (node (lf 132506789224625) (lf 8707628892800135020558) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 7969822190145161576584) (lf 864793393975787578) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 2089119) (lf 1080966172667281466) (lf 2089119) (lf 2089119)) (node (lf 1728667) (lf 127557509644348) (lf 1728667) (lf 1728667)) (node (lf 9445854497302812229816) (lf 140748898172970) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12416508069) (lf 1080977173353726030) (lf 12416508069) (lf 12416508069)) (node (lf 57729796874249) (lf 1144026463994642508) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676933) (lf 7674593206973476683784) (lf 15906676933) (lf 15906676933)) (node (lf 3293461) (lf 1044925280483246116) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1204357) (lf 3227943) (lf 1153018272770555942) (lf 1204357)) (node (lf 1044936279761125512) (lf 1144046259834699888) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 7181279307) (lf 9372063014101892137072) (lf 7181279307) (lf 7181279307)) (node (lf 108807751488355205487820872) (lf 882780298319200264) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 2885787659) (lf 3391835) (lf 8781587024572645507120) (lf 2885787659)) (node (lf 16174817457) (lf 7527091324072197799966) (lf 16174817457) (lf 16174817457)) (node (lf 5436465229) (lf 1044951121959649300) (lf 5436465229) (lf 5436465229)) (node (lf 140203907735783) (lf 8781442889593360089100) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14295441557) (lf 89620398997528) (lf 14295441557) (lf 14295441557)) (node (lf 1515673) (lf 9150503894947532996662) (lf 1515673) (lf 1515673)) (node (lf 2023647) (lf 1098994318964588586) (lf 2023647) (lf 2023647)) (node (lf 7852564565) (lf 6125057704176870785044) (lf 7852564565) (lf 7852564565))) (node (node (lf 87971266199692) (lf 900827140743299136) (lf 87971266199692) (lf 87971266199692)) (node (lf 565315) (lf 927847082797678656) (lf 565315) (lf 565315)) (node (lf 2089183) (lf 1071984268823871592) (lf 2089183) (lf 2089183)) (node (lf 1711431637323710524) (lf 107762877497404) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 4630585349) (lf 3178809) (lf 8560081977201117233194) (lf 4630585349)) (node (lf 2885984269) (lf 819738701508034584) (lf 2885984269) (lf 2885984269)) (node (lf 59928551661581) (lf 1044951121154342920) (lf 59928551661581) (lf 59928551661581)) (node (lf 16712081641) (lf 1153052355618258952) (lf 16712081641) (lf 16712081641))) (node (node (lf 13758472325) (lf 3211625) (lf 1062950674377441336) (lf 13758472325)) (node (lf 12416606357) (lf 9150449838557864919070) (lf 12416606357) (lf 12416606357)) (node (lf 114912858317001) (lf 122608701145156) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129856946225) (lf 1153029266142167052) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10268893319) (lf 86867861331998) (lf 10268893319) (lf 10268893319)) (node (lf 12550758555) (lf 7379562422871689527354) (lf 12550758555) (lf 12550758555)) (node (lf 8120901657) (lf 1062965522348212272) (lf 8120901657) (lf 8120901657)) (node (lf 7986798647) (lf 1062930883168141332) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805829785) (lf 1116999922857476160) (lf 10805829785) (lf 10805829785)) (node (lf 112713432342661) (lf 918844281589432392) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876131) (lf 8707493781512778776584) (lf 1876131) (lf 1876131)) (node (lf 141304291852528) (lf 140753058922600) (lf 141304291852528) (lf 141304291852528)))) (node (node (node (lf 1105927) (lf 3293509) (lf 140748897353770) (lf 1105927)) (node (lf 11068532865974057385996) (lf 7822284261949826400280) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 121510062301325) (lf 116007872462860) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040943787) (lf 87970325954572) (lf 16040943787) (lf 16040943787))) (node (node (lf 5435940877) (lf 3252619) (lf 140753058463804) (lf 5435940877)) (node (lf 65424767508531) (lf 9371900839435329765406) (lf 65424767508531) (lf 65424767508531)) (node (lf 102762974726248130400632900) (lf 1004403882979688484) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192074449) (lf 1062937482520002574) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10330573028832560971784) (lf 927848737836482614) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1581215) (lf 8855355991966666555450) (lf 1581215) (lf 1581215)) (node (lf 104576584825608356753915930) (lf 1062965522885083192) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 13872496543863466164312) (lf 1062940782262845478) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1368103) (lf 1144024269602144328) (lf 1368103) (lf 1368103)) (node (lf 13490512007) (lf 9150666034429723279432) (lf 13490512007) (lf 13490512007)) (node (lf 7047258149) (lf 1062937482117349384) (lf 7047258149) (lf 7047258149)) (node (lf 3178761) (lf 792723698397610020) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1677795335) (lf 3359055) (lf 7231952435987167510576) (lf 1677795335)) (node (lf 1400975) (lf 9371864807339775852568) (lf 1400975) (lf 1400975)) (node (lf 100949364644900102929465414) (lf 116008006680590) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 131957302051044) (lf 6789167508031340363788) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 12013756563) (lf 3383707) (lf 1153051260938453072) (lf 12013756563)) (node (lf 1405189058732695606) (lf 7527136373262611120182) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 974931) (lf 140751649685542) (lf 974931) (lf 974931)) (node (lf 8892402629997261095088) (lf 7674647253467540111374) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 2080595979) (lf 918841538850160698) (lf 2080595979) (lf 2080595979)) (node (lf 1441187618913452080) (lf 9372026955618059157562) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 9224371956932425629850) (lf 129749620613180) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2056315) (lf 882802294725836848) (lf 2056315) (lf 2056315))) (node (node (lf 11879637129) (lf 116554675683395) (lf 11879637129) (lf 11879637129)) (node (lf 99135754527527676485861384) (lf 954876377143345230) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15369543845) (lf 7231889363602151653384) (lf 15369543845) (lf 15369543845)) (node (lf 3408153) (lf 140748494700580) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1204359) (lf 3162411) (lf 1044926379994873894) (lf 1204359)) (node (lf 7181131819) (lf 7084261376612771282968) (lf 7181131819) (lf 7181131819)) (node (lf 15772262603) (lf 87970057707528) (lf 15772262603) (lf 15772262603)) (node (lf 13282196226605860044872) (lf 1071931485487333384) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 11476770955) (lf 3375457) (lf 1153049059767681072) (lf 11476770955)) (node (lf 11289668611578869858322) (lf 7084387480700872769566) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 6510223439) (lf 122606553661476) (lf 6510223439) (lf 6510223439)) (node (lf 17114734831) (lf 828739301277106188) (lf 17114734831) (lf 17114734831))) (node (node (lf 14295408773) (lf 1144003925751349272) (lf 14295408773) (lf 14295408773)) (node (lf 136902151184537) (lf 9150512902146787754038) (lf 136902151184537) (lf 136902151184537)) (node (lf 2023575) (lf 950357389721616432) (lf 2023575) (lf 2023575)) (node (lf 16712114405) (lf 747678906030800916) (lf 16712114405) (lf 16712114405))) (node (node (lf 120956615032972) (lf 927848738507571264) (lf 120956615032972) (lf 120956615032972)) (node (lf 1630403) (lf 954868680561950784) (lf 1630403) (lf 1630403)) (node (lf 1585320401457348696) (lf 1099008065611399276) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1720444884563640414) (lf 130852622024764) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 4630683653) (lf 3391803) (lf 1153018273038991402) (lf 4630683653)) (node (lf 7315218445) (lf 7084387477402337886232) (lf 7315218445) (lf 7315218445)) (node (lf 100344827939109294114947084) (lf 140751649439752) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1925227) (lf 6493893502061884063756) (lf 1925227) (lf 1925227))) (node (node (lf 5301723147) (lf 3162479) (lf 1153051259327840312) (lf 5301723147)) (node (lf 16443138197) (lf 900806793335734302) (lf 16443138197) (lf 16443138197)) (node (lf 114912791199944) (lf 129756533358700) (lf 114912791199944) (lf 114912791199944)) (node (lf 62129722695761) (lf 8707908114877520871436) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10671546503) (lf 1080953531370700830) (lf 10671546503) (lf 10671546503)) (node (lf 1126002723126591642) (lf 864793389479493690) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16711885001) (lf 1098994319367241776) (lf 16711885001) (lf 16711885001)) (node (lf 16712130743) (lf 765702107344224292) (lf 16712130743) (lf 16712130743))) (node (node (lf 303139) (lf 1144021520621748288) (lf 303139) (lf 303139)) (node (lf 8412670172896167502018) (lf 7822347338732888768584) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892515) (lf 6493893499862860808200) (lf 1892515) (lf 1892515)) (node (lf 141303889133760) (lf 140753461575790) (lf 141303889133760) (lf 141303889133760)))) (node (node (node (lf 2617368583) (lf 3375433) (lf 1153029268155433002) (lf 2617368583)) (node (lf 1450155) (lf 9371810764144247308312) (lf 1450155) (lf 1450155)) (node (lf 130305886822541) (lf 1044951121422778380) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941613) (lf 6493992581253686394892) (lf 1941613) (lf 1941613))) (node (node (lf 3288440841) (lf 3449251) (lf 140753461166140) (lf 3288440841)) (node (lf 11437512781245968597014) (lf 9150666011339979096094) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 119311307415701) (lf 1004417077119418404) (lf 119311307415701) (lf 119311307415701)) (node (lf 141303419347177) (lf 6272631653468280750094) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 101715094446217) (lf 100066497658934) (lf 101715094446217) (lf 101715094446217)) (node (lf 12550856863) (lf 927843784262795322) (lf 12550856863) (lf 12550856863)) (node (lf 2056413) (lf 140751649833016) (lf 2056413) (lf 2056413)) (node (lf 13872496542763149099064) (lf 828755800662409258) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10847144912192639614982) (lf 954875284275494988) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1646665) (lf 927853679867445324) (lf 1646665) (lf 1646665)) (node (lf 7852564549) (lf 6493992579054663139336) (lf 7852564549) (lf 7852564549)) (node (lf 3293455) (lf 8707655926492527198244) (lf 3293455) (lf 3293455)))) (node (node (node (lf 40133852209157) (lf 3539279) (lf 936845484885508144) (lf 40133852209157)) (node (lf 1958055) (lf 954846690329395224) (lf 1958055) (lf 1958055)) (node (lf 131405666967755) (lf 1062972117136277518) (lf 131405666967755) (lf 131405666967755)) (node (lf 131957302001868) (lf 8560054939110678544396) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 46730922074117) (lf 3506559) (lf 1153051262549065832) (lf 46730922074117)) (node (lf 1515703) (lf 8855301946572114755638) (lf 1515703) (lf 1515703)) (node (lf 581655) (lf 950360687853895722) (lf 581655) (lf 581655)) (node (lf 7852679219) (lf 936826793187835918) (lf 7852679219) (lf 7852679219))) (node (node (lf 1269899) (lf 954865386523361338) (lf 1269899) (lf 1269899)) (node (lf 1441187618913452080) (lf 7822320312737077985344) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 794717) (lf 134154579509308) (lf 794717) (lf 794717)) (node (lf 8523833403) (lf 1071953479075741744) (lf 8523833403) (lf 8523833403))) (node (node (lf 12416589989) (lf 1117009268907638868) (lf 12416589989) (lf 12416589989)) (node (lf 119311039013061) (lf 1080977167783559246) (lf 119311039013061) (lf 119311039013061)) (node (lf 7047274535) (lf 1153014972222357512) (lf 7047274535) (lf 7047274535)) (node (lf 3408159) (lf 8560226089090658467876) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1335435) (lf 3391789) (lf 1153029267886997542) (lf 1335435)) (node (lf 15771984011) (lf 711652310450946072) (lf 15771984011) (lf 15771984011)) (node (lf 15772246155) (lf 950356287525617672) (lf 15772246155) (lf 15772246155)) (node (lf 136904835915977) (lf 8707745983091911983112) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11476885643) (lf 3490145) (lf 1153052358302613552) (lf 11476885643)) (node (lf 12550856883) (lf 8855274911780210950174) (lf 12550856883) (lf 12550856883)) (node (lf 5436448841) (lf 116010289201200) (lf 5436448841) (lf 5436448841)) (node (lf 140203773452495) (lf 936825693676208140) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 2080579607) (lf 837759151492251678) (lf 2080579607) (lf 2080579607)) (node (lf 33539064487963) (lf 9150539923744552026166) (lf 33539064487963) (lf 33539064487963)) (node (lf 5973385289) (lf 116010288382000) (lf 5973385289) (lf 5973385289)) (node (lf 2023543) (lf 8707628896098669903892) (lf 2023543) (lf 2023543))) (node (node (lf 1288081172555055126) (lf 105564055797824) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 42336097181701) (lf 1080969471202164800) (lf 42336097181701) (lf 42336097181701)) (node (lf 942181) (lf 140753864646772) (lf 942181) (lf 942181)) (node (lf 17249067255) (lf 1062957274937262148) (lf 17249067255) (lf 17249067255)))) (node (node (node (lf 11074084997) (lf 3408193) (lf 8707691958588081111082) (lf 11074084997)) (node (lf 4094042125) (lf 7822257240352062128152) (lf 4094042125) (lf 4094042125)) (node (lf 114912724082829) (lf 950349690724188172) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449960523) (lf 1152999579327774732) (lf 7449960523) (lf 7449960523))) (node (node (lf 10671480971) (lf 3342703) (lf 1071964470836232252) (lf 10671480971)) (node (lf 16443023509) (lf 7822338308443889827870) (lf 16443023509) (lf 16443023509)) (node (lf 131955422757064) (lf 134155385176180) (lf 131955422757064) (lf 131955422757064)) (node (lf 13577312605488510795824) (lf 1153051256375050252) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1253401) (lf 837769590141796387) (lf 1253401) (lf 1253401)) (node (lf 532541) (lf 7600959380553625829434) (lf 532541) (lf 532541)) (node (lf 761931) (lf 116010422599730) (lf 761931) (lf 761931)) (node (lf 17114783927) (lf 936838893184614436) (lf 17114783927) (lf 17114783927))) (node (node (lf 1351843) (lf 954873085252239432) (lf 1351843) (lf 1351843)) (node (lf 8412670172895966150788) (lf 9371873840927309676616) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990851) (lf 666607515668217864) (lf 1990851) (lf 1990851)) (node (lf 3219847) (lf 6494019616045590200356) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10134560903) (lf 3490121) (lf 8707908131370195288106) (lf 10134560903)) (node (lf 11879637135) (lf 8855337958876459368472) (lf 11879637135) (lf 11879637135)) (node (lf 8707800064226900869260) (lf 140752454778892) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 925805) (lf 7674584201973245181964) (lf 925805) (lf 925805))) (node (node (lf 1225023080049508360) (lf 3375485) (lf 1153035866970128452) (lf 1225023080049508360)) (node (lf 12282388647) (lf 7527109351664846848054) (lf 12282388647) (lf 12282388647)) (node (lf 9003002018649834406036) (lf 140751649669156) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141303419347121) (lf 747675607495917582) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 6789122479188201341064) (lf 1080971125167358006) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 17114292383) (lf 954865382027067450) (lf 17114292383) (lf 17114292383)) (node (lf 2056415) (lf 122608700391484) (lf 2056415) (lf 2056415)) (node (lf 141303956283609) (lf 1044928582776586282) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 12282290311) (lf 1144026466477916236) (lf 12282290311) (lf 12282290311)) (node (lf 57729796874309) (lf 9150539935839179931724) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443580645) (lf 8560027915313891016712) (lf 16443580645) (lf 16443580645)) (node (lf 3178773) (lf 828752495416639524) (lf 3178773) (lf 3178773)))) (node (node (node (lf 110511187370119) (lf 3473749) (lf 1098975073886765104) (lf 110511187370119)) (node (lf 1450033) (lf 1080947480969609240) (lf 1450033) (lf 1450033)) (node (lf 8781650092566125297862) (lf 950352989795991572) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69826572574799) (lf 1153014972490792972) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1243039678052057092) (lf 878288798956634136) (lf 1153055660864077932) (lf 1243039678052057092)) (node (lf 106115288719513) (lf 7822320307239519846454) (lf 106115288719513) (lf 106115288719513)) (node (lf 1827033) (lf 1004410480452206634) (lf 1827033) (lf 1827033)) (node (lf 16846315699) (lf 7674728318260832927758) (lf 16846315699) (lf 16846315699))) (node (node (lf 12550660251) (lf 1080971125435793466) (lf 12550660251) (lf 12550660251)) (node (lf 17248559281) (lf 9371846814931498893376) (lf 17248559281) (lf 17248559281)) (node (lf 14832804045) (lf 950373883738456132) (lf 14832804045) (lf 14832804045)) (node (lf 16846315707) (lf 1044932980823097394) (lf 16846315707) (lf 16846315707))) (node (node (lf 15637880997) (lf 131952334995552) (lf 15637880997) (lf 15637880997)) (node (lf 8560262142083443769540) (lf 1080980466318442580) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638257831) (lf 8560081958509419560968) (lf 15638257831) (lf 15638257831)) (node (lf 3522847) (lf 8707908128071660404772) (lf 3522847) (lf 3522847)))))))
set_option maxRecDepth 524288 in
private def p39642 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19ba8f6c40b08c547ae26184daa3d3228444f513d8c861b1489e5121a242052a8f3c11f235147961e78518a32b18948ca51e389d6165a34ec69d0d4217128f0c7130e2e17128efc6970f491fbe2b984c1023e14a42c587eea3bb1dd419d878aa3b714ec0b151d78b12475a8ecc8ef112d466e2c4919aa3af165c44b88ef23371fd4476919aa3ab14ec8c951b18b1246c28cec523098246728e9d10b23a30dc48e7c89f239b2284421519f8a6e18b43b5487ba33e21ea8e5c771221646fc8e4c897238f23bc47651c5912e442a8e1c10d032547060878192a37f16243968792a37b150c3c551bb8a52165a8dcc793236f23b48dac8ef107a0dc28d9c58b236315dc8be91a311c213a447188990b2d46be0858103004946b689a878aa357238c47051a98b1605c40cf47ef89a621ec47187f70fde22640ce814901a616528d3c881114223a43c5487d91ae21f28d2c4c10a3a134c30c910aa34716243b8917d0f264686470919f91c623c28cec4d3029621ec47187eea337067c27c8792a33304b40b151978f16165c89ad13511c14656399858f0c3617143bd86890f49464e0988162a32322843fe518f913e228446c518d86e246263fa918791de20f28bec7710f1545ee298858109b945de2bf83ab09b945c6175852f0299458e46c87f391421fca89ec5dd0ce11efe0e1913c83931794365866e836f06dc0e447bd9c221ef43df8df08f7b000c6ee82570f7a37f289ec0970445389e04f856e9c3b19147054de78a7636ee3998768985b019428c4c2b8e6e22c629b86330ed11efe001822d1bb9171e0018ddd0b8e388c1238e108b8f22c43df81790b8d1efe45880031bba0cd471345c7985630b42e38e0b0f7e36b2427c895109d1efe0018ddd048a38422e3d13d0c921efc0018ddd036e095412d82591bce38946dd85f900ae45c433885c70bce387401c81c903aa457e4058800a27b000c6ee8e279be208b47084e0b888a11642b74e09879a101a6e0c4430add23362fb8614916307140018ddd1c22091411682471b5a37c47118825812e457a411c3cf00491f361c784cd074d1efe6fe80031bba1ef611c8e108f7714c428c47b9809644f23b6c7cd11991d963b285030ed919de46788b088cb190c33742998f72002214bc1b9059a0a620e9c7bd001100162f4866e800711946fe917d08ca37f40df8e11047e089c1208dad1be2388c04b864904460c6c0018e27057e0aec15a8dc11c1638240759187037a0b3414b88250f7e20340e985f922ed000e70884651bfa090471182271be219240df823f1b5a025c111831b2316387400180051c16079c0ff82ad0572379c2018e091b8206e48b1917a800b025c32481bf04460c6c00287bb104619dc1948e089c431acc3084677837a1bdc8c48298800b19248c58e1d0bae19da001c003000a00dc6e082bf05660ae47138e091c16175c37b829d10461eec33bc8ad0cde38a435486c70dae389471087490ced462e22b8674a3130b348c3c2691bcd4616328856ea307191433a43bf872a115c1df5181871e175c26683a8a2ff114c220856ea2f71bdc075917aa2fb17a471182411c2145ee07f829d0fbe45e646d8822a2ef09c471251758ad211828b9c0690a31232e1ca83be901f22ec465480b91b6202a3e1c7c3101d22ae2d287cd115545b632286470add206646e881888cb0794232516981d60a5a232ce1104ae37c48b68e27056a382418e8de7037207dc70582cd08ca37040758297104a1efc40681fb1c4217dc8b451718dbe38a28b7c82311b620ba8b6cde722da07ec710516d9c2206e42fb87851c4638a42f486df0cde18dc3248df104c636ec048914f101a1efc40c833d043145ae1ca804d0bde0eea8b4d14f04c636ea8b3c38f006e0ea28b2c5b90cdd458e26584cd1c3a45861ca804d0bde0ef28afc64904451f9e0dc81d28f931f243f3481791b6205a8aec6490cdd11960fb8e0b08ca388c2f481e503f60acc15f8de71c4238447048e27037217dc16686f71c521b7c33786491be20c740e9829922b720348acc8dd104911962328dad0312372a232c24b1c21117e232855508bd455e89b8196a2ab14c48a9c58109bd454632980a1044519de2f986108ce719cc2d48676a29f06ec02b81d4a29b23bc3fa4bd98efa2ce25d5cbd917562ec42478bba9757129424c8baa97b312ac24f849317b1452e02985f703a9452637e85df0e39451e3918755228b0dd48a1c8d511ae210242ec8c510b945060b981aca27f0cdc204c7810efe1712201c4090a02100a89ec39509b217ac1df513b872a112c2f78119077d1936326864b0add44e629c8164a26f05d40bb80248c33226430bc8e310f5167630c859d0c2d44d64718898a26719745915131881a10ca897c41d090d44b60df81c1041d44ae1ad8b42a2530c3c089816489e713e42798792a24f16341e58415095e1202892c3cb0909448e20a845aa2431fd447787eca23f162c0b88777034244763c981698ffa228447b415f82d214140af511b8be6190434251198bbe18d288bc5130a0644560448404a22714bc1748752a2231ac435690caa21f145c2818089021a44361878164a217161428e85730b2d4426093819ea20f15d42518432a20b161425685290b35440e2ba85850946440629485929cbb025404c856e9b573974018802d1b55397672e80291bb5) (q (ReplayFast.packedGroup 6 0x4a6c3a7446d88da20ea908c88524224a241cd870309c54aae0ec8210a5530a643ef52a78c9e088a952c70d222549c60a6920924e14a6e27a83e8a51318343ab52719136166a92dd14d24a3225c2cd521190b6221430683e909ea1d528fec5130ed120be14c882ea3f710f42b751e3839a072c46551a58e6e1da28cac3cb07fd45a63818786a27700f402084dca25304ec477c0630a31238e38180f309c1237609a802491b7161c94d48d78a764a2246ac57724a1233e2c291fc918b16148f148bf82e2496a45dc17124e122de3d39194916b15cc8d248a9808a44ea453c4b323f522962c29210914319143374895837a45a2449c535225106862c581a083a306e40e8459b8b0a166a14dc1bd05350a760de829c83ab06e40ea4219837608621d2c38f07490e9e1c783a687470e3c1d143a9871e0ea2238c58708e1134e26084d2899f130426745998b0a16623c9c5890f2506762c5819c8347162c0d147958b121e523ccc5890f3111d62c3847488df161c23744738b0e11ca42fc8a110bd1f0646787c08fc7233c3f1488991ba22220e9c8dd03a5212e46e884a8fc323743f0480391ba200a435c8c510d51f6e46287da90ab235c42a488591ae2352431c8e310c5219e4718866903f238c40f483b91de221241ac8ef10691fae41d87ea912320ec45f488f907622d2428c83b10a10f2644a83c88faf22543eb47d3912a1f4a094c8bb025120c645d88308fcb22ec3f245a591b6169214cc8db0531223646d88b68b4b22942d2488b91521692444c8a70b49153e449854e910f22442a74885911a153a431c88f0a9d13ee44484fa90c3222c27d4855910e13ea429c88509f5104e43084128fd7218c20943c990aa0f223e5c853079104a63f5812880131f2c00447c58f8a00223e0c7c100114a8e39192a18eee05c488e529f8bee075e0dc81d68b2716142c9419f8b16067a93ac5290b2b16142ca44db8a6215fc26d47978b121e5a889c727222547de29d9274a3ab0c1c8ea517b898645ea8c0c037230130ae1828c2aa28316448a0512f8b1a44ba1dbc395076d0ef61ca83bc8e03131c38040f1899203c2271c4c309c5137626184dc89c3130c2704421873210821dcc39507710eee1ca83ba8903163424042238386088a241c58d090511fe2c6847e890b163424244878b1a121a3d2c58f0f4937760018ddc8557071415541ad8b2206b239cc73923ed20960e18824a2a3070c8a844df8a661604261811909bd4a76250865d21dd4a6e0ce854b08e1137e38c84dea20314a42c2814d2416440294cd2310ea54a5e09082d6a52b16341e58518a527133469b529191d221b6450886ca51f2204474528d8e061d92945c13102c94a2639983130ece1dac38991948b2f16142cb52518a4e494292dc11f24b54946928878aa50f0be492752858b16047c0cf526d892249b2941d14306dd461e8c38374a50303cc8f9527f907a0dca42dc8d710b549f690581468fe31fc446b884106e1490e2c48777248523b6477858911da1e4a8efc58f23bd49ee1718766a4f31ddc8df51d7a3ae49de27584e9223949d639b83070ed549ce1898764a3db195c8f652718a4e1ddc8eb526f8e4e1d52892c591018e4492268c4c109a149062c59240a4db0f0c1f6526b837e0b0a934c7330ecd499e1ce83e88f8f002444a87c6a377162c8dd5265823e052a884c58b221147ee1e591faa4c712ac845488191422202423c0e70fbb211c3ee486f91de21ba0a7c5fd0d4d051e0a784eb028d136e26184daa2ef130c8bb52619146497e422837691872314461525d8a0a145c3b3525b8eea1c8c88e518d8b164632928c75311c349444705189823e0dc48c491a8a4a746ac41f511d8b12447291dc52f24a5480691d8752a37316248dc411b8236480292cc4150add495e2b58462a4ab02bc0cb52258b0a15dc3b89224a4a7052c8b18752a4a3238c469521da43a1d3a88ed11d033d493e08781310a6a058a926c4c10e1a134a925c415097d492619d8370a48f03cc922c1790325486e09882f92435490e39191b8a483067c8c48374a47f461c1b9523d853e0be4162523b8c2e234a91cc7232345465e2c285270aee465a8aac4c322a920de4718836a46f13041ce84cea46b00ec058482991de20a2919c8d30ea547062c091c0a463471c468522f8786220e477888309f548b639c873d0b891fd63fa91f0a457473c1ba51538986454a8e6c54d237d46d6261810f0a6a137a3fac7f5067646d2422c8471089227e44f833b239921d64628874a45301e40a652038b16480a913c30b02bd48963c991c90b2d164e29284a70b25488e263856ea44312a403c87bca43f3974012521d89ea0fb290dc10d02c548663b891bea42f13dc0a4521580f20522909c39d1f39480e3b892032211484629284a90b29478e41e884311de22843fa889f23c6067a8ddd1bb023e228c0cf87ff908e1ffa907c2d31057235c415520d8296482e44d920991ae1fc2903c65d21fd481639a87310b89466e477919aa40705a48df5201821200928c6d18d033d47368e68370a3ff238c470878ca3fb20f442188ef11421fd444f819f0a86165a8dbd1b7237d461e8c388eca3f71a5423f51d9a3b21fd28fcc77b0ef217128fbc4c70ef21c023fec7fd239a0dca8fac4c30afe137a8f9c4c309bd136e1d584daa3e3049c8d451ef8bba) (ReplayFast.packedGroup 6 0x160c0c954578c621bcaa2ac77727f9514e7b48f6d063a3d4aa28c7f723e1513e282851508094f469e89108a89b1cb491252d18ae64b429d2d3a507494ace0bd92b2a8971d4c470878ea89305cc0c954478fa622caa22c47d09754b2609b92c8a45f161c91752018e1a4802a21c65d0eea1e32900d201099d4fa69f4819ca59f15e41ce92cea88305c4890c12722424422993c3c3264d50fe3939330a87b199c3c65437a86e50fca1e9029048a39aaa1fc225047608e4738543d845a08bc7425437a86e3f3c72b82331f7d50dea1b8e55047e3f0aa1dc225047a08e48245439845a08c483d54378452089c72d5035a0fe3a441199034a857149ca1554358096232aa19c72d14654c9e03c9326a86315042cb542f8f2e50b68e48594a85714842978a76a85315e4269541fa83e1202a13c57309a55096a1194210a4e14bc2958a5ca8471474291851f14b9508653d85291801507e13d847ea83b219c21b541b845a08e481b54198e5a4ff69fe8594a82f483488154158242052aa09c39d09a15046947917ca5331dc494c8792a81f1c8c3938b20a81b1d4c8c78594a8171c8c3938a34a8131c8c3938b26a80f02ac75154058a5e2214904875509f2052aa01c5430a824472998c5210e1a15ec998523b824248ea907c72d241e23caa00c3cb0966101a9ffc4ad0b310ec609388cf06e1045e1d8811722f54f86316830d27ae1d942898717080e4f841ff430186021cdc9eb53fd91da225a9fdd1d927a94fe63868752a7ef14dc31683fea7eb003404553f385124aaa9f8c09d00494fbe0638486a7db0a249d353eb8c9200129f4d30d08e94f9e97f8896a7cb1a649f1c4b109054f8602088caa7bf0e642b753dd8bda1c729edd2a5231e442a9ecc39b08b94f5e3d6919ea7ab15cc2ca53d38d2a11fa9e8d1d922154d669ac91f0a79f18a43b251638e1a458a9e6c2c505920a840e593b500494f2e8fc87a4a793442c0b88897229a4422416c82d105646448e6c8f323994f1e0b8877723ad4f160ec820aa7870734105462b8c4618ac2e253c18bca4efe32185c4a77b463c88952698f5249a29ddc88b109e0e929dcc00d27694ede3f9814ca76b160c0569156a7671dc439187870e9e1aac3cc534381764d0c23953b18c661daa9d7c0df033a02940b58196a75b02ec06f53ab817606729d4c5830add4e9e44d9209112e20a4090814b029a03cc03682c504220a440e782d49c3b105c2c1845d08b6061470e53a590a220229d1d089099a3c9a34fc62f0ec91a6e34f869b0b894e862f383baa72f1e9433c939708e94e7e04483baa73b049c950539b91be1e1a971c0bb25c54b3e26792cf08714e663ba883aa72f21dc3ff81a0a72b1cb442a88f2a6934d240ce5393a26e00949c8c0ad03214e3e8f48596a71b0c3c0af538b81763b329c4c8850ea54e1e9978196a70b144c2035383879611fa9c0c549086d4dfe442885b25354c6e32e931b08614df68f48598a6f701f4097934ea6f3011c1dc53778a2e058a9bac0af00494dce2b58460a6e3011c9b7c5eb07794db605d81a0a6d714ec31783190ed54da62b9851d09360e7496652738c5e49ca968d2d109a54d9e1de85e708c14d9605f80c300494d8e05993618962105496a535f8b0644dc0c9531387864c4a891c4b122454d763d387330ed54d6e0ed806aa6b347642ca53578e661e929aac5010a2a05929a9c6290b894d4620a8486a69f14ec18c8164a69b17bc465514985824524164534b90ea22729a4c4f708e14ce60869338a68f19fc9a2c47508e613dc9a1c54b03394d061e584baa67f471c4378771267b19fc3cc84f508e94cee3218670a6730c4c0af533780c2082a99ac8ad111a1a0a999c4c30ade13740c8804708864c02998d20109a54cbe02383baa65b133c995d28f0f0d4ca689d8212a64f047c05d8149264b48249795323812602c2990c3c301764bcc42d83eca63f216c1f5521787de0fb42669216905f02d405c882ea63b10dc98dc5490f0d0af615e8192a5e314b438184e307360fbc97883eaa63313dc0a6531780ba022a98ac11f262702ec46d531191e6048442a530f8f4a19e40d18473261b21d43fd51e580ca4792985c45101614c2627c8752a60f144c3b5473b808200ec22f42a38e760a8c38053058a921e62981c54d0f254c0672e80b0a5ff45348e391cda39a442297ec41b0d1611fa97dc77125f31c8c3cc52f7866a15ba918d1bf2462444a97ac03d01154aee2d9871c826b04d495d52e7815a4b9a979c7f910e6236a8b1d2e522c6444a96cd2d9237d4bc627b874902994bbe3bb92ed8e461e4a940c703250149be174926ea5d702b401252e9873a4b4a973c41908b94b9609082e902994b8e1e18470a5c3184444488aea5bf01041dc521d8c1a487296ec5e50cdd4b6e20b856e91bb04ec46e52d991ee46440d152d7912e165a96ac69909054b4e2b9870d2216186630c84cea5a3185c44c8596a59f21ac43f52cd89a2185c44c8594a597046438e52c982660092963c723258b1dc43c952c38a52166a960c5370c6647f420252bf80da0faa95ec6070ed14aee15080f0a57317ac1dd5233882a11fa8cec5230e1a15ec269919d0c2e13e491952b78a9611c295ac5730e1a165430c84d2a56704cc07852b189c645ac1644321864220ea2e3c5c700060b0a957c3dd11054ab62f083baa537))) (q (ReplayFast.packedGroup 6 0x557c4f1894f23962792564d5610cf255241bf82a12a7e15842af833729d255fc0498c6d04fa11a40e7829106fe5584a8e836b0b1a143c2c784ff0f621da438195811592536c58a9583867e46ca564c58d0b222b242548ab2ab0316342c78bf909522efaabfc2a10abe158419b82a5052207141bf956129d2557c2c685910036032433c858d0b1e1644636827d08d2073c4a789eb1256536e39694daaa930dfcab0951d06d65522abec36b06fe5584a85951caac30dfc14582572ac155eeabd8cfb046235c2abdc22d048e342264bcca1195208e464b437f861e0c441b5858f0b2206d41bf514b8372452aabcc50d0a224d6aabbc5610a220a940785575a2be06daab9c5610abe551aab8cd2904723592ab7cd3d19c208e46be556d836a064aab2c8cf06e90a861b5858f0b220da415082f9036a5592ab5cd7d2ad334f41138d14aacf070c11185bb004955962c8858f06d60da415082fb06fd54d61128cd285430dac150953505165584a858cc4aac732a464e822d192d55861b585110b2213fca8d81b502ca07e4aabd50b2aad54d615085110a1e16442c7836b06d2076417084ff2a3a545ca8d81b502ca54d413e95332aa253d2150c5910b1e0dac1b485110a1e076417082a1038a54fc04b82570446545c2dd955faa7e0dac288859109fe546c0da81650076524aaaecd711a4208f46694d4b9a5235941b68d4aaab71b1ca85555983120b22aabcd7d1a2a08b467055558ac215440c955539afa345411a8d9aaaa30ad4a885541aa8206daa87d50f1a7931b66368c7106da31aa620d5511896314411c8c40aaa35544666823f19a5554611d82451a41553e2c8954d861e06d2aa5d51b02c955262c787b12a8b18bc3d9553faa8a54faa88c50f0b1e13fca88554784ae0cdaa87c50f0b1e14442c8950ea8b7516c0db554586d6547aaa1c7e10fa155063e98806aa7f15842a88194aa7b143c2c784ff0f621ecc3728768aa77163c37487b2aa73163c36f87b2aa6f10343b894c0aa2b163c2c88969136e268c4919515133554d6a75951eaa671b34a8555318b1e54be4a489b71336472c4d1552d8b1e1ec469e552b80c2017413e551daa3a35f2a94c0bb18c50dfe3d88cc486fb0df41bf8cc4aa4f11a488d539d8e5a4e72a92c55109fe0acc15a91f28643457ca80431f863e0c82a91c52516ed54862bb93c6aa3f15842a8951b032d54766ad836d1a79546e2c89519821a06d2a8bcca919420db46524d538a4a4f9a69acd751a6a0db46a955158ae64f1aa89c05329f154463b487b0aa1f0da412e82e0aa1b014c0eb550b8b1e1ecaa75c58d0b2253aa3f3c80b0fcd54262c68451096d541e35995058be6184aa81c32906d1540602b94f8a9ff018401254fd80ae0752a7dc5fd0b1a163c32186c50d4d53e62fc81d4a9ef024c06454f585ee4f12a79c05729e317dc0ea54ef8572065aa76c5610aa2065aa75c09329b953a62b0855f29d14f5628e93d4a9d30a7c19b54e7892e166aa72d1d90345538e0ea94e18c26537e4478814a9bb017406454db824e20b416c54d98a761daaa6bc2c309b20b02a6ac5e90ce9534e1fd916aa9a306cc0c754cf8786124423854cd8a2e09dc3d246918d220f4423f43b38afe1054258866b0766116aa65c679090d0ff61fe85e100820ef2a64c48f27594b3e28f92cea98f14942488594a98b14942cd54c389ce13dc2ca91d9033d4dfe295860d26fd530624a867f29821e6427484f50b2a4d2c23754c191ea23dc43a91e908de139c2ca54bf9d0a3f3c124907aa97b18a43b454bb8dee0a5aa5cc0410bc20ff41dd54b78c9217a43384fad9f623ddc35c8faca96b043c26e54b38d9619c2a3ec52728fa166aa58c8c3113951f6a3e889ca95f52bc8408fdd048a3a4aa57d4af1fde08ec75454af847208fc73354ada95a411c7f3822520f152b6a56822704723f1aa56cfd5045a40baa4dd49b1f9a39fc122904ea937526c119822d1ccd526ea4d8feea95752ac7f2822f1d3d52ae119822d1cbd52a68228e75048a3f12a53c2c901da0aaaa4ad4a7292a39c41188e5aa92b08dca4a54a79d463fa41179048a94b529411982451f91529673c822d1cc5528e11b90c4a943280c30689c6a93f114425d549d8fba228a9fdc51d27f5526e754822f209d5266725822d1c91525e7f28e9f047641daa4ac2491f85524e03e8024a8671e44a05943294d7128c2568a6aa923149c2cb548f88e6523629f8594a80318c4a00548b8aea1652a44c57509421652a43c0d11da9521629484a900f2166c90592e4a907012402684dca90316048f5547f8cce3ed2a01c1270e4e149ca0193e7a7ce165a954c179032d4a0601592850346151c0b7816d00a2215407f8391255148ee4429209250145de29884db22ee1c0c079923a85ab06e40de82d4a8fb230c35f541da83a2262a3dc581248951e630e86930de551de3fd88750ff2162c05d83c310aa151423854758a5e052aa39c17903294a062979281222551c62a4846ea5034a040a5523b8e4e48eaa37c80b0fbd51b63188406a8d707743025469897a519425d5467883a0092a32c53122ed518e2988406a8c3010c02384dca30b17741064199844645448c2418f831e15640cc440f8eea1e2a1e4c78701564e0202ac545081a103c441888b00aa0f22a2fc5290b2d51760db861328b7223c404545982e6) (q (ReplayFast.packedGroup 6 0xf0c23744f1a29a162c3ba91a902e213c441d5199835e4662a6dc2c905821bf438e54c1872a52d62c0811909b952ae26283970a761ccc28c54a98eee5302a50c33b2885527e82d908d044e4312a0ec5290a4627c29fdc0a5031d4fde333865f13b543d631a8d9321e94ed608691d4a6af23c48d58786a6a7160468150fb8e1a43ea995c39d0cce3ab2967c3170e661ea4a6c52b5872a340a934c7830add496e28f852b13ed32763868c9ca32b0c5c29d9268a31704340c750e7a1ca422c35790e69b431c8ca2a4d9d8ada064a6c9d4a1140135e62b993fc9abf0e541cb85390809356ea5594a89a9705c469cc7931a6b13e40cf4d25851e0e2a68cc1c7292a091ca52432f865e15ba68ac49f259d344629c8395072e18c488a4d0d8b1e13141cb8ccd8e7e3332684cd09091a126c4de4d0993a212444dc4d038a6a52d267fc575091a1034a0e93d499cf0e641cb93d299bb0e541cb93f699b7160426e4cd38a661372667c53b098a0e5c39b8ccd82621462664c31723b532fe9fd819e997b27844e7839d13f53296175947499471e9c9ab4c9d8af64cac2694c998966465226cc4d90779322631093528c9717f432585c48f1f0a1464247898f1215043c74c858cbe1afa640c527256931b692d81a298d715042a691ba98cb0ef422d437d84120df46208297077e15462a88c6519f608e46644c65844e54d22a8cd21199a08b467943bf86862092005c00b05bf00540584297aaba0a5c11c82471a610a5e666824119b508261be829718820b7c104437f808e179c1df42df86fa0a5c620837f1a423334116824719e60b7c698437f86fa0a5c620837f19a6089c1208cc905be336a1bfc37d052e310411c82252aba33ec16fc355104908261be8297192e32741be82a1052e0b7c1bf808904120084006801519460a440e2858d2a364ed425b8c3d190a322464c8bab0aa232045c2849f16f11546317820b039e536a1bfc51109fe552c0b342df8b2232f2104c37d05420a5c6528ca306520a940e28c9d0ac214442c8855109fe3194109820903b609dc1bf82df004a010c0b2956c85bf16342c7899705be26da632c1c5052e0a841be858d0b2200eca758cbf004a265c4d189232a52125c05d81b518da31ac63280892a1250ea65fc29706fa164403e8cbd836a325a652c58f0b220da216fc67f135618bc16f4ca3993a0a5c160829706fa546c64b4c9d852e0df4aa78c96993316345788af5091a2bba644c58d0b222a9c555848d154932162c6858f17462e542468b8a9903500c5c9848d171130f6ab88cd685bf163c2c88ca4852f164414b954d052e072c0e681bf05420df428784ff193253b46518c3d056a549416f94e92aee32746408d2119f608ac6b883bf191232f2640c1bf0a1e13fc6428cf31a2232041208d09077e32fc67f4c85837e143c27f8227046a321469c8d31077e349465fc4cd197b266c66e80250ed2024c0f594fb04f90b7e6518c3d2a4a0ad414b8c9929da072c0e681bf05420df42b0855f0a1e163c2c884ff06d2327416f813505465454012809304fa32bc66787672a661da2657c6930d1a1712651c297193253b40e585610b1e164404b8ca306d2327409a9566994b26dc4d189231292500c4d74ca3852e3264a7681cb037e55dc150855109fe025c64e8025072a13741aa9530993b14442c884ff036a01f40b24c99aa360a5a63dc1d905c130f62af8561066e143c2c785110b22339c1708368852f07341be8ca1195230f41138241193a32e4324882523160c6c63d8ca52aaa0acc15f8ca3197e09a4138826f0dee326465e8c63052e456ca804c7b995e0a842a884ff05ee0c4415c82bb18f6137465f84cd19b9339e2b0855f0b1e164419b81d906d132266448d79099a357a66ec58f0b222e745cb8aa915e6500c5cd4c3d994232a411f8c3c999f163c3da952d1a2a089c6be4c6d99ae31a6681822d1ac90df612b828905160df4aab4ac99a2a08b46be437f9aea34341168cdc86fb2b24145828904ca163c0fd8c6d0f6a36742c7828905162b240fd8c6d0f6a31a412b837d04fe0a842c685610abe0dfc6c987491b420ad419b950e98db143c27f950b0ed531a656482890516542c6ad4ac98512095caa781f72ac50dfe5d2867f17250df61be825704c60dfc150858f0b1a2e542c88ab12a3e54a21bfc26305420dfc634858f0b1a2e545d1828b06fe125c6388c75046a31dc2c6949e8abb01b4073437f8b1a163c2c88ab101762e52150c37f0aba3314a8b82a106d655cca9e82b72aa91576aa8955f003655f41bf95612a3a0a84a9f80a506d61634288859109fe06d4a8d80c902ca31b403680890aba352caa486dd0dc6544456482c103d20d5405d891d0502347468c82cd19cd2b261bf956105420ca415a955d2af6333c1b68ccc8abb0dac2c881b509fe14441bf951b02ca0224a9f95512abe004c05883952ac254742ae855109122b2422d955b1a6955461bf95612a3a0a84a9f836b0b1a15842af85110b2213fc04b8337036a546c0568165011212dc6a58ac91a6a09dca9995510415557e150958106fe0daca8d95772abd56062b0855f2aff07140e18336aa9316344de89e50502039ca4e94c4959319e4abe837f2ac20a84a9f858d0aa213fc24495490dde2b240e180970c920d54134826f041631b42f4918b08d20624ac0957709ba) (ReplayFast.packedGroup 6 0x4e5e9cb8ba7299a57363b885270aea165c44c95afa35656fa9cbc539026226ac4d3858f0e7e0d6459c81712b5e130c9a9951d0f764a542f583c1079a2e448fc848d01764e5aad7c359167256bc5cc4bd993fa27fca6687450f6e2e7c2938575155a1c9cae68b7b17b2126c5d395d18ee24ff2a66c70d2ba214d45cc4bd98a4e15d45bd849b0b2a226c4428897229a1c9c21186190ea61d3c5cc82e30c0e4d4caaa916b0106083c44994cd23e22f62ae6c9ff13fa2e7c55685392ba25734a018ba6aba31c0c386951d173157364ff874513fa1edc5cf8575155a108cae684c30b0204342c785390e4e2e7c2938597112e226c8a6888523e21d4c3a78b3905c6181c0bc877d221e02249aa84070ade1e9423b84baab9b049c2ba8b99098214e439385270b0a165c969889711360e6c441888507821d3c940c607222927fe4fe89ff14a54996298923a93ff27f45568b9f2206226c44b914d13fe2bdc8e392c7174e0d648f38b3893ff482408f85270b0a269439382e908264f6c940926493fb27f44ff95cd15a1489e0d9810d244d57362938939126e06cc2be8423021a0c2ca68815f0076572c566870d0c32558c55c5213963a186458149ff8366108c3a2810d29a227fc943921b0a720d049bc834d0f5e12fc9098bff1792127c1ce90de93ff0434a6881b30616057c01d857d08461d141a887af071609fcae68a0113fe2c8c60595cb24322ffc47885210e1a185c267839d2a3e2f22ae6c10d02be01b4052857d0a4e165c423c8a30946211aae5c10d2b9556ae8d586170afa148438684cf2b561d5a30cc49b073a18642ca55cb8a6a54f48e0952d226d27f64fe8a212b962a5456895cd15b21c8c2979224ab9b14bc2be85972b9a2262ae7c5812b5957368d58359153e1dd417a857d084657345668581023256b438195beab9b46ac2be870d2b7d572e5688a210afa108c297859727b6226c56688850b02046488987032b230c24ad649fdab2229fc4fe811f069a302c39192a106822d9aae3c483090e0f2c25f49fd94fe2c8c1748727023e14bc4fe858b2b8e302c3b89219224248c447988f70e1a48248c8928108255726079811926622ffaae3cb2305d21c9c08f852f2b8e0d1c5b391f10ff22214415875305a61c0c14883090589571e0798119233a2ffaae2d1c7258d570e03c92f0ab83199c3c455b9867a3e52ac8d5910a4e15f42cb88971132471c30b95b901e60464926834d258e301aadec7032b4156be2be85270b2e1304969870d2b5d56e617a84232b7a56e2adfc6670f0d56f62c095ad2b771c0cada55adab5a47caadcc57d2b4e0d34603834111762d82adbc70d2b5156d62be85272b67165cad8d5a9113156be44c91ab112e162c2be81710eea20ecad5c4270f0d56a625195a0ab2315f4293859711364824251959101e604646408a79163a0ba49325591861215f42938597112e4534ad495ab2b2228c41a391f1148556ae2c085270b2e226c4428423023e56ac174911324761c0cad6c531256156ae2938597112e471c8a695ab2b3e2caaad5c34723ce2b9aad4c57d0a4e165c44d88852b4e29e458e872705d2444c937870327db181c9f655a7894656962be85270b2e2264ad1c70d2b4346ac433857d0cce0f22acfc7232b2556768b584e2a917128ca45559b837e0b02909c5752b364f1c5e89213180d566e5b08b452427126c90955998e064fce29a951c85fb0bf49f95597823e03cc0a293aeab2b02ac06f559398d61e4aac8ca7f150e500c518558fa4ca482ca2f558d85060dd2ac5c11f2541557e9bc955f077156269298788a28f23b42759146ab0f103405d819d261a11c2890c121029644843f6854d238e46faac2c339231143b60b892409e6743b479984cd21b54e062a0938091db1c8c1ba9241107a15344765581a5da1534942557da30e4bba3ecc0e30fb255ee8a691c70342153497654ed82e20ce4a76557791c21e1aab9c61d0c4e47e2ab8cfd7284240c2ab6c7270e462beaab1c10d2a3d55866978d8d0d663652aafc115031d3b9e77d8edb045a3b9aaaec397098a1462aadd1e30425555eaab90970db24272aabc6e30dba424aaaad3530a6a4ae4a8e555198064bbc5af4e91854a553a721ce91099a390aaa7c12b01e1553683a8fd1048e421a9bbc50326ed552e097806aaa9307140e082e0aa7f41d483f84cd1e4554f608693530b0214d4a8e85eb077651840c7553582ea071415585bf226d1d5e260857910c51d463a884e90ead54ce34c9382a73305c49cc4c9d8a423272a98c2c905821bf4155512f818244ba48dc91b123a0092a96c12f00fe0582a92c1792385547e044938caa3b043c8a951a38676468aa8dc58102f2545608c8192aa230ce4141836ea3471c8c2bc870d2345543e2be839d24014a3e2be870d073a477494784ceaa1715e4a0954438afa510a974c52525d14b6609392d891af1e9c46b52898a4a4a22a1cc64929a950861129438a5cb50aca1052d38a3a4b4a937c52f24dd104e29792e487270e4c20947eb87261faa3e5c3910f9552ae2c794aa89b317ac26c52e78b064b9a453c58f114d4b3628e8573259954261538738a8e319fca388794a9f71dc48eb4839864a20e441b919111e2352aa76c7fd0341519e242848307a6519aa75c173035e064a2c9c593094e227446186c28f77130c3dd54e98922)))) (q (q (ReplayFast.packedGroup 6 0x149c0799103113648240a488990c2e219c2ba924d06820464251807924262bfa18fc52701e6440c44c8617112e45342ba924d063e0464331d1e715c50c7e8818897238e567c88188990c2e149c2ba80f3249a225c8a68119069a5732149c055052628bcaf0831f0682290218fc58b02e21ddc97688f1023257b2149c05505260d1c02a8119052603cc18f866306822c6a331c7710937199c64e431f86822c9a149c351023203cc2be852f052622fc3ba81710b16300cad587f723cd0a4e5b58b5f258e21ec926405593fa126caee9591143e0154149834715a90a4e3b8842305260c24ae742938afa569c8894055953a0c2417487270afa14bcafc8ad50f561dd40908933125e108c8598d552be6573c6ac88e522261e1c46888d90cc620a444187f305a60b5c2fd8293063e053403c8054abf30484afc9278ab23577424d83432b2157e647983092be557de2c0959da2aa5672afac5e50e3947363fc91ccabe70ba439388851056444c16995f18e060a4416255efa09e40dc11c8fccab235644520939d06a22a0aaf6d5ab14ed579e1e98486ab23108caf3835116d61dc491887030e1a2d7c2c09590abcf0d449ce812705d214bc2be87270846199c19e8da12896237c381870d1052300c169858122aa138c148916b058d0de61bc8f9aabbb126caee8a9306822a742be8775069a579c56a55cf8e061c34ae78acaabbb126caee8a2f06822904af095eb8eea15f4af3d5e7258d577e8d595deabc30d3454155dd89360d24aee55bd8ee256f496355dd86862b9445f8351164d46862be91a0abb346ac6d055b1a08208d485b55af8ea6569ead788d2a5af15f46d052b1a25e1214932c0c50049288e2c092648937288c4fe92d72b62149cad38a190aea126c2ca83091132108cad087030e1a28742c092b0abaf16ac15551a1a3423682adac8990a92219c21955b186a2569c09385270aea108c2518595112e453443791c72b6a05e4ad892190e061c345318a7d2626160495884e328f629d40cb838707064cbc34c85e70bc21bb2ae2c58109c54b5e51189fd25ae569c29385750946165444c95a10e061c348aa8a1c8f971304a1484cf110603ac1d0805b0bf603e43f087caab7b56bc47855b5a29a4f9cadd5359947e128c9ac52d7ab6a569c293857506a24b5c8a691c7243256ee8f88a46ab6b569c29385752b6a1c0c386915527ce0d1c53e55a7a206226c442926f2226149c39382e90c0e1c0c1468309274d485e90b8212ab4b01e456e5593ab8a237aa99c5752b4a22ec51f51018c620bf2567d1e715b9288e4fe8a23159e440429385750946165444c84230b020bd4ade92b0a20344049cbc723266f149c9125217a66e022a880c5270aea128c2ca889b2412216c44c858106a22c1c51a8079272d36863ba95de826b05d409a4acf944656ec8aa4a23aa6636845118ab51522149c2ba849b0b2a22648d5834115360d34af08ace944754cc6d095a522020d3455e92171445440629385752bb22a326d0d5332b4e575c6d087230a4e15d42cb93c7112e28fc8e395929b43149c2ba834115fe128c4a88953145a01e42ca811f2202225c44c889b05c64534437886710b64c4c58986991b421c0c3a482c9058a0fb40e582a5078244bca6680250816031424355d78a4e15d42cb8897229a57741a0834d2bad57761a88b20a42f01e490b5533abba54caaf4d2c70ee2579e8d095deabcb0cf48cb55ddab4e0d041a685750a4e165c44c91ab2bba2b3c54d95e18eee577e19e943cabbb15d42938597112e471c8a695d70e464f1cac98a3eabaf29f4ae6d1e716c956ce04b95b2ab93432482e823521dd56fe38695beab4b1c34ae65533894615d429385971132219cad29213a426533633380ab086d484e205840d17fe2c4a6d0c5750a4e165cad0889897ff12cca9949fd93fa2ffc9098b9f021a15d42518da115ee1c9c2938595113622140d794cd0ea60b8c8cc95630a6a2dec30c8b989b430d5c6d05213821a108c0d7812d2282489ca68803b26452ffe4fe8bff14a62e7c9098b7b00f2485c5cc81192b9136866d08b38ab9315d45bd85270936165444d920910b6226403c9217173216049cbd2f12b41485e29385750936165444d920910b618641ce921707d61d2427b9100a42727f45ff8b9f0aea149c2cb88990c2e484c0798119249a2e62909c9fd17fe2e7c2939397173245543819212ab6701140584da18a4e0d946d08ba6a72f27f45ff870d2b6a2e7a909c5752b652ffe1a59397242629fc5918bc90a5e0ba45ff834b16461c9cae44bff86962c8c39381b102e6543caee8bfea427575caef921302325782aebd5df2426575aaf1c7231655577e90995df036205cc0c985812bc329e4a428bc2abbf06c41a58173163a57762c08192a427149c2ba92132bb31c3430c52138696484c9ed8a5ea427132c29385750e1a484a9cbd39714fe57645ff95db82321604a24c1b1289157661a58b230af21c3488988d323560d4c60595bf8ee256fa9cbd5a7272e575c0798527023229e4a0bc2e90242505aaebc34b02322c729cbd5a72b6a1c0c1a5915514f22c7417481b10e8a0c247c683530f5d4d06202934108052f660ce89ff8166121a4fec9ff13fa2e7c2938575155a108c3a287b7299a2f6457b8131272e2dec30c8b992bab160429a810f2aaa44ecae9c30302c9) (q (ReplayFast.packedGroup 6 0x8541b18a2f0e4e0b9c09382d72a220dbc0ce81cf14fe09fc05996218d2e09f2af5c217148257ac541561fa3564b5ab0ec40d0ead456e1758885241220ac9379113194a45c416982d70dee03ac14e915b2295580608c944a842f085c1759600ac1b155cb06561b85ee42cab0cc2c90bca536ab0bc70d0f15580608f95df867e0dc48c6883f0a86585aad7c83f0a9a47fa10bc055042e0ba457a95df053e0d645d184232c3215f4ade52318ad6065a10bc11f00aa108cad78af50e4e085c59b835d17461dc4b00923105225862a25c71b22a5085e393857d00aa26844ce811f0a5e05c43ba833d0cce3684a2588df11ca1c2c382914d105220d4442819d05ae0c9c93785f7042e22ac40a914eab5f01542be852f0846577c14f835917461c8c3b895af2c331c0c3868b97023257dc16355df80aa15f459b877523ce577c3fb56178a9a199c8ff56158f8e204a1eac3d50c0956068a691c72b01583e0bb856e8a9f21d42a74d9d8aae3672b06c56d032d575e2b18486a73716d42df87432ab949a62df85bb073249a28e0c5ad0b6a18d202ac42300aa06cc185810d27360e2ca6892272c1e47041b587452c2a27f4b0b960d03f20d1c1a695d6ac2f1c0c0fc82c8ac1b19742be810d29a206cc05293571806558cb06561580aa4e6c0d9830b1a49584e24386d3090158462a48432a7371d149cd83510f5d583e01d801d0161575ea6d95d705814e6e1a1939aac1b15f49ab8d15179957a62be95bd18054e6e3d5857d23824e6c3868c032bd22d7a9cdc055021a5344913803b23824e6ab05c12b004954b62c581710eea56aa9cdc4230162199c2be858b26ae300c5b584c10a4205c43ba939b2b560d242069409164e2fe40938699225e0f0442951c180aa06cc087947b0b024ad429a935308464704211960b00a9470608b952d23820c2c94395cb2a6a06fca6b560b836654f2aadc3fb07f2556ab04c3b9076e45ac02085e10425581e03c8dd2ac0b0f4c012560380861fcab00c82d05a557fe0ba82aa9ba305146e854a7a94e0b0aafec5a90b561e0aaf6c047032d4e1e2c084e322aa484c9c355b98b0256b608c95aca80f434c84d8239200535661fd913b07752a460c3856e943b0f3c3dd44398c92088a21ac4350a7e10e202ad4071ab257b43868a77143a015432e86a9084619cc548818901560a1475f83891d192a46184834115222c6aa03d5ed1ab21c345af8a1d00aa197421195f92b72062419e9406ab73108c02a8d590e1a57b4afc8b5f0cba56e2afdc38b069a1eba956c3f9255957e63548672abe714849264fb385d22c826acca1d1f660624af680550cba3564af990ff1d7a434c1c4823f213535660c4865d0d52108c3a28d59057e0e0486a8ebf048a4012af9c0550d52564e21186729f67015432e86a908463eccaf6830900aa197435484230e8a3564af983472b2557ce3a287af1f6957b608c8a1cabc700e42ed83a72bc3213c40381b6a90f374ca438f7a80ab0dac0cd8054abbb1bec3c155d9879e020420255cf817611c2ae6c83506494d5e3b893569f134e647c455a78b5216e438e54178e4e578a9cccf0b028a373a6aac1db042128761848d5506d6066c149865d143a108c9cc9417059219cc87f90b70e9207ec87b54178ce60a1484e4d5586121d146aa8423143a3564381836b03360a4c32e857d273242dc1a19416a7330e0418493989f6719cc7d9539986d6066c149865d143a108c9cc8a1d0e8a1ebc1a38423143a35541b5819b05261974ad386731f661c34adc8b5eab4f1d1450e87af06d6066c1498d55068e1d142118d590e06564aacfc03b0fe5564e32e857d282e3e22ac8c5eb008e232a6accd592be954ce08f93aaa8eb08e48024d5586123552a20c581057656726aacd5506d6066c1498581143a108cad687030ce60d0c32e90b70afa505ea0b834d28821dd43c388df229a479c8f88a2ea88329041748ae4a7371dd4212939aa82f505c2a681710f0e564c5b55417a82e237c3c387750ee22daaa0bd14d238e4a149638a82a73319cc7da5357a6ae4b1a9acc4ff0add35561848745143a1ebc1c08d54a42717942f384e29ab316ac2dc866c9aab108c2c095ad0e2a064c0bb8175031e51ec058804505820d341554c9d867a2902548c2e91f1128761b5819b0d520152499c3091a4910962c59398863f14842958bc080ab01541498425063d126e1e78406884b03cc212849b0a4e03cca0b4425884a03cc24dc4a31902046450e442581e6126c1a081190849126e07981190936327454d449b8aea440caec8898884b3274548431f943e0c7c174872701e64cc408c8aca863f2a4c079842506b22b543b8831e884b03cc54e8775063f046424d8aca85270154149831f01e610944998119068e500c64e8a7c926703cc2128527023224cc64ec4a3190124ce2ba9358884b049c88182e9241651d218fc29300aa03cc2be831f084a0d1c541921911e2185c08c8887a856493453b44258b1629040b88775023229dcad59450863f049c39380f305d24cc418f811928ea48248e6834718050c7e39380f305d24cc4297811928822d7a149c05513fa0a4c212831f01e6128c6408119145910964fe805505260d0421247f3812e02c2212c31f01e604641a695330a4e15d42c58a4714fa05c43ba84c11902493464e842510fa221a18fc31f023e) (ReplayFast.packedGroup 6 0x1d2c18f84330e921f2c24f87d916be55444f689ef223e4a841f4810d11e602e405a84f70246175c1cf885b07da1f1c14c81d901a2201c40987df036e074407d8f191e1e07ec78a47d9824a108c10b827502620b8c3a5870d08650fa639192ef254223cc27b83e88f97108c10b827502620494171874b014e01545a191a317811d2e087913a8867029c02a8275042e04fc18f836f074213c45af43a1893e1c8c2bc839d099e21e443f89ff229a471cabd885d01961e4c1f5854d09ee067a1b7c31f0e4627045a189c517824bbc88f92a10af223c405c80b50246185c267942907420dba092c05504ea029c10b84330e064fcc17c874b024a59445af4125814e049413a8055042e1c0c9f98423073a0a04abe8b6705165824837474baca22d0a219c72300aa09d410b84232c9e2d0c29587532cbe234c5af86172c61015613a80a7042e10cc5e680550f961c0c9f9874a8f972c9c17394090a56451a02ac27508662f34053821700aa108c3a287cb0fb20b8cb2f810d053e300c160839d22d61ec4ae947d9ab12029a219c17904ea029c10b813f08460d5421982e712aa2564580852b13421f624ffc87910fe471c43596110f2510ce1aa80a70e4605e413a8217027e27fc38193f3086527fe39182170846268418f875311a2234c44291c70c2e47343c98b1b1602150491b49a1a6a655542c0810f2bd923b6140957d11da049c572499d811250023fcd0ed09f2451213ac2170a72029c09f83f3281209d4381951d08661d2e3868c02886710cc173874b12aa25643ecc7d9163510ce2be8771258e1c348dc88f111f22c6c3c28867108a480c96c83750a96033406a843684eb029c1f98275164e1076173958884eb029c1f982170a7209d4173857d26ae592c044913328022c5213ac0a707e61d1402a87b1042e1074275852111da09fcaf4935301120c3c70680d101ba3bcc85a827507f2084220ed4090a7210cc3a98089280210723e5c7030f77043491e43f387e6085a34dc0bb081a5932219d4090ea64514442828716464734605441d91a2453420e8b2717f2049c05d81a2883b221446891cd2af602ec58a40a985ae0b4c05d87ca814f01540538b3706ba1eea053c055042e029c2198af50f7602a45cb952d28a102a62c7810d0a72268c4cf84c30b02547408b944b01522cdc0bc877d25523a442b78e5d004a04bc03f8a1d227248b41588653066d02a629c951d0e2a1c0c086944b022e130c2c781270afa268c4cf81710eea47c4ac387f70ff62e3c8d5887507961a6c3c3865d173e229c259841b083a121491691e52c1602a23ddc05508662bd42be8ba3243223c48d587bb2b7e2e5a3ddc0551746085c05385390afa547438195bc8867085c05383f3821a596a1eec10d07e64d4a054c4c30f764a541e080a9171d029e02a857d1342267410b813f0b16108c5bc852b093e0434b308af50e4e049c3fc8b9709820e7438680a7099e4a6c5c7887910fe18348a691c711061f6c4358b9f24320f041ee8ba30d2a4e2459b84330aaa121c059959488674aa405293af13fe10ca9c4d14d024e05c4212819d13ff102c4ff47f995ea1c9c0868b790a564d4c2c085352a3a55548b587030e2a003ca3092a9166e47c4b3187f905c64e22b31c31b0556535a89dc5810a6a555489d8164acc3015410b8b790a5615f4211965f172e0e7438684cf10f221f48e388e525ae2cdc1ac92c71745597e2c08535021e555489d92e287e7163c098873f05f21eec1f99138a53714ac94d565da8262b92b2dc13101120c0c89c565991e2595e8d5943d8afa0cfca1e55d3867e4302a09c57d23b94a3e295928f18054b8e09895d2a28f0a048a24125850e18348a340a9881a02ecb1f40a78af21484260848f081a162c1e1839d25c621c443988670c2e215421994130246049405480a706dd595614286c2aca7181c381874eaca30ce4921564f8e464bbc95088f309d64e22b26c1a3261a58fa94dc4cf10fe185c42e88d3253545168a28752ac9702ec20692c711ea23dc43a91912c7e13dc0d15647867647749298370ab57194c2105131891e44c242fc4090add1f66386857d0b161c8c3b8935724724b1c47888f30c2e56ac44295f3099e05b40b78753006e03e4217842906da1f7c3ec80b9053113c62be84f123b90fa642d83e889e3591c19d8171093e15f446f88e911d64534278885f108a46a40d0842706e613dc06883eaac93199cb23c775067615f43c688eb2c8b2114b21c28106e5590605d80e2ac7f123c23852e3893e1034971558985025622b1ecd771a6e09046cb563b8e1a2c82ac4c33f0cce56241bb4823872e208ab1cd1ab0f1158de14080e6ab830cfcae0531d90ce46ac98e56358912568ab19c3c3262958c62bc9236a5630f2c958562f8166038ab16d61f0fed58ae14280e6ab0f162cac356298cba1e1aac3c40d0176123cac3819d09da589e43187f6ac4b18c43775623972218345ba4887844a3fba3e2c7710eea2cf202cc05902da05bc1b7c7c50fca03e210bc57d06de015410b8a51067e199c4438a2f05ce577e09395de910f0a7c1ac8a830e461dc49ab91b9110e1c0c17182c4abd71c9c1738752a34f28bc17387f51481221e079811914ee221c38691a6aa230b9c093918c86df085c02a8a51148257ac19c81710eea4b5c46f88eb229a20a441a8845064e))) (q (ReplayFast.packedGroup 6 0x150c2ca55cd817645340d155bd881a02ec9a4559581664b52ac7c583075651940c4845cab1306749a1854310de225c93a548f8ff6453443a8897291d4f4e20a84b127a555fe08c92a8aafb160c26784d3073603cc918845c97d72c34a018beaaaf728d4a2a8a248feb12443fa94c68b2718342c9551daa3a23c2464c30f1191487e285812f243d55460e7867904f9549657b91f11671547641b8326aa2b179c465550f93fa2e1aa28c1792afd50a61188f58a81b00b4a04c5d5036d501617382eb145d5006036821089b3012c26c53f986720b529c9c8c506e54e46253859aa71f1b8c7cd53819122205295cc4dd257247ca9bcd38f1085261e0828986a6cf200c0db411b823645529abc0b3224d4cc61168f66a63f0f0c24583eaa3d7179c2f291ea90ef21dc3ff819ca637179c33753098b6219ba94dd29b094e12445f8529b978612545db528f821a534246cd28f11b121ee963887b11d94a3e8f48954a50f15ac0ca525f8b7a19ba616c33d0f1901a60348c2ca483171438a82a2a37715dc8dd523d85ea57ea90dc33d2c2d46362bb958ea28b2bb48f88b2e9f0701740124f0d8a424fe2748c57d26352816295950e91c314842bd870d2bd623848ee49ef8e1a57aa4c3c1811d21255e9b3845c9193020c088815e8e97112c9bc436f8b4a232202cc36b0e8a01643c89144824b15ec07dc70d23b901664f7810d024a03ec4f7813f06de255c02c874b00aa25045ed495780aa2504585474b93de03ec092951b06df0dbc17182e702be255c4ad8ae5010601f402a817106761dd489b8b0b0b0606440568281004a0dccaa7883d052257321b7c13f0e960dbc2bd870d00b2591c572436f96360dbc5af474b8e9605c419d9249231a21049f988850e060fa23a5cae500aa4d4c9f98b4d07561c0c5a1852b0e95049607d89ef06c6281c50282f9021a015409a815f17ce020c03e8025226e48f207dc9ef06d61d1407d914506ba04924a0c5832a490496787810d0a4e13c445187dd0aee049441382e305ce057c4a2894115c601b4044808300fa1c3456e91370c3212a456f858303220294b1b41258a6a209c17182e702be058c4a28941011204ac09780830b024e4c0924827867e149c8e884f081f727bc1b5874505963c3c4c38359053e1ec47c1813f01f6043478640fb912a03ac41387c901f603e401b92d2930f3c3c4f782f9250e15dc2938363130e262c5b2810d243604d4386815f0a72020c03e8b49226e009430c8b53247b160c9c851e58952039a3a5c33f0e95469e25183a0a2b70cfc10b49ef93de0dac3a2835d228b1ec478a49efa28a27bc8d382eb2b0a2b9419f837122b621024f7d1a313de3c3c51249ef8a4e13c444b914d00b244244f7816b239b1604a8a51a38a4e13c4175919393fe228a1bbc33f05020dda8adc11f04e9451e2ab8192a28b1d1478a836b21d944ce38a87009e1f149c27888a3108a22648d58897106a15dc0b8833b1e1d43b61b187b0a16b18342bb865f0506164a837c0f328093c66b1c88989e2b0cfc7cd4f0f8eea0c9c1b98ef384561e32468c84506e50b56143837280b31c342bd85210982162c39382e7024e57ac900933111a20e3c01b914d1052220c88481a305aa0162706c2f92325300e0b8936c97f34b1c538c8f914bf211450ec33f2c8527fe19f828124bd27be516836f147d27b619f8ca692b3397421047fd81e64cc20cfc7fd033d1a6e44b869b2239255629384f091db15ecaf948e587564d4a43fc5070add21f62bd91dc90bb473c27847f9895253123fad31f11351f6620b87cb843a19523a5d5eb22860dc234dc5430b2d13c62bb8596886715dc293940c883b12642558a5887e7297c2498a7087d313ac98443a18cce02ac9c0943c873f1a6437642758e4e456a10bc52705ce0ec2092d3532aaa043c020815e81530e7413a40a7881a58fa02ac217014e0154054870327e60e8409282e706c62c6a092c3a1042e02a438193f3024a2d7cb2480a6824b085c054870327e60e840538125073d0e8638680a9814e107405480a7042e108c1d08b010a560fa458d83f309e22b921f9d3532aaa011c2c0810f25510fa61d080a91602029c1ce827510fa23941f4965c87430d8c02a40a9814e085c1f980a905ce0e8405482e3042e029c1f982e70112043489c811d07d22b948d487f72356597213ac5210af2133a054c3f3014e085c1f480a907421c0c9f9870d04e90e8638193f30e1a2c6a054c0a90502029a13ac7f516bd02a610b813f014e0f5c1f983e9086602a4093872700aa45141ba924104ea139c41e816b12f625f45af869b229a20a40448117021e2d5c0d182d705a60f2c352912f0166073c14883a08153049c393858b0a4215e43a988d111a6453441486170152068a219cae5050209d21f4c35d00a90e86aa5954f00490e7eaef8b1a84eb1fe427590ec824b0d6402ac0a700aa04945b58275164e0dbe17387f484eb09d410b84230262575413a8125179a01545b5928f014d049602a8275014e085c092836f0e064fcc18f83a1093e0e7c173874915ca2c6c1ce83e887432d0c9ce8b0086df0494391805504ea029c10b813f08460dbc1cf82e305ce1d2c572811d25410e7e0538055024a23b21b7c31f073e4e741b783a116350e7e18f8b4307422d7a092c72300aa09d410b813f08460b2c098812505c6) (q (ReplayFast.packedGroup 6 0xe6c1ec8607165e445629c9114947705e410485830a4e226c44288972a4a500c39381270b1656e4a058a3b0982220c1e085390a4e1c34969874f07364a02adcc2850aee197c2c9540b8e8a1edc44e88c3112e2dfc25682850cbe1df4ae686c328161054b115525a806149c27893f30e060434a3287270b06225c44d914d110a47c43a7860d165e2dfc0bc92a90efa163c8a24aeba8061c9c09384230a4e162c5d3952515d62e62a92c58f021a160c2788897229a54940bc92a90efa4512ad8c293033606d2652c11f1949563e1758a24aaf71dd42bb84f128fb44d43c6544b8fca21329f6c573099d4f9626484c705553c6620a887f090d29ae2778293033606d478c93e50502149c9f684ad0b36228c4228a6aa81715bc2848d3b04ca1e929f6cf0f15cd4f962938af715b64f8e2bb84f1274f22648d593138eea197c6164f19a72e3c6438193f306ba58ea78cc10d0b064aa40529313272e149c1ae8f18a6c70cfc32f90d49e332cac278833f0cbe3c62989c52715ee15dc27884ad0cbe0a14451859328fa1f74576867901c657b405d8af0a57f0ce4b2145f5892e5902277c2930bea149c2789349112e45342bb872709de13e4ab6835d15b605c4212819d081602cc05d93e515e145162c184c31b824d4a2fac19b052606d42fa93490a4e13c444d885b110a225c437914d021a1aa4211858b26c6049ca018aeb23e22cf459a935327e651941cd8703228a1d4c25482e326262ccc9e983c1257e4d529b1cadb0eea4d8c5f58af2a6c71dd49f987032bc917d62fa93498a4e4a8e278924d94be228a53ac089227129ae19f8372945b02240979138922f0cfc8cb45f58526066c0da89170d52108c2c585f5024e500c5758a2d14770d745ce4a2d82f2043410485832552149c278889b110a1d14261853526a64fcc95a944b0896110c22b87030ade1d3c3be87810c0e1ec44d992230d261baa2fac10d0b064aa405780ad130e149c278889b110a226430b88970aee25244a38025025e28b4579924d25a61c3401b87530e9e17d409180f90f9220cc17645f58d52108c2c585f4945b251c4a4817910b622142c185270a6a4d4c9f9946510be0e6c3818aed15e21d4c25483c305c60fac515c06d02c9245e149819b027e06d2331c4a90b350a4e9cb829289b710549f142938cc606cc1b5819b14d61aa4149852709b629bc2788897229a0d3451591f1068e28ea26dc66303660dac0cd8a6b0d520a4c293858b0b060d4448c891709e2225c44d914d10de22141a4940b146a049cadd817915d628b442f8a75092e02ec98988db14c60f0425a84db075614c4b2983fe90bf130c2c6841509621a4442f4aeb8a4e13c444d88851132185c44b870d15d549662c69258a31b125c05d886f229a15342a4934897d71c34af24aeb8bea1d3a567d5b12165288e20a8bfe8cc70d4408f81b306d6066c53586a90526149c1a486631622521417493db09e22ed45118be08cc70d441a4852709e2226430b8aeb1136228c3ee8885112e21bc8a68a6b051a198c567946517d61c9c174911324de1c0c9d34beb8b06047c58384a900f24c4c9d7936316312b3e29384f11132185c575889b110a2fac9ed8acf22252fae0bc852709e2228c3ee889b2412221444c8617112e45342c1811f12c62594590963b25a623b41cd8beb028a3ecc58c91778b1a10542588691224619ac33492229f67125c05d93ae97d7149c938814d0ea22c1c0368607096a100a575c5770a4e03cc08c918d249a3eca331c34906a229ac08f852709e2225c8a68beb15d6521417493db169245dc3314beb82e247c40ce80b301764d8458c4a239446226a535cbeb14d606cc1a88a870e46149c9128a8697d706cc1b5819b14d60a4c1a8811f06922fac9f694032546505e1a18ae6a7db505c2938b2b290a0ba45e89177180e442c44d8885222649bc38193eca81f1054257958ea4e312a403c9270a68f02ec9a34a6b868629aa516ca2d280629f29ecc03710960e92932cc6b0f0d2b3e44d940f0e062214b1d82e92c2129ae1a881b30a4e4f645678a6b0b36225c8a695bb0692502c51585752af52b3e9ec83510a4e15dc27888971132226c8a691c710ce46ac442885b069212b418492650cc656e408c8703222648749d98acf162245ec748c39b1d2149968d585770a4e1c3495293b3162254b457540c1818249929ecc3510366149c2bb84f1112e45349ec95bb095a0d24a05957aa7b3149c278889b2412216c4428897229a0d441a484ad27b2444cb2e53d98b061c34331811928ca4f62addd4032b7559768a6958123ce2baaae1c5830ad6061423153d9ab86479c56e94031691198e331940323e22d92268c58301e606249ec84d08beb15dc29384c1249a4b4c44180370b9a17d41ec964f8c260e94b26c84b115d592e05d94ceac8f1f2444553a786124e9ab1cc89d118612b43c75631892e4d0a9a2c0bb2689584693793ed86124fb2b05c5812afd04d60838134abf7047c0d1521d80f24872acbd597029157ce32f9654a74f181c9d355ed882a12bc9c155e980f20392a46c7fb229a21d444b948d08e1515e1479456abbf16343489222a6971e9433c948f0342150c2a58595269611caadec4970aea165444b914d10de56f242fc3b310bd575625884150d2216341e592fd244619ac1d69122a44717142049222aba7) (ReplayFast.packedGroup 6 0x453405d90b58346068427b92b69a1b1a64686887e9e1f14a42784da18aee1662686c569096248cc3488397081219ac22d85e10ddd2fae5398bfd162e2bae2bb852927cd21fe2c68415096221fc9194adf895a473c2cd469b98d6047c29387232b021a6a53ac30f14e91d0e4518663908a4afa2c9c8c5257d0f76300874287b314e468643c9808a4c8a1d0c539289e059217cc29305f2066ca8c42f983360a4c0da83d907423c3c29384f1112e22648a691c723e20be4a8783c907ba46ac2bb87752a5a19743c3870327e60d8c57943dd86c62bba1e4d2ef23560c6c5c585770eea1974a9687872b322baa17cc52709e2225c8a6889905f247c48d585771b421dd457783dd17d62e0a17cc52709e2225c8e392ef229a47c444c81710636566c4db8b8b15f656f4a968131026a0be45ca8aeb0d3244ec08b84b325610e860cd8293036a0f6433183c907421d143db915b0b2619cc3338a2b867e43522c9c36306ba2b7a1d0c5270aee13c48ad8897238e4b1c51583a106aa4b8c32e85928743149c2788897238e4b1c44c91ab10ce456c59584a1074128ae5a9835516210f26a8783c906c6149c27888992356225c8a6950f0aee28ac32e835d2a4a2b6c3c38e918a9a4422515c35d16610f2629384f1113246ac1e483552a4a2cc43e285772c510f2629384f1113246ac43390b509420f2488393f326a61c0c74843c98cba12842ba870d0791198e1ec866314560d8c89843dd85f204c41ee913aa26328ac1ae852709e2456c44c871b15bd28ae51583550a4e13c444b8899238e219c8d592c7234e2d4a515c52709e2456c44b8899238e219c8d592c7234e2c4238dc8672356469a331c66305260f640cd81b50e36149c278889906ba2cc4adb8b348cc70a4c1ec819b036a1c6c29384f1113246ac44b91c70cc62bac59e8b310aee56fa331c29307b2066c0da871b0a4e13c444d8885113246ac44b83552ada42d488392d30e1a4ba41cd874f1456181c29c8c990e1a15d433395bf0cc61e1a883caf328062e7285acb8b28062bba515caed28062dfa38dd3f326a61c6c38187151456160429384f11136221444c8867112e45341ae8b310aee42d40cb816b0ad605d4ade836305562ccc69a88a70ea645ac17182c0a16b2cc41cd80a5265e441c898840b114e2cca515c52709e24fcc3818899145656a45984a2b86aa160429a92a928c2226c442820927e61c54381871b256a130c293956d0ea60b8c8f68caf26021e04293889b110a55b43a786070e8a1ec433a940a939b13149ef44ef846640da26dc69509b50f661ec836309dd164e5b78a2b050e164a277d5b109de0f644e69397021a0d549718f0f216a28aa4e6c9cd2b6213bc1ec9397231a1c0c3dd937ea31b27341ec84ef272e0d5429384f1113246ac30b88970b063c3c5b293ed07360cfc8cb8789231a195c8919642a6ff3c3c3868b64a28b4f741604a2bacb62d224e6c3d92b6213bc4e68527145613c49f9870326a60e6c9cb889b26fe3c3c8a28b6ea6ff129c9bf52e39e1e2dba8a2c2f9026a4d4c1da8395021e14d42c1957f053e02b4a6b81bf25c528ae47293970b06149c5e884f11e1e0a1c25688a316921f74087853502620be4abf8165014a15724e6c52709e213bcad8810f11ca4fcc3819353072a0f649cb89cd0bd6160cb2091451456590c20a84b10d22118433482f90e2a47b42e24a2b9136216c9a9839b021e14d42938a2aa28b590444d885b09de56c447293f30e064d4c1ca83d9272e27341da8527030a02b4225963b2c8616348a281350e2a1e0c2de960525f9590e7878b5cac830d541ec563ba6a60e6c0878535145704c424883c307d60be451549cd8b06149c4e684f11e1e225c5a4817910be2efc8c68916ac47125c5ba5611895212b45bd55e5892e2e32ae6cd63045a3402971d2e3004956ee231845f082a12f2adcd0d3209a08ac83f559b93664bbc4b3430382620c0c63d52e380fa4b8a940c57722f92bae5ce92ef1669198e8c68b9489df149c27786632b620f641498aeb112e471c9778775067a465c381870d27e64a02abec2850b255496381870d27e62cd2a05c28b0dd92bae1ec8293272e2baa8f6c1c52b352bae1b18355167913be29384f109de2bac894c899235629aa575c4ef1136221444c91ab112e471cad883d90526149c894857715d544a608685832552596c5974aeb85f204c40868135015a02bca9283590f76021438193b289df0f64ad882f9021a04d41498aeb09dd0216a058b7f010a44e2575c897238e4bbc2c18aeb225247b4940c363173947b63ba8577113246ac44b84c10e1a4b4c2128787073647b2894c1310b06130c29a935328ca4ad40b283b5131a2dfc2c7873f2252455a575c775026202b4057940b067a1cfc8cb95490e061c349f9899b25022dda277c3d92b620a4c44c810d0b061d14575957d25522cd459c8b2f096a13baabec2f90262043409a80ad015e4e5ca0583592a4b25a44b39281165d502e5bf89b3136e4a0689c807f00492bae17c8131021a160c29a935328ca05945bd8b2f06b20a7c95487b129ae115c22581f904021bd2535c577262513be2b986170a4e1c34abe43d994d6456c53584ef0526149cad88aeb07b228ee256859a87b32baca928727024e149c2c588971136453444291f114762cd426088830782149c38692d30e9e))))) (q (q (q (ReplayFast.packedGroup 6 0xecc2bb8a61112e517c95b4a6185f215dc04283b314c22c4c8a68a71224e57b4059867917e229145b6963928bd29c617c8a7115f7066c1a481b494c302ec24b8da1112e45346018b71267e2db21d9c0850b060be457d841509620ecc5ff8577284a165c44b914d14c212a46028a45165a56548e74a6194c2479c5a343b385f2021457d940f14e2066c0da8beb07653016aca8bf182e206825f5c58d0986160c2b6926909620bd409a811923da065c05680af004a0f4c97e8bc5abba1e0c582c6ff05890ece1d984c3082a12c4348858324b2060c0c2845d08c20e5433482f523da4902538ca7102e22f148a688970ff22c149018bd2978b47c48f38a3295f7066c0da80850b060be457d8b13092e368444b914d1806291429484970176473c0369101165b2d1c03c8a4496272d6ca908bfc95f7021417c8beb092e368444b914d0aee29c49e391f1165929c65228ae915d62dc2508c127223927e64728bbc936b02ec24b87cb0b36150c29f84e703424c34ae7487789d621da4d9c5430b3121de05d887708e5266692c85071e3248cc0598489133126c608692a8933353942cc488b8176125c9a584eb09ce4c3c2a593e88beb1a5443f408586ba44ec17c81b3010a2664445913b036617d426f8577249a442c9ff8c068beb2e9c1aa8577095a166444e88c3136626dc2fa8a71172917d657d81270aee12b42cc89b1136a137c5ce84ad0b060a142fa49999116303c5d48947895a15dc92685989117258c4fc87b306aa251c26f853b13321dc42bb888b249a4ffc4528b1d17864d5c96c488b8aee2fc44458b12928f137cb1485771422442c8e5889d15ee251c4a488c3095a29c620a8583130e043495480ad015e00941428c8507a60314a654a1197324634256957e93f30d544fc48d191a2228a4fcc57713f22844926910b180a1662508d3f30e06560a4fccba515f2222e256885fa5fe55fa345c3c3291902161aa8085227606cc0bc858305f2217c4b1888b09be1a2c926910b09e213ac4fc468b972a10543458d0c9117284c5088bfd22ee1054258868b2bbe19ac2f086990dd5217e89d81b302f2160c17c896310be137c44589f58ee2493427884e914e21e4a4ccc51d067e49ea445d629082a1a2c4cc485f92c605e42c1885f1116493488584f113ee27d45f985251789217e0bc858309964fcc95a87032b06217a4b1c5770f95254624b910689e706840d1854d09e502161aa80848f97125c2cc9107112d0a7e29d8131060e059439b829f058207a41704085a27606cc3d881790b061f2c2b4878109be0214686895112c6049c4fc851d119d27e60bc858313f227ec5fa95d5178e2c6629288cf919e28724b1c1790b0625944b18b1909621a44aef810d0626478433582c90bde448a4a8c9511aa74bfc41e8a1c92a3254428e8d5292a305e42c1895312a22c4caea8aff0a4a354ea188a1c9a1b26645ca89b7173a26cc258910b2bbe5754451866b1a1a2dfa4ccc5772c524b548e58999133657546a952d58962251c57989492bbe5754885866b15da228c686c46109521f740528d0d25aa09fcb174085a27606cc3d884df010a2c8624b95b6810b119c2bb87b102f2160c5908897231a261c086831323da065c05680af2c56049c8e589b7004a236c0978084ac5725249bd80248f9744ec0d987b109be1f2ab14d631171956de50e9107107946365ce92ff15e52c8688595e50b311f2e2c181792c521f2c29d81790b06261c104810d062647b416489cd255202b4057921f004a0594036807f04021da4284871f0ade102cb158b2125463ece292851d176d2c862bb918d1642442c44b88a3229a21bc3ee95b7024e3ecaadbd64b160d2c8659095b7178d46363b892250a4a14748c68afeac5758ac5c68b952c63472c578562b8aee58ac5bf95b715f558ae2bb8d532216472c44b8aed10de592a6a9caf31aa62dda3e5c7590eba1d8429d81790b06261c104810d0e2e1c4c8f68197139a32bc05680af243e00940b2806300c21464302856323c219a43e556298d3221fab02c583032e112c26e55bf8cf20a3437955b7824e236e24b80bb0a4a22941e18897291a21bc46d520da41a166aad8c62f0ed51e5e8a691c70f2a1e5c2a68d34a4f746cc381922528621c7c93d8370a86320f442188cf238e47a4a1884f2ab370c143b455998486396aacbc7350ed555fe44b8598aadb0774108520ba4160522602c4ad180954b61cc839508c50bf631982fcaa4b1dc43c649ad8c5e084a42fc9ad1736217c5c94e3b9c76035c77555198e0645f2a87c33f05a9502e8f484f0a55718bc95553df8a520b941d853dd8ee21e52969c7ed2412453444d92d2a6ff18cc203537d87364fb2974c4152bcd4b8e8f4919125a7517c2a19284a23b1cb488e52b18a6647d2445caf91752472c5cd467d8b06052407992b1032d19ee9be88f682db12b4294811f017658c498a819d0cfa19ec1e0816f02da10143e3839b11164fb203bc07701ee052295bcda1095a2a122fac51d11461f7444c8617112e21bc8a680bb2c62236c33e867b0bea03940ce83c5014a00a40b7816d25521f1c079888b284d4ac6052962aa2d3197c8b4488b8e121c3c44551cf823e228c3ee889b2412225c8a695970299469e3b8918d81764b6289dc19b22630d0c0da4bc5abaa217c5e2468b8f021a2c43f510790de) (q (ReplayFast.packedGroup 6 0x22648d58a6b15ed266608e851517b1136e06292e886070c0c26d477b912e45340a88171072606cc44c91ab12e229843bd8a6b174d1dee20a84b10d32120c181c0b30341054618183630aee02141c981b30b0625c44da8303112e453456d86a513320c642b685650d4a1ccc0d9896712d214ec2c685830ef644bc28c812b025e054492a80248ef71dec399896712d20f448fc94bd12ce25a48f04999824e1634884816b133127e639987a726d50c0e042839303662cf44da88992356225c97f8adb06062ce418387370a761ecc2bb87c522d21d9a181c3070e6e14ec317830305164f1415a8768936b0e4c0d98897229a021417c8b3b23e22be41b1808505f22cec5308ba892e302144b8839313f2125c25484ad141626d45068a2382e2164e2bb8592941b125c58988e522162d524dac9f912e20e4c24b84a9095a282c3a188a3108a27e424b89b4941706cc0428b3316ea2e44472862d2bca471429d914d23e22bc4183935d141527e64fc8a0d1446166c2758a3da35228d68a6883d257d288e4fc8743141b27e44a18a0d072606cc511889727aa28d2511d14d23e20d8c57849f993f23682506c393010a250c50693d5144628f45fa88e50ff22efa51ec1710eee49dc2cd4a35971a23943fc8b7494472d5447287f9167d28361c981b31286225c451884513f24afc505ca61172927e64518845128626d2279d1c7229a13ca4dac085072606cc50e8b329313068c0d084eb2ba52616437914d268925ce3fd948f10ea139c23a48778b32166c29f887692e325cc0b8839303660be44b88497172615dc4628a1c92e325cc4b882f9128615dc2cc8897229a47c41b18b1692e7021417c896316b525c64b182f9072606cc042897102e22ff43bb91d7233615cc44b8bf30ff227e24b8cb3b16422d6a4a1d107112e26d249fd1290b3122e609f8392907705e4a9a482f8a3a509a3f5c51d27d90c7e293831e8f83147ca854797a3da4f32345c2e924751a1e2c093328cfb14ac908463f8a6e4f8231dc57729f513462499476884b14848b143c58afa52821d9d31b08b90e4e004819b06a206d217ec1710176125c9b694c3291905b629284a901761a2a05cc4170ca900261d98a2302da54840048a8709be29f405ac0b9221500261d98a2302da0024a908171023e137c05a9105112e45340ce80bb0166449c5fa80b98ae64e9a05acc072216225c8a6819d016602ec8938bfa801300241d98a2302da54845438a630ff222648d584df14fa15cc98940098766288c0b6952105fa137c004852900ef44a42cd400982e2047c294952105fa166c44b914d033a02e405a889b241222648d58423180e2f445058a0d0ae601e403b814901ea002408f84c102e245340ce80b501761dd421287eb0c7630b217ec4ad09522f420b6ca23076602142c1863f0a6e0bf45238b6f023e14a488284ad112e2264451914d0c2e1f7433e8b650ae605b45ae8415224e0f2c25784d101660e4c9d7416d912e21bc256914d262a0f1405d88990c2e14a44c289890a6e473c03680730c6605b233ec89b2412225c437914d0a52047c29b8085281e0eaca328b5d01e64c540a483c100da18cc20242fd833606d4042867d05fa28fc28e857327ce440217ec67d010a0bf4256868716c257b488586790f2e225a17ec5290cfa066c0da859b05fa449c05984af079614a429b8583239e0e4e036937e85fb021457585290b36225c51a886f229a160c3e0934716aa25c44b982fd0ee20e4a3e0c52916b202ec8e782fd80da0bf233ec19b036a0214a0786870cfa290c51e80bb0aee4cfcabf4687895a125c5ac467d95d614a42cd8897069228d231fca23010a160c2c58a7117d6225c44d88a3113a48243ee88c31e3219f45238989130a2d945b78b49165a047c29484c10ae601e42338077029203cc07a91cf016a02e40e988b9050a197c64280e72caa17cc34380a50ee618fc0cb816b107519f6042867d144629c45f5889725fe2bec512467d85f202140cd81b5144629c45f58f190b06225c97f8349105d0e4e26085770a52047c44e88c311461f7444d92091132160c211858b0292473c07a80f7016a02e43e0867d02d6218c3c7863f072520be294811f11364824538836b15c62b74ad2893f128601dc938814901ea0bbc41791ce94e312b42548b44946b21bc8a68ae7268e2b82511c3b3033606d45118897221628d45388d0d09e213ac2748529254229f2538ca23112e1fe488583b309be3c3c52d4a359446225c88583b3033606d40428a351a1a0c045b28a3f15d62b8a51ac7f91e1e28e2511c19b036a45345118a6123ce47c41a48a3494473c641d98085180a288c538910b147e2d5429494e694e312d40cd81b514e218b4437914d0f5a047c89d92ff16ba125cadf9342a27714a444c8617062a14dc31687ad27ae1d9428987370e060ffc9be8ae2980b3c640428c0522161fe45a04c05810a066c0da8c05148e4bfc880c34914493016042819b036a0ecc88084b1082a160c294811f0f5a3014254807924e2473c17180b3090218bc88ec501260d44065898b2d25fe25441a48ae09e33137c1d94d0d8a661eb425a862d07560ffc28983150ed530165a492ff06922b725f5c7f90b3614a451c4b2d90de45345238b492c662d72589c49709522cfa538c951147929860b891c7229a1ddc69c43b385f2) (ReplayFast.packedGroup 6 0xc2459a4323811a089c7848f990dee175c113838f037600dc07584cd01fe1f7c3f4881705321694428876d04320f1c8c087cd0e220c8c2be852b00e2127c30483ed23fe2162652cb11194a3d841138f94994b09041158f5896233d4c7ba82351ed9277e4ef8b1117c1277e5f389e113be4cc456390dd194a045c53750dd835e32945374b118a421c345f3910b1132226c8d5888510fa57ac5a98b1106ae4cc45634ca586d62f9c652895491b31c9c17388d91e19329644d920921ba03cc08c8ca517c1437644d920910b622145c582eb292243745f094950b022ed403c84a922764bc41f45491971604fca4850dd8e8a4372652cb8b0e8a329486e8ac6a92b046444d8885171604fc8aa870322262c441b09491958e06d402c50dd97da43749ed8b10a1bb442c44c91ab17da2e2c386887d06ae2d4a345c1210d15389671283e521b942d6aaa83b89a9723c43fb87771a9521c643887f72169523e530833b24fd52360b8833b033d505e087853502c94bb629d92eca77b02ac3338434a6671034a6652ed8632059a2a4c52709221524a67886f10ea225c47a85950a824bb22a4c5270e46152429f93fc90bb21741b9531f85ce492294cc5210e1a1c8c94c52f79a36345c1668ce49b1f1abc35c8d8ea5a34ef4a4852b18e1a4b42925c33325ed479638c92b0a20f022c3de42f18c6651ea0a1d2f101e6051c0a487490285048e09182f09657492c2434b2981060592591c71923692c760718598961b0e7498f4b0380f2479257bc1af26652b9e0f5827c946304648a9495d85d60dda472cb2312ba2bdc92688e48e371c6c44c48e58aee13c488584e7114a14a458e8b0d160623945184a958a5226ce2cb964511452576591895d14620d3c54a91bb02e2505a4afc171237525760d9895d161a19cc3338f95067a505a4aecb230b062ca408794eb152a2394581910715ce25744af85250952166c44b8a611656163c4d94b2996462c74a468b290a421c340d9895d12be4a3c96880af01e6489c03e935ea91b06cc4ae895f251e476c08680af025e4d7aa3dc537080d28362e68a0ca8ef06bc8a0543183aa537c3084df1a0a20f946f84dab805e36aaa13cf531eda08b479c542585f20152a10d3430dd548e62bd870d247148fe3b8833f247e4bb2a0ad4ab136d49f693e8596a81f45443248e2704454fb6188869ea7d30b9c8db53e1821a4e329ebc2230b720aaa9e6c0c904f94f162be94cc8843163c3cd8e5d084215ba666c58f19994eee22583fb2a7a0ee29d8c2371f7d4c262d39308a75f569c96e521f88a219ca23bc12b243d10863268477084144469d7911121861aac86253afa18e433435b90d0a74f4e9ca1d942120514e9e7e78fe904563f0a4c2c511130906b6086922703f20b020bec17d03594dfe86c8749219d463628b91daa2df14ec18c93b085e30bc48b7918ca6fb00ac2e583e5099a0e9cb26861482a705740a98518a6f314a4912536d821a0c0a9b3d40b11d14d5e3bb817110714d2e9bc837286df0dbc38852dba5b617129a2c777261d4d0e45b87791945458e2bb852926f2458a458c31911614cfe0428940a66704b48edc10d0626476a998c2f900b14c0e41e9431118a471c274930282970484174814aa61f0b948db530d8e460bac8dc5307a1aa3fbc982c231209d443628584fd22194b5633585c48feb14941e187f4a57f1c5c2ee8764a56f0e3c9dd52a18686088a909d21309c647cc22b8531265d4a162f083bca4f710a41f083a4a4ef3d149988f9aa49f3e541168f60a48308dc7ac523b848e3dd2190c321036d48a624384b8a4232de42498b8ea39f033c72651c9844609f28e2d495294a092c11a8e54a33703ac07e518d8dee0a6a8b4c5cf036d2fce1668bf2a2c70b94924514585ca505289dc52d245105ee0bd81aca25f108c265839d2abe372208bd53d022e572a883c10f036651ea880c0fd28960ea278cc0eb01f13b466169341097d349670d83e5218134360108013016130b629b84be980b00e442586610749106e20d848697fb1acc35c90fc97eb1df43d740e3a93a038a5f9c80b22f254342d0829a97d7425c3a490a097b32f6484b86b121212f6635a86b321d12e360b8812703392dbe2e485f707ce1adc3094b5d8b9a452c5adc3a516b3212c4064b558bb64d9a596cf3b044a3d62463c4971b41230646388c0828714b427b814307d92c860b991cc962f19441114b138b2205cc4e64afb95c647249774ae38a4e166a239c86f238e11ca0b4c7710f2a05a49424ae18a5e0bac3a942ff83660bfc92749b3a6a614d408781b30b0254f4185928f03260ed40b189858ada05d490f47678a761d9a463c8c7130a08e411d8ea2930b231c7468245297d231e1238249047a3a12460c8c1118e395c12594be918f0904acc48c19fae398c11f8fe885af1cb416b44e78aea128c2cc446f9182231c43791e90b32166c29f84e708dd13b625495e888d713b4235886288e711d423984f5260921de24b8985112e26cc43b4989912e262253ec77d0f4929c601485c9085e28361f283a4862b0c546924a0bac222de42558b9e936b0c5ca6c477ba47e48621c9c28724c24ffa181d1450589054633f8ed08013054400481b3010a1fe488583032a422dfc4728b9c86072cbc4728b3482a31dec1b18971112e45340a881710ef60c0c8f883930366))) (q (ReplayFast.packedGroup 6 0x54d68d5887c91ab54d44f4839526a6278c38688d5272e27aa46ac7fd132e4cc4495835f06ca25d44a7833b0eea1c9c17388d4aa6b0e549a989e30ffa265c26283970a7654d44f5858f29563334096894f12564f44885816b0a9a05c444c897523561df44e68583287a2742a9ac7fd132e54d44a7955f8542333aa9ac39526a6472c4f153fd8e3249fa4f3c53509b905fe2c8817f13991ff64f289e713d254d43fe951b13ca279c4f495350ffa05e49fe80f3031e064c2c18d0ca7fb279c4f489e313ca2c8629392b08ffb279c4f493fd129e1c9c01185bf05564db448582e92afe24ac0d88b2113c61ff4aaf557f93ce008c2df93fd05564db4485897502e246ec4f2555f93ce16fc9fe80230556557a9b6c3950b7e0c2c9a9936caabf0c24181527f8a6a49fa9fec9e512ea55fc2bb834b278e24aa4f3c4df13c627944f38975068e27ac8e58341129d493e92792f093cf137c4f189e50ae61474262831b0eea557c4958591069605cc4a7835313d649a4396858327fa27442448d09094233744f3555f8636279418685bf004605c4aaf9583055656540d981ad071556568dd890aab072794a90957f869a27aaaafc7a913d654844f255558e6e54f62c881392ab954d614981b11255542e2b2855f0a3149b6292926c97f72b6405d8bfa81c7038c2ca5321823e4c82a7dd16d23dd539e2c18194a9cb033477e54e38aaa121aa70c4b50de5537e27884e92589536631786eca99b14a4a2654cb861a0e2a13ac2751081479608f92ff05ca4792a61c40708060ebc41154bf818e4d82a59c56f087e4c029e0c7370c5e0c143b552af82421c9c93792af08250af62c0810f27e614d40d78173057a466293fc11309c147963f6913a905b044c8f242d7824e20b416b44f794c249fa0cec4f70339457e096947690ab457c8a544d189a221542a393aaa42b14b490a53258176124c1e1811f264a44ea990c52d00f24c824c4c1c1037e082a430c4c110c105b605d816d12a2262288bc7350e624f023dcc517222e02243dc9138a7831bd49e086f2a7f703cc9fd54a583f60b0a506c02f141904f600d8023027a5572a4ec10d23d94d360799144a4831774362866e8c1f17341ef86b1074a593430741c98c8607227b2c6432965233622592ac8bc31784997476da4821db432b92f08edb52747b288cd045608d432b876d1f1e3db47c281f903f607946e38f931e9617dc029934d1f220f9c5b788ad1166202c3e981d7059a3df41598f0929430514015807aa69b0114225934d016222a42c0809503255276466822b046a490432b92f103ee3db2a4ac3b9257212fc25b85010daa121aa48c5f30c262cb659688aca89717dc30994df229d37060238dc126014a7e0dd809100a20a62880c4cd0ba603ac3339100a33722343424f65919a08ac11a92410cae4bc47b681f903f607946e38f931e9619862fb83e5005e174c5ae914b0cc25382782c8b30c1d1f3601b87cc919b490479b88cd1b8607e4a4848cda53e3d5c9208f3723360f5c4668f65057e0ad47828f591eaa00ac0a2824101d63d4c0f28f4700a6525294fd2411e6e07dca4848cda4823cdc4668f4703ca5242466c5d124823cdc8cd83d700a64a7c782802b028a01ec3ea888f1eb209047a981fb1ebe1d244664bf381d62fca94fc5d124823cdc8cd83d705663d647aa8241059a3d4c0fd8f5f0e9217dc654929ea337490479b944b1b8652440f281f71e8e3d5ca4e8f5b23363d943c28f58a33701342f783bd0996136415a8f051eaa00ac0a280eb23362fcc3ef549da922490479b81fb1ebe07947a3944b1b86014c0fb8f57005e0f947ac87851eca0afc15a8f051eaa0514075949580f62fcc3e7544ba89652467a982411eb1512e92081f91e6d18268c08037099a1822a23d57503a950c62fb805729c542d61fd90b5011550a62fb80572861509e00380f89c9721443ea807a8edb1db47278e4b046a394a978cf371e8608d479d5155808e0eec8aa88caa49f493c920c24728512d565aa88aea3ff17dca1850dd8bee54327b0cf611e6e09147ac4f61846608bc79d4ec58c2a511c03d4ca9a9be18525cdc6db0ce52cb6405914a90b31b84339481b83ee1d9240bc1192bed1db63b68f6104663e523b6c24b24810c8e191876d0f8608fc3f1c2291eb11f0e72782271c951db61918f531c9a08cc7b64677ac9a16721e3c5b90ce90c8e19183c7284e089c5964609a89604022d2c3d701150f1e1918f531e6e08e47ac4323994a19cc19180450162024c7628f53194a03547ae86dd1ecd0c8e02280b1194a17a4191818d0b4a089c6508c9f078d16962f48ca719520f1e8c18e5c864706ec02280b1012605dc0468ca50bd219cc33a86a90c6e190c19182b503261604ac895a70e8a18bc1e3838f0b4a3c247658f971efa3e4c01b80eb0b9a17cc30888ad10160a64a8080511e9607a46e345a5844e3ddc7b48f73063a17342f982190c2219dc40d4323994a17a402280b10cea190c32286370ce657dc9a68323078f3dbc1138f8e8647024c046865706460f1c1138f091d963df41568f851f32133414080d101aa371c7c882010dba4dfc1c5876517350f1e7638f071eee3de47b48037099a0ab47b68f6b078e206c19e8218878f1f0c3f1950102023d240a281e91b890c8e0bb829106463c1c7bc84cd066e3db4162833f067a) (q (ReplayFast.packedGroup 6 0xd8c4a4413d827a06b40b482cf05fa15dc4828139092e49d444b914d06c625248f8830186ce248a17ec35102d10b3e0b4813d06a2268a0b4c1ad02721e341678577278e0bf40b48497060224a41a5867b12990c0617e81ad02721e341678577278e16fc18d85bb0f06125c3bb80130046008400d8583162623fc93a867b1132246c8d5846b060229ac49c446b8272125c2c18b1311fe49d444d885b112e006c01080c9072a004c1cc84c50116249c03c926d08d61eb46e98e2908da30e42b7446d82d611b436495c288d7249c09c83950b7616d43538939097a19fc71242fd82d204e4167813d035a1e3418d85bb0b7e264c3c18577278e1d5c4914169859e04e424b8575035a04f40b4890524ea225c8e3878d0a520bf4491927906c225220b4c2cf027206b43c68575081a52a40b489130a520bf41a7893882d30c343d6869f035a04e416787ad0aea108c3c687770e061c640b484b709ca11ac24b81b11f5113a628e861889cb05c4274863a82d304e40d6878d059e1eb418681690e3e0a3c1c581b10eee13949bc88fe88d715d447f892d124e14a430c43b1827216ec2da86a90cfe1a9c25d90f0859f1fd409e89a3035a04e43c6834f035a244409e89a30272004c010801b019224d405d8c0308d61ffc4ad88f909ea0b3c500830101160ec44e342cf81761ddc16747f58af6137c4f842cf89320b3a3c6c919140e125c18d85bb0b7e137c4fd93d5112e45343c1878d13c2160c589893d0f3305c4a99478d892e4f5444c88670ae64cca235c72d023e05c43bb858723ce1fdc3ff88f90f3211ac26f941d10c227c227ac7ad278e13d450047578b062c4a340cd19238906b63ab8681035a04340d983170636008c2df82cb0556057c10082c0835b1d5c18b831b004616fc34082cb055616ec01085b500364b3c3c686a70fea04b40649227021a0b040d685bb004207a48e447f58eae06cc8ed478d83661eb48c689b48eaf1a0409e8139072a268c24b8757124604b4a0a87770e5a4d4c4cd851d1af119ee33d92788eaf258c4d146818a7604f409c84c5072e008400d8681134625240988ccd199e5554a0a892301921ddca9484e50012264a340c3490d011c3e04486331abd1a0609c80130046008400d895b092e1a02272c575081a125c2c38171017621c4ade84e510c51a064a1834f123511b62c38c351b7a11b4717463b881a05c42c3890d0eae1fdc60144e9823e561a1d8c0791b790b3e3ff88f90ff621d499e413d827a0ec40b88139017628d40d0413d859e04f457b8910876324d4167c139076213a43ba8577059e1a040b891d70c76049caaf89648d030b3c00980230042006c463893d112e471c93c955f12350b3ea55811d072e131429d8ccd0e6615dc19d87750b0e0e5400980230042006c31d891b118e225c44c88a3106a21bc8d588450f1a47741b983710e060b8c3b387a724fe22c449c892d124e1abc260851d078653a4441854b059e0c9231dc57706761dd40b891a9291a1fdc41b91ab1de60c9a274c3b1027a04e447f81710aee18ec48c8431112e0d8c8a69109120110c6a6384310b310ec61b383b08863241c244849519ba244a1d8c13d063604e42dd85bf0eea15dc3c18af712322c4c2c08583121a242428e848d28320d84480438d825a52aa0b4c311233d04f621881390fea235419d877507621cdc27482e3071a05c441c8a6102d246ec14888df0cfe07641708a0109be141431789f1027a1da21c6c4e905c61dd419d83b10e8a0e3447d89350a5213c491291b1112e226c451872b0e521c0c8e3885b108a30ac3ca84f506e6249c340893904fe1c3c0ec862f280113a619d87752b0a0dc48dc8935108613a4a0548d5927a05c48dd8a068feb16fc218831b0b761e0c19d8139162615c42c0858311aa281c4fd89e122c62594aaa8537139e32f48e99369028a1fd246ac43106761dd446a930f06c2256a46ac5bf063616ec3c18b130b0250742c184f122c622648d5836125ae25323fec30505164aaa387c3c3092249b41f585cd25c11a6e090939524f113d63bb867f0f2910c61b383630763004c011802100360ec448d916312690ec619d8171231246ec172895a82ff0e541cc858308b504f6381887c8273235448587fd132e23f41c685bb0b7e2794294813d13d615dc2788771112e226444d88a3238e46ac442885b108a48644a7813913c605fc49583b113d21cdc1ab953d12ea1e0c29b833b23ba26f4912879506e65494387870909ea1cac31c86af11122c4c45785830c222744684926687630bac3918f0c82ff04f44f588d51216279429484f1112e471c90c894f14c2560a09cc13d13d6235448589e5027224ac34d84df13d104e63fe8997054204f44f588d51216279429484f1112e471c90c894f1146211409c817f12ba27a20bfc5330e6e557209ec3b111aa242c3fe8997027a27a417589e50a5213c4451884502fe49244ba417f91aa242c3be817f0b02278c9ed8359129d0ec609e89e913ca1ff44cb9331125504f64f2836711aa242c495959512ea1df4399858f0ffa265c294857709e2225c44c914d10ce05e44e685810b06278c4e88359129e04f41729109076214dc2a589bd1a1218641ce87850861565646a890b0ffa265caca892b22c60d844a7559591aa257c48548d591aa2792ac1c35512e955fe786870d11a6) (ReplayFast.packedGroup 6 0x4d1c43093ab131625a40b585430b1e160c143856f163a02944508462916314a429b8395072e55544a281210c6610140368149029a03cc17289690b065122438c07705420e34387896c871b01dc4bf813907ae12f44588903071a225c3fc438d8786125c437838d08ea533c33f853f131622ec438438da38e21bc05d8921071a51c44c548b187ae125c009801b027e01e488342a180ee04e4439896d054225a409c8077092e0d3c0b689208543160c439896d072a22c407982a11086240c4bc853b0ae622ec4908319233122c64638525092e137c4bc85731162240c29d88bb12420e34589955513161dbca0c89449177231c44b80bb11b613cc08e94ab131522c62928497264e248444d9209228a0d844a242a190e625b42c183c3092e0e5426280f3108625e49ea8897229a21bc1509315124205cc1b3926890e712d466e4871871a2482430c67f06a2262a421c57f19a510c621889011232225c8e392188cf71b7c7d4434b8efa163c1cc84c502f24ea207dc34b127603ec09c80771306245450184970aee49d444b91c706be284c90c835512c10d2e09c8963140504f608f80bb092e25ccac440fb82720e5407d893b1406125c9a989f727aa254444b40fb940601dc4c180fb06be284a07dc12d0b221e4407d89612736146ca2640fb80ee0d5c4c1407781f601dc09e8139140615dc421893b069625841a984970cf6284a421c0fb027a280c03b813902e2210c8dd891490870e549a9849713ee4f54451928f244e1f74052806d275920e62bb893e8fff1c344f844e5891e4e2a07dc4e50ffe244407d8077117e0d4450347ff81f613940b887ff0aee22ec8dd89188fff0d4403b47fb819202ec76a47f58e1a27ca272c077027a0d2427247438b7e008c3a1478d81763b4a272c31b004616fc2724743869a1396155936c81f703ec19e89350eea0e548cb87030e1a13921ecc965140e24644f089fb0e4e0ba4246870d08650b76825903304723f2a167d045205a08e47e241698b7616b433740fb869e01de16e874300ee04e407d8169033602ec5f887ff11f24bbc43083d9140d05a607d82dd06c224d207dc2dd12b60b7407d8a0102d201dc3a182dd05ce1c9cac68841110a20e4786851b059d0b763a1816901f601dc19d8775072a25548cb88990e061c348d587fb14d627ca07dc0771a2204e40b480770e861fd416e85271086125c2cd8afb112e22648a691ab0f1a14c4486857301f5210e16e81690e860bac09c8527092e464c2cd42dd80ee210c3fa82dd0a6227c40b489110e860bac2bd80fb10c727fc475486182d224443a182eb0272008400d8935036a032405d82f71d910b760b489110e860bac09c802100365944503858f0e7e54f4aae8935036a032405d82dd1d91210e68880768feb1d0c03b81690fea344442148578b2204b41b3939a9087256c48894050a5e20e63938395263e210444295eb1e1a1c0c3fd89f08feb1d0c0b481390a4e1fd424b859b113246ac3ba833b0aee03ec3c5870309151fee29894808feb4c7c42191e9092e2b8a3c6c9190b1e1cfcaae953d023a46a447f4743827a05a45018077035a27dc31dc7432215186649a81a180aa276203bc13d034205a409c87b70c321e3431d85bf0b5a04f40b481a10f6e186438e91c100ee364c87d89f080ef04e409e816903421edc30c878d092a0c7c03b478d9392282450089f309224f5438695351131186609e8139072a18644e48a09140212442bb94c5112e22648e391ab25de4774507870324fe244c8b1875786c6239230cc13d0272186431dca031396125489494c48c3304f48e083950b021dd419d811909c61c0c30c91971b25186619c90ce89eb0a04a4741a182d206844e3813d13960cec3ba8395232e1c0c3868301137d1396180892c89170e541808952834305a40d08139092211b629287430b3511ae827908104564352180c1192b89068618089d9027a280c0b4846b034220f442091c7110a4bbc503836312b61c9c17383ed1e1a27c20d0c139027a280c236848b126a05c40d092490ffe0b9c47c895b25de0d8c503448b94060d8498f895a88db02cc05d915f126911ae501891100f211ac41e8841238e48249778413140e0d8c4ad446b9406257448843ed8afe4ad2180c13d140604e41e183950846122c25b830107da0f9423580d10516420a235c139081a04f450183950042006cb1f8eff10ea032447a92ef08d50fb609c813d1406108c25b848b0026006c883848b081a0f0c23695cf07da24d2236c52b072a21cc42d83eb073a4d4c4f843ed825a122c20683c308e202cca3b43018916103429583c306020fb442b886f238e573c977893508d70d9c503430180da01e44888055126a0bf60d793e0859f53044f841ad8a6253020b4c1691356268c0d68139072a0b3c4cd9353120a441444b914d05f90b3e4d589a309324f5444b914d059d0bf63cc8300859f0d8c1b38949124602ec5c641ad827226ac24c813d135e26dc3bb867f25f223dc8f48ae3134505a609e813902d226bc4db87231346149c4db84970aee51520b4c9a3027a04e424b857702d234444c789af072a1dd4a62889923564d4c90d899a82d315dc09c8497027a26bc1ca8397120a49d40b4889900da01e44c78631080a100c29884b51336568c4c94169920a04e424b813d135e49d444d92090826)))) (q (q (ReplayFast.packedGroup 6 0x1eac1ec41a1828e068407d44918922004c01080b1251d124603b81b312810a8615089a3054201dc0a380fb00aa27641a58bf9140d0a861508147266203ea150c0fb028e1d1403b819b0272008400d857705f203244aa80bb092e226476a88670f624ccc1a5899280ef01dc07d82a113164e5c4be42a18a9212440a380fb00ee04e42c387ab12fa25fc2938577092a165444b889b110a48243fd874312061b044a292a5054225e2360c077027203ec0a384910a921eac3fd8743120625f44bf84950e8a16fc2d686c112f21c74640870d01e60bd4a6d923d1f1607e46e846c180ee04e407d81470a921d0c481897d023e15dca60853111b625b2150c39505421b04298896c8e871d143a147fb852625f22a4c07712d2051c07d933112f9124603b897d01f6051c17c8147033604e4010801b0ff505462629268828f05441ad814700ee25f20a3c151069e054407d852700ee04e41ca839706b625a42a4890305d6051c248806d0aee165c44d88430e06215c4bc8531080a1384303906e90af0d6c03b8969120603ec386884381f6149c03b85770b2e226c44295eb15c225143918363131512462bb82eb0a4e0e542cb927d113603cc442920922f645c44bc84f91e19051e4b4890305d625b424894c51136482442d88850786149c03c927107d6051c1f484cd12f216040a146c1882649bc95783e51955152603b815106b625a407d852702720e54096935328ee25e405985730d8225b4a6385491136262c442836513de2512360c1510a7203ec3a2836110ad19fe3b8870d122d157638689be88df253448493db13ad0a8688988e30295054609c89350542125c2ae893d0046004c00d802108de246c07d85270aee165444d888502a20d4449141518e4e0e5417395eb1e1a1c0c0a8455d81f6008c009801b004211bc48d89350a7f149ca26446f854201dc49080fb0f761d141ca85bf0b5a4d4c38e42a181f601dc49081390046004c00d8021126a23fc150891b092e15dc2938595112e471c1ac92c712790a862bb8527092e165444d8885072a4a94889892d0e060c020a8d27f125903ee07d807712fa05441ae8a0682a303ec0a8807712fa04e41aa8935234e256a0a8c0fb00ee0d6c4be413d867e4c3a07dc13d01f601dc09c802100360a84064846f02a113ee39987a714f911be23789630b7616b44948d0d0cea199c0558e3c88df125c05d892912420d742ba893d0ee211bc68693330cce02ac4358ebf11ce1eb4a1e892288df16ec2d6867487631b243638eb5019a42421c6c8a30fba037a0a8c1510976006c01080c90272125c03b83b106ba16b42dd866d0976006c01080c90272125c1c687b3253a3c0c05d893882a312ec00d8021019204e424b807707620d1c23780bb125224e40a8893c88df16b42dd866d092e4fdc78043b18b5a16ec336896f124225fc05d865d1e010a8607d813d05410e364ed87b307622782150c13900ee0d3c1508577092e0d9c2cc889706ae226443391c726660e32218c53708090e364f0921912990a862c8896f12d2231c44b889b238e216c90482a112f214741c689452aaa333c29b890312da01e4586438da4320d9c4c542a1872a14cc9a985812aaa240c66989450a524d320a8c5752a6d04f607d813d05420544042813d071a05441a58139127a10c449c867f036604e424b893908de0e541cc8923050e160c9a986c10d7e24b4303865727aa05fc23188a3097a02943ee855d1abd10c600980230042006c2188355123505461c68139092e04f400980230042006c0a880bb06aa246c38789270a4a15dc2ca8897238e0d7490c893c82a305444b1813882a3006c010838d0192318c66780130046246c27d94ab127a10c40a844fb803600841c680c918c6333c0118013123604f408e834b003600840648c610272161c49e872d02a221cc49383c30a4a13ec4418875112e533c29f88a482a324f409c85bb0b6a24e43538150886321cc493852528990e361ad813c854303ec1508139092e0e3448693d5112e10c44a888fe886304e409e834b071a24342b9835708610e361ca838c854303ec1ca886105420e3608c884285430a8409e834b0026006c04588b106ae04e41e1813d0542161c1c688bb0ff10e36150813d10e20e3245dc079069614a41a288bb0516235245dc89b2412225c090913b11760b94260899a91ab2524140833f1bf122ee09082e511061cb44db48b18a52273c1ab944d1295218607d813d054214dc439955510c221c62948139092e16ec2da85ad0b060d2c58981b10d4e1dbc3d9859b112e471c33788710cbe43f486a867f067e26da438c8e5237e283a430c2a110e60e362c1813d06962c4c09e83450b5a16ec33787b31f6a0cc43b642a1803600840648139092e04f4009834b071a022c4308871097a4e2c15048718a52125c43880bb1b6a01e44e7857727ce0d544a54871924e01e46e58dd30f5a1ba449182811b892186898813c871b04f41a58139092e21cc1c68085127a24e433f846f0696021449e867f092e1e3a1c6c5bb027a0d2c439858302f2006c01080c902720e542d682a1017619bc76781931d9609041238ec71d860afc15c81f925810a8624b893d127219fc237878e827b01dc09c8395073213142d68497054225fc1c6896d1b42225c44d914d10de482443889031162248405d813d023e) (q (ReplayFast.packedGroup 6 0x3dc256fcadf01aa03746da4adf9b8a034c7634a7d83f211248b081fb080d28d6117823319a1284e29983bc85530aa438049ff8a6614624fdc77125b127c6972942b0a3a148c54049efa26a1e1a4f5c5c90c724cd430849e98bd246121d9c3b30ce5242e69a92c4885710ac4858d8493cb279435786bb1b0d27966ca86b51b09278e18894bc937b0fec96f49978c9219d24bac0572c2924266488d97099a3602419c2cd11c91fa69f582f28f93090c6b645d98386131c26286490bd21712215c42b1211172e2f985cb0e923882245d64d0c250bce179897513c50bce67c833f137a31fc4f18cf9091633c42ec8cc70ace15942618241067a341c1bf8cfd05e60ab415d83371a1e133459a42f399f226f42ec8cc7067a31fc2b385650a1613f467b87c91a0a080460e8165028a0bcc3f48a368f93278c261848b19e233e44de85d9198e0904683837f19fa06fc28384fd0c0e17343e4897303d2319c67185f729e62054447883307ae0ffc30984512bf120ce2458cf10bb2331c0df89e312e6319c0f48ce329e6203442584c319f20904683837f19fa20cc1ef8d0108a219cc36e8d129067278c261848b19e233e44de85d9198e0904683837f19fa0cf463f85670aca2cbc3e687e9866e0ad468747c98c0e33dc63f85d9198e142c27e8c1d02ca275c0a2899714910bce4f18cf90f0a341c261837f19fa133401b8d1302021fa43e488511066460417984230e9219cc36b8d04937b26f464d49e3891633c467c823f1889276e28584fd02ca06240b349d78986141c27e8405080e112c8f14943814a26d2245c9d7183a176466389db057e31fc01581e503ee07ec6718cf71a0a014c2fb894319fa0f9424587cf1016075c16682b519e9250e02985d9198e0afc63f802b098645841eb82b50916250c67a49db93ae176466384c30a0e13f468789db03ca07dc0fd8ce319ee34142e5874913c6478c8b084070892112c67c8d07049631124f1cd050bee307402985d9198e33f41f28615115a202c0eb82cd056633d24edc5d9198e276c0fb8cf693b7275c60e8c7f0056176466384c3028a07940fd8ce31a0a014c2fb85cb0e924df467e916107ae3b124ebc5d903f2331a4e8c0412a2927362e789b78bee184a4c5d181093e1f3242ac5fd139917664c589b70bb233dc1028d05040607b460e885519c5265e261899690eb0f9443a485590aa45a24dac5670aa6065a2ecccf90bb226d24e6c4c7098a17749df49bd8702344a2ecc5d904ba338a4cbc3d707ca0f9c67e874b1a01176626185d9132e098c4dbc9b519f1265e67c8997136b08e46784997932e26d467e803918ce0c841328d0a856f0adc0cb49b5936a31144e68809111e130c4db89bd183a0ff41fd92df1a0a4dbc22485f71a1e341c3a486110d561ae4685826519e127360208c1d137b032c06b8c6704c633c24dbc9b5188a34044de8041136d26f66808c451012223c2b184c30aa626f468285f7139a0f5c4ab83b8939b184c30a86a90d6e1ac43a48d071a16343c4dfc5e508c926f626183fd136f036460e49b59012223c40387d30986011c4de8d01136e34141fe9285183a0f5c0168053091626d24dec047098623342258d052b220ee42fb8d0f07ae1d2430a49b789860dfc68380470bee1adc309861107ae1d249b78d0e936b25d463f4997932e130c2ecc5db0baa17642e78cfd1a0e343c682837f188a08ec67886db275e1d746894997836e262e01a803118fe31144bac189193525ce01d84c50992024c7c1496f92de336411a8cc692df091c1168d0692cb321c0a28c2492c3306c0a28c7c92a7320c0a28c1e92a313f49ac494f8b0611824a6c5f92a021a169c0868492872fcc3e7493f81d6074a495c2271d45245e48b892b1cd608d4742492b849608dc81449179d1a40c4119907a9227244c11d824304523f22489c9131cc6089473c4913845608f472a48f591ea2e2a486c6e9097d242e2178d7e921310b46c048fd895212b45d8451f8a3e48da279c4f3112d23ee25284ad175d23d64ef8bec91cf3c846fb81452081238eadd84be865f0cc419748d59c863a1a45dc5770a4e50b497d40a98e1a02a2458c3e51c4522961f283a690eb00bc5ae48738bb63012438c52d24e118fe2bd863e829715f40a5416d892605b2435c5d324f50c563d6831489d315d427446c180421b02430c6432481215e185949c908701b46d547cd8bae1f32050c0a12b551fee67380768f2f14ac90e478d85ee1e5a33ec4a70cf918fe2909200883b1eb431f43f3883a0fca3a1d55b2c111b0600f93b88a9314949c844e58232510224ac287033e0dcc2758ade892305c42bb833b2725122e0a2807a88df160c2c088ca87b314ec3db42a1808e0dfc22b946327410a4e9d190a083431ab4472414b891e4cca0a3cfad028e1abc3598faa828f3dd43558f7282733edc7d486ad1f6903ee554870d155d01de1508077028e03ec09c849103420d2c0a58a070ee202ec96c835512b5052e2c185270526491407992b10296546c486414b92aa226c904858305264914079852725621d142df85ad2596052c1a0848a834301dc0a380fb03420a4ca8d85bf01f61d142d6871d028e0684149819b0272008400d80c90f1a03ec2488147034201dc2df87450b5a1c74149834108de006c0cd8021019204e4386848b01761394a018ed50976) (ReplayFast.packedGroup 6 0xd247618a92a0832d3402a8b68a06b08bc75448bfa84a2f9c5a688bf14d140c61a48b2497af12ec5eb849921912ebe25f8baf09564322761c2e91d850f161e282d511d5401e8d5870328253f5e33990d49f9319cc76a90d49f7f05c4b134fbb836a3e6a7dcca69143e01545404fad8b9247fa2d5c5ab22c93e2e59a870d16753e0e3b68f949e6f08ec79d4eff9d2e3f7c117903c9de700ec90b4ed58cbe199c5f143c78b560f1a769c65f0cce2e1a764cfeb1d4a08bc8254ec58cce3afa761cec306f30dec1bc4ec39f0a0e048594383870a0e0c7cd4e838ee21dd45b8427582420bac13a83708eab1c9c17387549cfb37e40658ee89cf317e40ea93810d0539ae01b91008ea71c343a94957801a255a731d1f522d5395e173958e92af10644ab4e558bb606da721c9d508b51d4e39382e725061d4a71fc35511c938be090827495c30dc48a18ae09b7b1e9c6de4e2599ba519a4f1c71713c51f663c087d8914b17344524e238d62549a416c39710592bee2178afa97db1dfc5f649bf8d8e26fa435c02f10d51b0600a86c0919b011c4664e218d1e1a2434a80770b89050e29581429ba30f5c897479789561e5a1d8c6cb07612d5601a8b549b7b3374a104db580824eea23bc51108ed36ae2e794309b2b124c9904d879046101a192c4691299048e09183249b0b03cc95c4d0f88f61462416c5ad0b7e343a0efc3970732152209dc13b03be0b82089c3130e32497408942d5908a0b52089c71902264ff4189882d269e52e43b24d798d2a328a6afd1d109cd34d620492da9a331cdcacd4d13890201da250c65d0941344630d86f28f7345b433747298a2618bc39487b89a1f319c1cc93ef00ed326631685371931342e9ce8b6697c34af43614b0da822134a088c11116192f7e6239080916f10fc227856e8c1f17cc307462585f61e9c3b2861b0c4a22dc8fc82a297bb46b42784bdb80320044045912c8d3b1a9403b869c97ab049c0cf4bada626494c9fc46bf83ba47e2250c4a10d7d1fc617287f122892e0e8f891d909cd2d2e7498e3f01aa3ad2584d5c709752afe857823d1fbd299e35890788ecf0c1c39b8766933b26749ff49d58cd24b524e9d18f2bd51ca625a808905e115262438076883b12d4b12436f8a2e1414188862f0ed10d4e84083871ed90d161a28b4b06de0d4c1a78abe86a70d145a5835317c254845ed4345883a1ca41a28bdf06a62f845ed940313a50d161a2841d970615241ad8abe868b2f6c1a2889709e236842928489175a10742568bdc868b0d1455f835317c24bfc4e94729868a2afa1a9c353157e1ca45c189d5068e2d2a4eac33d06a62afc3948b8313aa2f7c5ea8a67069a2c248ca870317b615dc8f88d098fee46ac2074bd586a62afc4af8bda93ab2f6c1a98abf0e522e0c4aa8897229a47c41a68b0886df0dbc5c1435393aa0d4c5c149d586be2d2c1b7c33b06dd274e1a08b08933b0a1c46845d1850e49821b7c549157e0dbc1b38be086df0dbc58487710ba11cae0d78f9a8ba3152455f93e9261e2f7c57b8a668a93152458487290ba115265ed872917c22baca01872d14ce2f7c29d8549244a14945d68963133a2f522a4cbdb0e522f8497f889728062f7c5758a6706d62f742a48bad221e1ecc8b7472986c62c243958a6717b6458c394472b97b6456c5ef89f917ba0a1c248872986ba2d2a2e8cbe106df2f6c4e989d50aee174455f93c716960cfc8d9836f0e061eec53345d18ba20d5c5a545d197b615dc9e38361157d0dbe3b8930d0aee14a48d884f1244a225c44c87290e56471c8d587952a4a174431c836e9a0f46fc17291869a0b052c948943c9a0334046828fe704963982682c24704923a82680ceb71ffe09148654cfda9064ca267ace451e5e08dc78e4cf3846e413a167c2cf19ea08b46794cf599ea3f9267dc22d205533e628085030c092fae5f5907289df311c84084ef1d2533de83a8e87046640aa623cc47209e08fc73f4cf5859e089c7e94cf3a08a089483b4ce799ce33c6678822d04723d4a678cf39044e3cda673cf3b19c73d641128f6c910f57bc67188872101338ea0d82271fb933761cb839908fe01da669d3a719a6337411382411f9133767eb82351f7d334e9d3943b048e55c2663ccc719a63a0c1208e9899a7092c11f9070998f41b474b8243215d147e2bc851e997b070c6334caf98ce1bb2655c0391937176c1904c7f9f723eec1138fbc98fb31f48048225201531f611c822d200d319e34c8077195d31462c3961c989740d46258ea704524132625c23f044e39f2623c229044e3aa2495c92b1a42312c1198cf2925724ac67d823f188d24ae114822718a1245e48b8c6718fa08a44954c7d98ce412411f8e7898cf0904121822b1ce12d7604b9566886b12741ce84349227244c5ae4c638a4e1652348c4150d212d765ae8c6304924ec2631ce57046239aa630cb170add311613f80dd01a238ea61acfab1f3e0f7c7d24c1d8b4e4aea60dc6a5097930160b1812b2a61300e16095310326005c41d4bf18ad21e8c2434bed854e1c023f5d65924311d3e44d88851132185c29287eb07ca1d3a0b0c12d035e05825c6c38d27a92d764898fd7206208bc7464b29a38e47a4a6f4b1d8d5a1ad47ba4b0d861e2ca2462c171118a0dc21f5c52d10b6482498c83ea95f7174c01983a495c72b7c0018ecd01a2))) (q (ReplayFast.packedGroup 6 0x3bf23c9c6f30c8619d2394c0d11c351a5670d90810d2a1b9e06e90c88d2b386c8408fef005a1a5486785cf0dce0f5c0db85cf1012223c06895071dfa2c6c86b46e79fde173c70d9081097e1b2486b87ed1a4a541c456880b01a2221c3738efc8d2b177436c8792811b10b4046869503f23fbc86a803b0fe64c1234ac42d011a00ec34a45e1a1aa420411e8fee817b128c47e408d885a05742f087d51c36435439483d703f6433c2e480450fe602c482780931dfa01440f2901d0bee512c8a786a90cc2204c40a90c10fae223c30a808d0d6e4322046c5ef008a11bc0588177011a12ec23388a9017a0be40c94729a2d643040fd90cf0b9201143f980b1209e024c31e8efd0e52034c8644729897e12dc35486d50e52119c86b88ad0be6466a3eac42d0bc2011434ac7f308d5178686a842d1fde178434a46e7aa2609ac80e45e1a1aa3fbc118904f04b6435c2ea8e1b0bc20f5c3ea90c90fe6010c0238f3121821b9c8678b55102d1b9e3f9804721820f5c12d90d70dce12ec233863904b2095477e901d129a5404428c87310191f56118904f04b2034c77e45e1a1aa17542f090c90fe612fc02180471e6243045aa87288bc3096c2f090c10e57011c3f945e18bc2435c86a86ad091210a44358bb110a21bac3ea87f30e56010c79848178d565412395c1f1040a4074859805329411ca635486e70daa433c86b83e52a0910b653890c1085a179c3948afb132e07e45ef472994e2430421685e7143e29c4860872b23c63aa470d8029102e07940fb87288e572a04a57442d94e243042168ea915a60fec864872b03f2036c840472ba1aa1cac7544ad3a1aa3aa4569824321012b4e2168a7121823aa439591e30a62386c01481e503ee28c4394c1190e52407485982b51e621f7c5f990a68e53132c272811921661ca47984a719d522bec5698a7121012b4e57d81f915a52bee57d94ae96371b24a224afb9d521cac86a8fef045e413c12c8efd019e21648644ad39d522b4c84094af14e3090c53890d495a710b4569885907362e6c2014ad39502386c754842d07ae43542e98afb109e22cc11b904f04aa40740fd90cf0bee032c3098efd0d5609cc86b4a819c363aa47f7822f209e096447cc0cb1df922fe12f8efc885b10b445f88f914e317a450fc99717bd26861ef83a491f310b4a5748bf9d5210b4840824321a910b645f8ea9085a23e437090c9019e3bf412c81f91342413a47cc8bf1d5243540fc872a82af05640ab818e885b12fc8648fd71d52057421688fc917f3aa445f88f921aa386c370883691f31aa470d80d921921b9c36a90d7219e386c47c85f30b920f942458a70934308bc7f748bf9c3622fc75448f9a18209248b58fee917f12fc41bc0d921911fb62f3932e8bc30f9c1f090cf0bc243023c9c6710c92221a395c2491fdd1ca60a281008d2b08f4840437984b64c120aec37906b6057227bc3d7096d0de60ae8fc909ee0d0c7dd828b210205e434a831924e64dac39489a12c12430414083788d2b0a043f644f786860a2c84082811555127601d8196878b1a5427d4379970a2e5c1ce8b7884eb1c5c465415d82ba0d841bc815d04ea1274145908105020a2c84084f7078a3bf227bc0d11f3606c45d18b85166e2bd4528927911e223cc8d5920908262e8426f8b970af254649f6449d8e5605721e2c1a91f350de61b3815c85ab3494867427589ee05741bc836704ea0d845b38c0b0eee2e7c4728837236d09d613a90c905aa0f145d742d586f209d486482d5224a09941439080878b127447d42d5894a2e1213ac36706f235ec25f8361143e09d46168f9b034e4a5416a8b6b15ca0a1c3bd42d58e3e0f143bb879305aa23e21e2c3c517cd09d61bc8367143e031c8af8361150209d45b48b25268a303213aca81280a09d492188bf17cd09d613a8ae4917f0dc445f883e950329045408a83280a490a50fc361170a2cdc57a8ba324f223c445fd1ab288520de17382e518122bdc53f44f78976432427b8be3091e2fda27bc4bb219212945eb437983623e6a0aecfc906f20572193c28b126105767dd815d064e13dc1b487370ece47dc0988307106e22fc498c281210122fe12b825d0db6413c17090d5056a08c47f748378e062e1459b8ba314c2237c2be917c89ef27e47dd43279f7614ec19393c106d10c9e498893511ad05767dd815d06d204c445f90410fda05c450f84f71a961ddc9ab8a6104fe20dc148883d064e0dc410a82e303b231ec38f911f01660354068827d2192386c34c8089096d287e5f38055181922fe0ae8aab15aa2b4c54e8663a5de198c47c415d82ba41040b883630fda21e41408bd490f32c2c02a8b248fdb2e1402a8ba082bb3eec7cd8ad315820d8c54e8aab15261c9c173957f21660dc40868acb02ba20fc803915286f30d447e488bf143e0a347cd81b306920de431789890d3e1c0c5ab87ed16d62d345728b4325fe21e428f84df16bd1fb66848a61273a1fb443c8b0b160228bc28f852d00f2047c58d81490b0214cc67e8d849a132f9c54191e70afa34225abd19f0e3e3b0c5b5897d169a2b9488b92ff096621940a58b569d873b0c9ce958b145d3b0e5f38a832c5a479a50fca9d15822b541bc8349152649e447891ab0d3e1c0c2be840e917f0d4450f904102e23e6c0d988bf181a1ddc5089030943f2b4c7cd81b3143e) (q (ReplayFast.packedGroup 6 0x3647c84fc98a6614dc8b04fbb8aae45d2798c55926e53bce25e92e9097d3b0e6f68e15046e36a273ec2cd1a7d25964b28d448a9316fc1cc869d0a91388e81e90af04623f7a47dc4ab11f536167f582312095352e6a590bb07ce383a6a5c3df07c2384a63dcc7b219534966ec8e15046237b2604cc09218934262aa923099fb06247c14cf39df638e41248ed897ef2fdc80c4c7b9fce08c48234c619db208c477149ff898627fa623d0c51fca092474f4c09a08a08c47f24bf79f7a08c48044bdf8cce0d125ebce7d1d092ebe0698ee896df18cc25e4b5b836a3e0a5acc1bf23c12d5e964914092b3062c4ac83e2969b037406b8e9e8917122c70880d51b7123e647c8eca96370cd437f82aa84273bcc10948dd91ba0b82586c045009a118a032c0c900ca45ca57dc28113552b4e27291e2950314042818605279529c64a18c4e943f287c6d480cd1b71287e06880d71c71019603280c8939b03747c849a1835206d247ecd771aba133464348f981a2371a459c23d219522a679d823d1f291a562f985f9202d15261cb85488d0b0f5c1dd448b81ba034477b4469865e3182216c5f90d0a544a1f1c18b030a15ba1bcc1c308122c5a0aec1451e3102361f1815d06f21b2c32180051fde0de40ae83e3011a122c827903504c240747f782671dfa218486785f7085a2d648a74379811a0f8c0ae90d508d2433c1bc86951d5120de1248ea886f30de47f7883703f2386a41bc3791fde098480e88a9219220dc0fb90b29153108c2258875218120de02985f716de0f9c45688b310161f4ca8694a1059a3cc415990a688d3057423483e28d2b096c679448b87c6096c0ae4469a1aa07ec1bc8fee82bb0f8c046842321ae11a40ae81f91c361a5486788a9203a122c75488752182112441b448b8be6386c211845108ae43248608d250d6217342458a0c91530f8c0f2815c8d2b0f8c0fd815d88d2435c1f1808d1fde1a54867815d203a22a477e8259209e08bc754845108ae10b486490c1109e1ac41ef88b3139922a67f78695219e057480e85cf08d2435c0469501101a212c2168ea900620c82216c5cf0846114422b90c9218200e44d0415da1ae1a548678fef0b9e11a41f1808d084610b4827822f1d52114422b90c9218200e41ef83a5109222340ae46959fde11a486b83e3011a108c0f8901d0d2a413c1178ea908a2115c86490c110e6081c70d48738bb600e402983e116b653e234ac3e308d21b6c32491ee88d3435c1f1808d21aa11a4439904f04621a52439c1f921aa18e47f785d504923aa412c82551dfa407410390cf0d5622a486085e180720c82234d0d721aa0f8c04684231c361784439904f046e3aa40fd90cf0b921aac23481fb219e112c0f290c9203a22ae1f3949090e7386c86a863907c602342118255203a22ac86785c90d5611a44548ea910e623e2455c1fb07c5178670d8fef0bc222ac80e48a98896096445490c89157435c86a8231209e00b42ea887306423bf2439c25907c5178686a8fef046210b482744699c3611a4860442d84aa0f8e046842321020f8c21685e1219221cc45590cf03d2407447e90c108ae036c75448fd8bee1af42e683df11f9265e2fb88fd8c2622b4457880b1096075445fc001074921ce43985e1219210b4840808d1fde22ac86786bd295e221c136827308ae407477e90c107be36aa455c42d10c221ce2f090c9085a0f8c840808d0846435c66e86b510e606fc01f8201219e1bcc0f4901d27d6413c5ef864108ae0c948608efd0b9a0f7c02e80932a0e009408388af27b23cc2439cd7b1afa52bc3c9888690b35934a83479388b21114373c32f10491786216808d08a23aa484094e5085a0234228908104de311a216c42d219242042f0846b04e6035477e45e18dce10b4864908121aa433c35c85e107c6435c31c846b03d24074192826f1df910b686a86e7210217841f1808d085a113c21f879304e211aa3c9d0d5219e172484086b921ae1bb431c81e908d607f404b90d7203a433c6bd8d7d216609bc77e9429129a0cbc3a2937f08ce088c15f94692b4d1b9e2f0820107c7420470d83e30dce0234228870981ae3aa21f1d08121aa0f8c216c2431d510f8e86a842d1c36420423586e71c36023422583e321ae09cc0688efc87c743042e98e1b011a108c1f190cf08d33494506964d102d0f8e31c86af005e174c1c7808d084607fc0f590b3203a06e4a8985f9101a205445587e1109622441d283a90d061c241f1857b21b22c3415a81451e32429a216ce1b011a1784a57908108a21b9a0aece23117d02360ae842d08d2023234ac1f91fdd11a63c98695007602c45cd90cf01261fcc827885908d21b2c3394469a1923bf486b86b108d219044a681ef2039216642c87938d2a21cc10090cf03d240742f4803b0fe602c482780930ce63bf435494f3102a22443c98201219e17a4a6987d72182435c2e6911b2896119c27b48738d2a00ec3f988868d2b1a5443981fb0bd207948678f6521ae216486486b121ae407402287f30162413c049864111530c9477e48739fde22a486785cf10e6432470d86951af635f447e8403008e179c2379183260123f61f380bd0fda23ec36590c121ae17cc30988af1096128c50648a997361a52439c8590d291f56a5894888d2b1f5434a47d78d924cea3eac045210202c404987298e52) (ReplayFast.packedGroup 6 0x6140718cdd02fe1a643dc40e380ee1634667839526a648c468681b3098a0e641f1876f030a160c05285c3091212c42578afb123a05442a480b3125a038c49cc9a3135646549f1896881c72bec07194ed12f9038e57d80e329da25e2071c51d0ae6038a496c92d126a24e405a8920923b06cc1ca935306ba40dc91b933f123a24b449e851d0ae6506291bc95b140e423e19f877aa06f268c004892295f70a1457d446ba11e11ac81b8235213948c600980230b8646dc8af521d85560b122ccd2010b31486e03b84b122df1a6466e5121882e45b422d483b8b064d7c0c985bf10760c0a7dfd353021e1604261858f02f21df46e0819693a7149c4e989549a73261c08685830d824dd44d8489f913e13c2636c0d101ba31b24c2c44b2bb10dc669c83708bf704642c0853526a60c2c94781b310ae51841ca8163130a473216bc1cd237105be28e85731f7d03de18886292785016e3b8852309820b9416b87892242480c96c805b0bf603d407b816f2c2a53f2879c347061a1ea408681b3244e14ec1c581f91809103eaf8840ea1cf45bc97748c58aee0cec4624be18e061e145f050998aee5742239c4970a5211cc9285095a402165a778c27f1de23d0a847c46b044e09048324fcda60e423c80282351f99423e116824720c9413624c849316f52f665ec909f21f21af48784f619ec2422c84986ad21293d867b086b70d6242627b0d08f21193d0e87386b50d7643ca778c6b30d7a43aa76dcaa505f22e2276bc2351dad38f671e8e3304963b6a71ec247048a38f2720c2271c8213347394385847e08cc78d84cd20550d4e1c2838706a63bbe777823924753bbe79c82411e853926125909c9153393472782391c910d4e4548352957f2afc83644e1856a1382770cf6129324132685c25b04b2077a3e0c7c115a12f8e2aa928697931cb428e942e94231884ab648fb9de23bbc1668ee08a83150450847c19a16302a05ec0bd11f62f2424f8be2886b10d49fd87c09f7f19744f794888b17162c7df91e6a42f1adc83c520f8c42565a905cd9f1b061334649449b8102126a076c2c901da0b0a900c5750ae60d128fbc9fd158547d608c818ea37f128c8df51dfa80623928ecc52309a5475e39187710e1a55dc78651d1824e483c90c4e638a52047c905945e89c30acc73184e0a3931c54a8451c5848641da8e0c6430d4d46fe2568ac28a9316b42a44893807e00f416441118a6a224c0889492a3731c5c16451878952588a8b2d16109b20b0a892c4971721445e0e2926aa11f1aac8474ec18966100a74dceb91d361d247604383a6fe42ca1a9c38306a542d62bb91869c1b501489248ab8d6222aa6acc041216927ae2f989ea937b35644de4c7f85d2459240bc5c9102d1fb622b87ec905b170c4164c03a48a300a602ce0d18091d6e3ad911693d71aac4f54c7d98fa31fa53eca7d23c546de063807726c946ce25a9456a3631c3431251ad892e2e020c8c583032205449754b2991be2ca4474519f8ab2495a69cc83d260645348e385430a8234e28cec4df14892eb62bb8baca3370c4438b93ce8d7f1e9c3998311231a18bc8ef871726ba1e8c35f51978a3a2b3284dcf25210e133484d51958a3a548a8c7c4cd1edd2f7638186248e7f15dc5ee46258aee463a17dc7a705f61cfc312925d2a910a8e38982a2a31f4d9c207518d8f4e4fb28c4c2e706e12dce29482e5232613c238dc71b09cd1d4e25484a316e514862908752a30f51f44aa47978eda3ed20a1c4ab00f2221442d920902861e5a8c2c6671d79460e101876aa2fb45441378486886f4a4421b415d805605728bacd831b3210bc62e4ec581563b1289dd13b11d136563b88a81a2ea0dda35fc6bf150113461e184930b0e14bc08f80bb264a3654979874709a119962bd866491bb5524a7f88dca2f702c498080930a1645028bad657107d1a8e351946a89f314bc17581252afe23a427c93b68d374e940db45898b121a6a8b9cf790e923dca8b8c1451b8945be3bb951ca23746ac88d51658e4e4a5a0cfc65f0506543c0cf85432b5d456e183928a90c7218c96b513b90da4ef252fca2100b22a12475d2d72522052a3c4c5890e5a4c4490c4773a87a297c47546658afa0d121f4c2eb06ee21049048885107e46ac30b852f0e1a15ec8ce8f0d22360fa43c495c1099e03dc39287210ee644ec33292b69b47035406d8da29c6f036471b511b8af6585a6a5cd4b223544d62d39134a28b131c1f15143a57e48148cf51358b6219d2898cee3045e3b62887d10f1b51229601788a4a25f123c2518b8ea25304ac9a7512594a20ba457a511fa3da478288dd0c31c220f9485c510f9bda08bc6ec51019cd23a846d488751d393a167429101221d05ee1148e9e826704cc0bd4d13872e0e646894e859d0a38e2818c5dd2061443e77480cf20ed3a1674280d51d3d441e00a93f4a203036c0668ef6a1f7334468f823b189d42ee049930a975f2ebc0c74ea79c8a3a742668ea6a14f3a1406c9076a06348b4818506f8a16059251ac2f3146a313a827cfe71d4208bc823504d9ec2393a5ebc0ad235e4d7a5d7c19702e606d2245c48b175e37e250fca1f17ad410631c8e78a06b3bec1158ee2a06355cc3d2501d80f2371a5d7cbaf20ed23e647c8f6c8cef0f9433b8a0ca00f4114a518e9e91df0f5c25f405f80be23ba7ebcdc71c9e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c0c88981690732246c1a08920873305fc29380b506960e54180870302d2226c442911305f2546c1a48944869725540bfc0e3016a0e549a994c10b02245428d85311406272c2bb811906021c0c0bf89af09e2226445191ab0fba47744c192a92a3602940da8b03105a0a1c504417f872a02d418087030232038c50194c10a36160400980212bb624ec0b489832552546c04280b082d30cf431240b581c601dc1cc80b502d205fc1a589af1336264c38684e9131e2ffc05a834b01c626bc4cd870d02fe264c2df85ad0e3a16ec33687b7240e26aa1a5c17f02d20d2c416871b01c6277499889288697038c05a87b70b5a05fc2dd866d27ee28aa1a3c1af2315077e3ea84a082ff486c2dd85ad0cde038c05a87b700ee16d42d6834b03be05fc2578635098a0d1c9b189ae898b2bec87b9097219e08d468590608697038c05a87b70b7e16b438e90ff15f642846859067046a43620b4c0e3016a16fc2d6871d14061ffc1a58a010f6e05a432f90fe82d305a41a5d21b069502d605a80e101c6280c3ff85bf0b5a1c7403b85bb0b6a131490d866f02fe12bc87a44c5816a0d2e07080e314061ffc2df85ad0e3a004c2dd802113b202c433a80ab1d79038632f86671402486c4ec40b58b7616b4279866f01c6004c01080b50f5e038405893f70a9103862dd85ad0cde16fc071871d00ee0e542da801b098a02940bf8489095e18d407090ff21c643dc0ef834713ee272c26683e51e6a38b408692f4868f18342ae41df81c61fd450440e181c6197c5078a0913e6272439188bb0fea4f543a786791132228c0ef91ab0fba02cc940824101c102d62dd85ad09e619bc0718077068e05fc1a58489095e02d432f8a0913e625fc9ea8775067a446c44c40b58aee038c05a8a0913e625fc3fa93d50eea27ba05ac0e30b1627dc05a89828b1715dc2938595113246ac535957d12d90d1e2798021002602c42dd85ad0cde008c00d8289122e0d1cab345499d7e435411f8289213913ce2d68077002616ec01183970042006c27993d3016219d41a39567051e245a279c07707322ffc90d858b002616ec01085ad016219d42a480e3072a27dc27989dc8a93008400980b101c6496c2bb85bf0b5a1c7400d84a90b2a22648d58549068a27843868c810ee21c8c940874f0f0e03cc1258db129a2022a2a4c8670b5a16ec33a8021002602c403b8399072e02ac33385491d8a4ef4b0986e3251e3adc98b83e51b5d162e2df80e30b5a1c7400985bb0042272c2ae921b016219d44dc80ab230915268b7807689e702ac9954427814a462a1c4cfcd05eb334c1c4924e823b0bd415540e581c6186450140e3823a486c2a484f301ca268c08e87db138e038c009801b011601dc2df85c30b5a27642138a071af238843be81df12fa268419d901c884f15f42a484f301ca04743ed89c701c6004c00d808b0ff6268c03c849f0f7a1dc41ca86dd105a24d40da91e51b92305c6e7895b06aa109c2c5897c89e71e5407280e30026006c08e87db0116152427988a7105a06d4b038926914f1524294879509e213cc45187dd023a1f6c07280e3105a10be03b8399072e584c05980130036022c1ca81b5124e01e4254921b2442037c6e489290dba10bc6e747958f2a04743ed854900ee0e641cb89cf0952531444b914d114e584c059882d2bf624f2453c0e50f2a04743ed89cf0a92038c009801b01161fee45396068f2b15dc0718013003604743ed808b0a92039403b85bf0b8616b43d38d790ff638843be848903be02cc4d09275112e4534afd87952c0e249c4b6836522c6252a453c82d03691f6e03b839519311e56416892289e714a49718c6b11ee1e5433c8cdd03be122405984f30b35152607180e5120a24442a489f5123115260718077023a039448885770a9223fc0da83990b7e170c1cb85ad0f4e229c6bc8e211982241c3be83630ff2240c4809389112d1526416811c82c71dc4683411d8b7616b43378163098a03942a48c2d0026047457d83950046008400d84bf0c664d040fc89172ace0d749fb87b3213913162c1952c82c701dc686817f095e137c07287db098a058c1a58939067e3e0a262c0130b0601dc2c68399098a008c010801b12391f6e6868583072a570c3ed491d865e559a3edc0e301ca06d41b380770b1a05461ad81508edf4274840870f848e3f72072c289002616ec01080e50e1e02c495089168e1f039403b858d00260e642dd85bf098a008c010801b0b0654b438787a90686559c3c183e319491c3e1a180e50b0654b403b858d073216ec2df84c506a21e0c1f194ca81cb16ec2d68675243619ba071c0e501c6462a072c1b301c60434b068313072a4d4c03b83990b7616b407285832a5a1174258866e81cb038c2dd85ad0cea03942a4cd1319ba09cc1338916823b1a0468588c081cb12242d685bb0cea038c03b858d199e1c3c25f8d790c5e1a6414581df122e02cc135821100da0394140952e81cb03943ed889d0b3248dc4d140e39a1a486c07189410239058e3d98796823b0c4c03b8d0d0b7616b4337817f09120e549a992310a7624b4009801b00462d7407185830b1a333c2a4815102d6061c0af8163023a300c0fc8b110ede0a14500476f850a32fc4f945498b7616b4337835115f601dc2c68ccf0026043499c8c0303f22c42071c0771a1a160c2c684c50b5a) (q (ReplayFast.packedGroup 6 0x19d246bc0f1004920ee2e489b6906b311471d80cb1d111f062f484648d8735ec62e823f1a75166e36194b10b351ea67b08ef10d723d0a3cac6ef0de218bc3d8478b8c0a16b2343c7b109dd18ee2e683df0be6593a2b8c7950dd9155e8f586748247048c510855706ce2a1a091c15f0246155c1a88a868247066c2ab8a8714a606d49988a5f09be29e4091835d1485048e88588992356225c41a914d02e20cec9e491a90eea2314091887c8aaf15c42ab8a428ae315c452985fb14420d546a988e48bf7155c1ad8a428aaf057c2fd855714f117ee2b8863b14a515c60af834f144215dc9e3834314850bfe0af82ff0ae20d8456645718aee4f1c1aa8b6085ff16042ab82ff27e61c0c59187710aee2ca49cb878b067e2e922abc4df272e2a12288cb8713fa2e921b9c1c5037e043418982c082bf0dcc472834902bd0dce0af834302be0d3c1a887c0832346dc459415f973e057c1aa8b6703222b441b184f518150c5e08f8a3c83230d840afc15f15a206441ad8b66832323945cf8339032229fc172815f15a2492441e91c724f20d9c605419182be2b445cf915f069a098c498415f91ca049c5cf8281147a2d9c0af8373107a4bfc1ae8c0a82bf0cfc5cf40bd862e1ea41a681b3021a33249bb815f025e215c05e8179248a53441858557007619cc3f983370712080415a842e817b215c0d98cc9025e0c5c0af928f007616ec8a383170366057c664812f251e00ec0958b5d0a2a14448ea88e526ee14ec0cd85bb08ee009434381910aaa15c40498673180a08040fc842f2ac607a415a84bf017a507ca4f88fb04fa3b545ef8bfb0cf22f221a6c1ad15ee06b41a787b6835b06b4568430b815e235a0d6c93b155a06cc49b85fb244e4a3c566803b0a3a06b456c87af23b64ed409788e511ae1cb48df9098835b2ab4913928f00760c2c08685fb036624dc1a690f3035a01f441d493b86d61edc4a081af129224ec56884df232e25124a4cad1126e1c6c561810d26f6004a4a0c94106d61edc1b38ad1021a0c640af8089157214944a2835d153d25162bb833b136525061b587b282fb05f4012493d8ffe1da249dc1af153d0896179893b044e0894668493b9a3e08b46654939880612d43db493584823ada496c33d16d104760bc8175023924a602181871c164c02493c7e11e31248e72682411ca524864908e81044e39b2490c23f0466409248fc91f047e089c6d2491f9b4e08cc6f5491da15e1d2486548d591aa247484948d5844e090482f438598960e14a9f8ea704523c742669042870b0e1472088d4923b08d4817491b831a2a4248cd0c51fca08f483b491582e2439a488c1452a8201ea483ceef1f2a3cec11e8f6c920b193c2d64013802634e2060c01301810446009811085f7004c17d46bf80261afa46ec01311b9240e00990309203004c8a148ff8026447a46bc01317ad22ee0098b5886f3004c1bc48b380262d5a453c0131a6920de0098e42905b004c4ea47ff802648123adc0130eb51fee00992c88237004c08d4477802611da3fac0132685045e00981168fb7004c8bb47d58026488a3cac0132ae5192e009864a8f1b004c644474f80261e32315c0130c5519b6009935e8c6b004c46b4619802647822e8c013235d1716009922c8b87004c8fc45bf8026455a2ddc013226d102600984088b6b004c89f45ad80261712012c013004910d643386170869162e8d092788abb16bc92f416789fa142c0b345498a923ffc116905e8a93091c11a8fc68697311c1a582470496397a28dc51b1fce22cc83c451b8a3608e412390928a373ffc1208fd489e7424c83c824b1d1513ae11a902a898b2b2c02a8c0089433fb480182411fb510be29d876887db14242878e0a8733348c9498c82872f3f2c1228e7a872b0e547f78e67049640121cac395106e43521cac247048a3afa1a5cff9048a3aca1a0c03502010c06333865f169d077e66a8cd70add06b68fb8ad682ff40bc73b823f208d05a63b68fa482a315dc0cf828309d64d2a0a6c91f26622602072c5d11475038e3be945081c31d843d840b5838606fca1b40778026070c9f84023848a3f1a010c529023e0b94969814c802701dc416801280370cec3124013816a0e549a980130036038ca6085310116008c010817f036a0394070898f120a521403c894921da374a070c021016a0e549a9817f004603944aa88a30fba06d4009801b298214c4045807700b223fc493842f2c0d01de05a839526a6008c01080b501c61edc03b94c1016a038c1ca80130b6a16b400d851b0a62022c05e8635097e43a486f8e2919ba364c1f286791372272414381de80ef038c01087b70b5a008c2dd866d016a268c4c989ab253a06b425f4023804202d403b83ed004606d406380b50afe01dc01083ed004606d458981730b1a0e5c5f88150804716b42da80b501c65304298921b0c6a008c1ca83ed0026006c0458505004205fc07091411f5e3e846e98d9307ca263c998892681c3486c01180210b7616b43378afb1ef609643cb402381c6008403b83970f6e4f4c3d84021804202d40718395002616ec2da85ad00364d4ca60834f01c2244429880e5138e486c045866f0c6a364c03c8e2a804305fc05a839526a60d3c01088ff05f2149c180951b0e0605a44814021816a0d3c1a5889b110a05fc29383950026008c010801b0602) (ReplayFast.packedGroup 6 0xa36339828d05e924ce11f8bea8a1f24cc87d42f585ea2b0c32483c70cea17a42f283490a1d0bd660c82f5295e0bd460c838711513066a1c8ac2982f0e040c74bf38be617e483c81eb201505fe0bf8233045241e2561c2f515862fcc1c084ee97e72b0c19147df97e61f7c0ae4c13982608bc1198f1298273c741228f10981733dc114823f2085302667b82271ce530066008e7a950b39dc5428ea098033a3c1138ea48b7b16f433a4adf99be33842b74933989208e461f49298d66431a3d5d077048a3f4a287c2c30652529a0bdd04502f641da1cbcec9072e08cc1168e64862b377c1168df285eb0c2433983bf05ea0e04144832285eb0efc17a911700160c5402294d50b760a3c49984ff8316191432384ff1af635f48b644ffaad20cb61f182f3044e34ea18ac2f50592062493b430d85e6089c69342f58bca0f1c33986750c8e191417a81890086061c0c692cb12a21eb410993010716143c5cd876a85eb179433a86450c920bd4ad384c30b020c3405e80450702064c2b09300861b179433a82f52b4e130c32286470c9219cc14789332ad60f8a17ac6450c8e19cc3d6821305ea0f8c18a42f589fe143cad8421389fa1424ad840bd861a084c05e82f50dba0a2419686d7059e1eac4df89290702546a543c1e30c0924a6a1b913508ae11642db85b30b6208942a887831c1624a426e8185015e19b428085030c0a019c0308ade861b0bd405e87ad065a17941448225286e154438e8a870df6116449483092c31084e14482f5017a0cb411285510426179418689e78cea16048b6430d82320c32109c28905ea02f41968225286e15442ac856d1252084c186c5e50cd21d6c18482c0842750dc0c28322817b0a24a1b82f5065a19cc96e8645261230041128551125202f418693af28ca44641bd8212861b0bd41968289286e4b7432282250aa2300449486730bca30441868185015e0d2460140bd851250dc3398451059e115c60089bf13ce4ebc05e875d295a0b7635e86b105b90cb6144830905ea50dc6048c01044a154416489290ada1e7460895fd065a0b0a16ec2dd181641f2608cc010f71302e1168fd898131eac1448225286e154417a830905920b0c0c68187125245b41968978980b0cb41958e0a980311643394bff815e2fee056802490af215c5484a7994f23a5a566c6b70d622b325fad0af046e3a5a5f8c3e5141a00bc7254bef9c56384c11a8df297bf32c460c8cb5195a32ec4dcc6b113712f5e1e980c509012f262c194e728e605dc21c4b9f9eba3e441168f3e96cf05e40ba921c96b30124022818e96af3cfc7d282471f21280e28585070992280a5a7c5010a0a01aa594c17917ea15ba588cee718c2091c5884b2398122c8c11a82471f892c8e82d822d1ff12c4e6ea82351bc12c4676b8ee696073acc119905a959744c45654afb807218ea561c28d0ce52a462c1830b1521008e827802304662b0a570cfc11cde091481e4ad1a0c643441169000959b3aec868824520012b2e71a8e33045a38e2561c22d1cc12a462dd81948a93152463d4a87878e57d2542c2271d1529fe11a8ebe94f339bc1168e588047008c73b4a6b9c7a33ca52fc01d001e02c2529c4592489290e8408e491d2528f67cd8fb5048e3d12045c05d0115264e0c99603032917062e089928c771ac431d493da22e24f251dcdb5231528ae2bd91d6920b070c48242d786220b5a3c4c04521751d6e0e286fd0b59151e022845701610e461758ae0833f0cfc0cf41bd8eb21d6a02dc5230a8e0b948e88391037a016a2a3d2030a8e1e22193c33f064d28862d781bf0b7a19d466948b384de22ca507c2f3141e089c11a8d2e941f347c1158d6c86eb38bc1ba4a0ba86e1b7c34049d593aa37ea504c69308111f9e3f388ac940f04d40124a0380d60092500c7bf22a216a463249f787be0f9c6f7822d1bb527ce71189f31f82091c81f49f3845a08d47f044d1867e0cf45998b3b152e2cbc2688a3693c327846658cd9048233424f0c9e10472091c69749e19ada08f468f496f92de0bcc6b6823119a126de6758ced0f0a33a24a0c941136e38c406d8ec6936f03548e7496995be3dc476680d11b95127624e8003136e25a24c9c61917d925a64b48db692b712743de8969132636da41ac9e12119127641a895a81174bd424e808a93df0454083802493bb27bc4f989dd1bad27ce11e82411bb127be7008de1047238524f0c2471fa527761238df893b308e47f949d58472376a4e7c2391fe122a64e788a9047e3cda4e7c8a91eda091479c49cb8bba19d24e4c107022a01da4e3ceb304823a2210cc641012208624dcc02f0c7526de4c98c45000526be6088c130add26ae6108c1f0add268e6958d2d0add266e27e906e932731146d149058bfa24124c7cb3b166e0be454b49838e6e10ba4c0cf55059a3d5a4bfc97f0d6a1aec87e497fa1de1abc878497d863210ba4bcc6ff0f0525b684483df2121123e1a284a3091e2fba4b4c0d5019e369a41ac0d31069256e71d80dd1c6d240e36286d71205252e2518344929314ec8cc4945889a47ea4a0cf711ca20334766493b894a24ec50544a5894612940af493b928224ecaf684ad170d24ee49d91249283057c5c295ed1275054e0a981b4927712b424c8b8e926f03049b0490b907a20fc8a691c7235646f448544c5898a0d1247dd16d0bce))) (q (ReplayFast.packedGroup 6 0x132416282ab0ab6079428581f902ce158c2838263090201ac3a7849a8d87059c4da45d982ce06840fc85e9037e159c2b284c70a0e14242a98197008a07ec0f283fd0c0a17642d68337056a1b0a1fecf65015a0ff2361c55302ce159c0cb81a103ca01140fc84c3000e45840df85630a0e190c1318a03090e1b0424d855b8dbe482a24dc4c3000e458425c8bab1afe32342668d8882cf068402482bf0566126c0c4807703ee07e40b3850909fa07ec3b481e50bd2001c14486c30aca156c28385530ce619d436f86e125fa35ec8bd84d08d8707e40df8451015a280c133842303f2130c003916117bd126e0df81a103f201240f2849b04c6028e2b385630145126e0f281fb0a0e14242ec825b0c0906860d082b30935028e0518a028937159c2a981970986001c8b081a1056a23f424d8235043e0bca24dc1a10986001c8b082b3056a24220d0c1a10936095c17941a180ee06821fec2631405068610f82f303420afc18e82350fad0c7628484fd03ee07ec3b4821f05e6130c6a08d6d1b2e0c7419f82891f15068610f82f303f607dc261800722c207e44cd83fd1b02353c6488d411b1a30c41f2814503420c7451c43fd846a068210fc045037e095404b825903f2280a0d0c1fb03ee130c00391610a12142c6a28d5d1a7e359c0fc81e5221a30944b282e119d20f941668a2882770e3c01b88a5253e212203bc5670aca551a003c00703ee001c09d81fd03fe079c4eb81a100ed04ee15c8007800e013426185ef037e141c27e83fd027629f40fd81f913ae131c283850909360bcc12c825b1406181410f85ac8937311c6b68237189d04ee1fe8007009a130c8f181bf0ac613242a9849b106604ec10883fb0102118404b80248277126c09d86330c6230fa24dc3fd0343001c261837f0a0e1424419885527d61b0c2ec413b87fa130c00391e30bde06fc26385070a120a24419813b10aa4fac4168cbd0c0904ee003813b051220cc3f4850b14ea013426191e30bde06fc26384c909fa01dc2258097004a126c04081a10c622414b1e8c2d0f0a34bc6488c3113ca0514091413b8512142400383fd009a130c8f181bf0ac6131c26485070aa620cc09d821107f60204012809708c24fac41686c38c0a1b1c361413b800e1fa4284850b07fa0acc17082bf0c622154b1e89b70276197c3c28e7d11c904ee09d8d2e87fb130c00391e30a0e13f40f281eb03d2275c203844900ee1f2415f8ae118b1068600384c307fa0aec2f784c7057e215415a863103f620cc4828c2d128606846974943848204ea03bc7c900ee29c242ac507098613f40038a7d1066188c2ec483389860bcc507837f17d51fa668d8d45098609043f4837f1a9d1fa66a2823f189904ee003827f009a130c8f185ef037e131c264850909fa353c6a08a0f0f9231642258097004a04ec24d863103d6241467589e5106506860038657009a130c8f185ef037e131c264850909fa283c3e48c490896025c69380250276126c31881eb120a4bdc0d08d328faf0624653400798b6001a191c7c9189e01de62c82411891001e28484fd000e0ae415f87d70a0e0ffc202832317d60bcc02487e909920734aec81e900ee30643e489430bb11f2642a87c91a3d215611f824b1a5d1f5e1918beb05e6001c02487e9037e131c28384fd0402178c48284010c62158c26484bb01822c22191c50709fa315c00387e9031256cc19140078fd2159c2b285070a12142c27e8007056a0aec42a87d7080a44e44ba89b5188a07ec1798337141e346c68b81eb0c660a344a9831d05c2291472b8a36988f08d41198c5892eb1f5c27e8507080a21540fd8d1e8faf001c4ba81f90bda1fa40df85070a1213f410081e907fe1f5c30285d905e62fac4b9827c92eb21540fc8d1f1a5e283c1258c451891215600382b510aa311c1798c65037e25cc0dd8227040207a46438d5d1ace34fc6378ce9006e0e3c075809112ea53ca632cc4705e609fc5f54c478ace154c622819692871f5c302485592861fa428384fd080a100442a8c4514e2311c1208c58988f1b64a5b485589fa141c2008405128609fc0df8c47189e283c42a878915cd31862b385530325001e62d8007136a31141798d37044e35da62dc50709fa315e0fd81f90809001e1eb8c570732320c69187cd006e2124426880b0fca320c08080ff000e03ac68b82ad1a36254c10081e91a5653c46724c57936a315c0df850709fa316c2008d6312e603546374c5b988a01143f48a0f264617a43eb8c6f01a209f40f48c2498af26d46228c47844e0bca622c7e92b65123e2478d8a98430ab43b44ae1989e1e1462d47e98ace154c3f4819715c206fc0228451184208040f581fb141e025c6214c2d933635b468f89651ae61abc0914c2195c2114402281bf0992141c27e840503f2283c04b95d900491fa602481bf0ac6154c3f48463015a27bc6108c2d040207ac621c26f140530fe3db8c3b9b3235ec1208d3a985b13f42b185530fd2118c0df80ad2bb227ba610c4fd141e07ecaec47e985660ae415f8ae1037e131c28384fd08a21fa4202862b294a192460fcbeb05e51fa65708451096a07e45f587e89833316c6298c4d1892310c62b8c3b0bae1d24142942897d72fac627822718912fae11982291a3d2b8628384fd080208041ff4ac383f61daa53cca7904662b8217ac22d187d) (q (ReplayFast.packedGroup 6 0x329414680ef08ae11440008f6d19c63cec7c88f7d1f1e0c247c289cd1b8e08040f48f931e9617341ef86bd0bee0b343f3861280030a24652828d08460adc228845701de33c41848001044e3d747ad81d101ba370a0e8c20103d23d7c7a385cd07be1af42fb89810c2622b4457880b109622fc0eb40018512329415b828d0846114422b8f6f1ee2074435486d70d8e3dcc7bb85cd07be17cc31d89b90c2600046e288ad03d2202c0ea8f4883a30a2464f8ca5056e0c247b58ca10bd201140df8c1103a208040f48f4904ee276c7634277851232940778f69059a3dcc2fb828d056e11447b884571ede0f7c2e68f5306d6512c8a786b110223ddc41889bf22e60bba0e8c28919420adc65285e9193e30440b5828d08a23dc41848f6b01de514c22b8f6f1ed2108c6e283e104ee07ac7a482cd00a600bc211836b06860d3c1a481d1151220344089159109620c4572889529760e8c3f782ec84ef37147b98211137209dc7bb42b785120adc2bfc57f0f8608fc1198f528f871f8c7b6457f8f86393215bc28905562f2414642ab85563e547ba823f1ca50aae155824b12450aae7b682431c9d04762dd89b713dd03be08e857f01de071415b809506120a240bc8045004a12841a481db055616ac36b86c7162754ac10843d58dae1b1c1ea882c8aff047415b828d08b20acc1c08192856f04741598c16823b0a2408e80bd286e230432484a1051a179496e875b0f5a30742bf82b6817b0e0405e433381de0ccc1a482aa817b0a2405e8353877e241a08ec0bd17560d4c1468583104a0a9c5ef811d16252f7e1c3955897570d4c250828d0702539a58fc825066a382a589c329162512862b685610ace1564199940e855f1284a03411d855e49140c987bf0b7204721a9c353163d2e4e3be8b1689431284123823d20fd2c7e1448cd306520a2466988c10f7e16e4589c349294d14ce299959a95c316346874ad18a5248323c5c507098e1e2a561d12f1709260e8bf88fa8aab15542c18b0890bf0a2c3774543860e260a2a0c85f0a861502453c1790b06229a53ec02b005e391a53dca7b1d7e09047544a7b848608fc86a4a7985b6540a53bc09722a22c5c1f14913922608f41208fea9227434411c9000813b0274049891292c3108c4b04a718b1e0d74a074a5b86ba20924f2c28b195d25fe4bf909d213e1ab484843198a760c6490747838c8a1e0a4edc05d0b7524660df81c319a520d648c8835048208e47fc47ab8f563a224ebd04d172212ac5ba49b7815a539a4d7c58324a90c2e06095e70049042e1858a910216063a4cdcc0b181125d60608e2492cb2b442878235048e3f2a4b0cfa11f5e374c43a8f5092a734945898247045a37d24a1c6e90dbe0d2a484cb8101762a9242acedb17091fa68648ffd048a3ad23ebc699018e12123e4c6e907291e1611a878520cd1d3e19f8b928e57062ca5946c39416526a307c33d131d176619f84a68b37112c395450f9b0a2b42217d34f0a2e10ba285c24518b912e653c8efe894f461c908449b8936129c11b824b2079129e737823517e9126e81f8e99046642ba247d0cb10ea42f2243c383085608d4830442b959e43fc3a490f6885307dc56143fd840e460a18ed0751bf241e443a900a85c3143c87d823f048a332a10fc31123d9084e19d8f9a83430174012416785ce4a62051c56700be16ea03bc07d0049000e14481f9014607dc4ed80a300ee07ec02281bf03120684001823505e6095404b82591405000e0518077031207ec001816703ee130c00391611b02353c6c68c3119220f940a28a5a8343059c0fb84c3000e45846ae8c2512ca359c1f28a5a80ef028c0018c61057e0acc03b831d043e1db2051c5670aa6065c0fc80490986001c8b081670006084c2b1855308c60d140d081bf099212e406085630006154c261800722c2118c0b383450342084c25c81bf0a0e121c130825b0145084e26185630aa6118c1a281a10dd245d20d0c42b18a631642148c548007000c36d85090dbe141c2b186e10d9611fc0b384c3000e45840df84c70aa607943028837091d000e00181f7034207ec6a641a183ee0b840fc8c230986001c8b08d470bd2059c0df85670ac6141c2a983e51782065c02281e504260ff423f929b1a91000e17081f902ce130c00391610936000c0d0814519160f944528b7710920794172880b21ba25820d0c1f703f2266c0b384c3000e45842b3855314ee296c0918197094e0f941098d7e80070b840d081f90bd2130c00391610ace15942b185531852309460a803727d619cc23287b705e6108c61987450466183c4d782130005126e0fc849b03f630ba24dc1f703f20b844cd8167098607ec6478d67028a0cfc52742e1834207dc28484fd057e07ec3b487b68343059c0fb84c30a12142c24d81a11aae0afc0fd81e50566367c6c88cef05c2350c3a482cd163d126e0fb850909fa2b0a0d0c1f703f2266c13f865702ce130c003916113e2324c61b8d83093629ec53b8a5b024618341f0859a82cf068436182130512059a2adcc930937355c0a28c36842717a400385630a0e11443c486e11eca48a20b3c6c3034217a40fb81670ace154c24d8213032606840f2804503ee07e40b3899b0986001c8b081bf099206d48db8a0325ce19ca109c4c709861b7c109871c893706842ec81f702ce130c0039161098e) (ReplayFast.packedGroup 6 0xb44869403180ba3fa40db80311d4606244e4924e85a30f5c1ef84d9217907b6168907b218a002c19282591fd2002c12f9019005a4124340834103da08148574341aa26204c3e9864100a601ec24984ab08590c967f4802d218a19e486591110b9e17cc1f3945c85a30374862424f9caa42f20f6c1451e5e06247ca400b801641ec77d81ed01aa43120f6c00b03da09a466941ed8fb6002c6698efb1fd240642cd8cab2179002e33c81ed1c2a1f6c13f80a51df63fa46b58d6f0406002c0f78207215e4314888901921960c9402b85cf0c6e19048ff8dab2092093c295874707b61efc40f885305160b4471f400b83da38543ed8efb1fd2081c86581ef0b9e40642f0800b1ab20d022f0cefb20321f6c7f4844b0683178485e41ed80da1f6c70a8efb01a643147f4802d03da07c44669019193642f20f6cfe91df61f6c70a80d31f2a062479790c5005a014486585cf0f5e07b48578145036e244440283d707ca1f9485e834109961d2a3d7cfe92196173c70a802d0f5e3bea3edcefb1d461f6c0658e148fb723041038681118209547f490cb0b9e3a8c01887af864240623adc5df0eb51eae15f90d287770d7411141e387ae0f941dd90bc837b06f4a4b40e1857e03840f189b9295d078e15f80e1286e19242f286750b064b74a5782e1188202d43d587a70eb222fc10d8713105a078c4f747ab8c92179433a858325961ec437d8a70837b1eac11c823f1cbd03860de82bf01c219cc96e8551044a1114322891a894f131c11281c30c9216b20dec1bd057e038444341bd857e03842a882250f5e06f425347af8c8a191c48d44a7857e038411285510dae179433a8445094e246c37d92ca894f1d8448d86fb131216b20dec6dd008616dc89a84a7037a062454244a78b66179496540e1838619242f288af0cea114422284590f5e296c36b84570f7e010c15f818703121f6c00087b101c206f43af8a850faa143461e951707fe129a542c5b303c604723d7c7af0b661a4c68892ca8f5f062404b82bf06f21eba0f1c1e307a91e2e284878a8e531ca48404a7f87c6339a53cccdf045a35ea0efc6470c9219140ef95cd18d245b252fcf0722e23daa529cffd219208b482e42dba06a3ba2007c28b14a629fc00782db06ba1ec2007ccd31486025c53f82db14a61ec45c989e1052e246453b915106c6246c16393d7002e003c3368a5e85b7290c1458cd313c20a5c16d835d14f50b6e521828b19a6025c4f0829714fe09bc13886f105b605e41988329116e0b1c02180b085b7025c58b8a7722a22a1448d82c914f204cc16d4a85858e0df448d4a7f94fe0a244604a7f8712025c145829713c22a143f9858314fe061c1a18198950b010c53fc30905910e1e1c3800094a7294c145862f0dde09c46694a538912294c46089430729294e1458a5306220b2216dc2db06524f5a53dca77120d299e1f1890694a706244834a4385162302510c6e50729276e04689db20ca092c73f49db846629fa0a8c33f02a126feaa289b9870200020d0c03b012606824dbc6bb1ef526064c090f921ee1abc84b498197fa427435586b9213d24fe83b8a6720f9140e2819384848f431c1238ffa92473ca478b8f2d0cc23cba45fc2232bba454471348af8bca457242bcbed0b5920c653d8a428f4b44d433a85c30d121e9240dc23f1d711fbe844823f1d5d161e8038b03049608d473a454f83f6206a053c587014e10342a747e78b1e15ba3f1c33d12cd1f0e0e18a208f5f325c48d8c95193e08e4653427784ee327a3d6c09729661b4c5c987b28d6755846c78d2b0d5634ca328c07d10ad18ee11f8dae877f09041258da6874731c41208c7686f730c41208c2486d736341208d6686a736041208d5c86a340b411a90768667090411a8f1a85df089c6fa42ed9e3e089c79242b783ae235412082350d6e40b20ebc1d70d76485a0ebd0c30d7241da0e8d07b21961acc868417fa05a08cc744414782fe2a1205bc1db162500060a38289016e327c65082b70002025c95086510ca6246a0a3c289056e00040e883bf008a02dc783809706f64a842d485b90c6e193c7bb81470d521eb413782691d8e3d24a808057101a212c0eb83250dc63dc20ebcf490d523dac7ba8f730dde17248ff87f322e6108c225871d1ede132c8b34147856e074400080972542193c14480b7077e3dd40eb820103d23dcc0a38f490b920a2405b800106a209bc3d78ec70e8a50a20ebc001056e0a2405b837b1ed60efc7ba8f0722e2489c32f812283a30a2415b81d7000102de15b800105120bb40e889072b660a2415b800105da074404b85830326491411185b90666241c02285a906120b1405b81c30cda076c108875d04de2d3c38e8cdb08962b8a176c2b7030e063405b8001012e070c4f7834322a210e458b82770ade09bcabc4277996e090465340b780020adc14480b706a5075e48381d1904a294c14640b780020adc1448309077e080401d8097254216e431b86510c9e051c0f481d704823eac65c8fb1196e3d3c0dc826f1d9e53cc02b8325129a02dc4068fa50fe6112c45b8f9f0666061c1c78f8103a23c2a0ebc097254207a410083bf0c9e051c01d86371f2a3e4c7c28f971e9617240dc826f1d9650a4a798057064a253405b8749101a3e447cc87f308960afc15a8f8f1e123df41c781d1806e24fa000c2b70512)))) (q (q (ReplayFast.packedGroup 6 0x31453b81b1137235f2062c097254e132426189e1000e0114ad98a0116ba12f40628ef283630df41498309000206c40d98333051e29dc1a4833d07150d2614b95b3036206cc698833d050a0d22176c2ed00163c741158f228b7340f4115906c87170c0432f8349824622e454f433393720d22177c33305de3802199c235048237aa176c33305d90d26184837d071606140c5818908d645443df8097162e4a9c13783490b72254437686f10b36336c2e7830322924f941ed8201187231e40688d3c8b9f025c95394d88b97440c05588468b470efc700437d85120df22cfc1cb039a11bc8f181190b7d0e261c4859f238a3a7a2cfc24b138d0e26005908d047e3aca0aec15d2a865282000c00107150df64dc8830851f0a3c1448293937211aa147c289137245441be829302be20c402287bf012e193c184838b030a062c13489810402197c6cd828e86fb0df41c485a30512167c00045a387120df42e583090b45172e12b838885d308d48334293851626e414982e90dda09c423542e9811a18bc4964293852626e41a48309071606cc235915104e209a43768201011a32742e582e9198e011404b818503160a3c6a882411a3912fe25f8235044e41c2149c37d05260a24000859f19a50a4e18482928b970cf4572429386fa0a4c14585a38716167e46089e114ed1676750824309e515c6120870e8a5741741198eb489b34204a728ea8897f409c120903e8943430c82c822d1fed123e1be8a7e88fb1064b074473a21e034c5654191815a02bc0c843d1a86e114466942f585e628d411982f487030f44351434f8ac22b2456f432594f20bca149c28b19a509ee443864904f6272a0f9d4af110e19240e1809704f6195c192826b04da076c33a85e50bce17744f782c903e61ca4379834f21123814aab8fdd05260f94af1434f8472378c0688edc864b1924acf89e90ce909eea578887104a1114ab784590cd619a40e1845104f50a6e2508b1e84f751e413d428f8386310c234427b82f21f52128c1f909de192494791072541093e111824f07c237dc1138e04849f4224113905684474244113905c83c719a414785830612088c36082690232084436c895683a3170c3d8415b8e3a4b2c66d41418516334c137828b19a61a5c3c8800b04d20504489907c82830504774823d1db105063548103201608f47de410380ae4102066c9190f3a15c203bc98700ed022e2e8954e806b39a411b90088017022c01a907b02823bec0688e15001643440ad8201219643543698103050a0a040f4901929e6205444780cd097e2e1c1eb89fd0b3903360ad803520f6050477d80d11c2a040c00590d10116435436981e920320a1410090cb019a3a8c211844b217a1734a1489970e8a0f5c60d87b482b700d483d81411df6033475180d11c2a00ec7ca90d50116040c00590d11ada35c466980970162160c0c287ac8283002c86882730016434404590d50da6511423e80b3020600d483d8d6d1ae2245c142828102be2e4443b8aad069a05cc09188b708e61e6c5d3408b8016434401a907b218a035413d8efa806b002c13290d0806305d4012400b801600d40f28030806b406401a8031a0f600c4862800b0cf2036c06a80dd05023a8c77d8e150402022c377893a806b00d470a8031218a002c06c80d31d463bec7ca818904b23cbc0fb9049005642bc094c145068100d60fc800a8063002c094901903d6432c01a8e15006241ec0688efb01ae3a8c1e481ed084642f450685cd07ca2162094c0351c2a00c483d80d71d46034477d800b1f2a544c40687e110960f240f68189084642f4797848f230207fc86990af056a05748524035806a040e7ca838121a902762e68996811700fc04983c9011657b41a794dc81174c5c0d98650806b002c0df8031006a245c04581a1007e027498b812b012601746b68d71079216ec081844f152252cc86a94eb02b6537457084b10f421eca04ec0310cf2002c10081d12196027480c808b006a245c1eb83fb217a17344cb8423079102760f4800a811700c401a800b2aa207a480c4035842a002c018907b0cf2080486581d103fa42bc0f49019006a09bc77d40358be6002c0e38d6b1ade53cc02b880d102220548ac888f1122172c86982bf1e5e0ad485282cd01d6225414d859f0b461be4a149507129a1a0c3a683c3122a00d4441881d019a094201ac141025100c600581f703f207ec0f290af1c2a432c80c869500a6544c40988150fa6223c0188035217a17341f28615294224743d58f2e806b002c02685ef1196078ca5081191e5d00c600581f91c2a079480c81fb0846123c2258ea304c6032c77d400b9ae235b40058031006a334c460809d1f2a093c70a8919034200ec0c4959f030a062c53b872b066a4accaa794dd095e022a127c3252032002c01a88c100623fa4016824e87b70f8c19a8a76864b002c01a82d184d6334a127d513101a200c12781ed889603f60239322806b098c005403183da38540188203001609bc6694031806209bc00540319fd200c4797803523da002c0f68e15218a19e4340803b034203a416890cb2222173c2f99169100a202416487e5111e184c1eb83df262e42f409f85eb077a132c07e40318062432c0f68e15001609bc168c20719a500c600581ed1c2a43147f486070b9e17cc35880311012223c3088613123a) (q (ReplayFast.packedGroup 6 0x3e6c0428754892b0d8c20984950eab0d8455e449582e2039419d849501fd1d4e072815101fd1d1e03e85ba8e17049c0cf411f8036047a382c33f1ed9198e26f8bc289f70cec04644138826039227ac00103691236115800a886729dc59140e5800203fc2468b7f272e2df421984df232a5134072448d86ce10ce246835d086512360008b7f086605e455180ff091a160c042819301e613d4000843301fe137c5bb91cb06aa2bb227ac00101fe2df4590951b16ed12360008b7f154603fc3a9854115da0d54219c001154603fc59784332a422dfa219c00115462cbc0b880ff086612345be8955112e45348f8836315d9123600080ff131a18d48dd8a488867000407f8b2f16f6584441c43c5ac3e226218bc33d001503961b08aec80430cfc072401b86aa03fc18b841300360d9c5318b73160d006e18b84330042006c1e28abc8043049c317831117b61afc5318529004231b43a34433960e2a343be873309f61e9c6bc867911161242209c9f501fd0c5e1b9863515ee0c5c55e933f0e362ed218bcaf709be0c5c18fd24d22150c5e55a8aff0a824cfc4a542d38e8a0d741ad82d3023e4e5c07f42d3823e03fc9988abc823f03fc4fa8bd281ff00045bc80ff16860b4c08f835b156d0b4e07f835d168504f62c19259092103fe00080ff156e05c45bc813d179a0cec18b8bcb2a220b4a18bc00116f20cec07f8ab702e204f45e689c3062e18d40af828717aa0b4a18bc00101fe2adc5bc813d179a2974ac282e505a70d8c58040ff827a2f341b1800106362de407f82bd15ee104c5e540ff9602000452e8b7905ca0cec92480ff107e2f2c8d584df1782508c43e87f10e0603cc266831121524584164413d800204f41698bcb16f22bdc27a8ab685a700043318b78827b29741698ab7027a0d84580413d80022de43bb813c85a7000418b8b78823f00041698a5d033606d408f8281067e067c7b6828b02bd0b4e5e682d317f22f2a169c10d179a0a7c6a98b008037006c55d892509222adc4638897238e486455e86bf156e251c55c401b8036059e2488ab7249a231a00dc49105a6006c0b38bcd14ba0bacb28912a82cf1244169801b272e0fec531401b857a0c7c0b3835708661234386939700362d22219cbc1179a2d0c19d923882cf0af42198b011782059c5e64433857a1c14219848da72e2f1a219c72705ce06bc386943f253210cc079848d28b2277a382d397160d0b4e16982bd06ca0d7c18f84130e0a0cec56e88d916811c163828aff23622b72382c2e70e0a474c5a0470585ce227a209cb43160223845e042d385a60d8c209465b80021edc04644139602468c5144391a3263c3a169c74d01fe0d7c5a140ff80022974090852f138a270439382e7067655fc98f83910fe22f0441e88410e061c2c38280f30b0220a44429209175e31fc16987550826484c03985f701d6002c07f865b2c8d1d361738826824b04945a4474b8cce002a248cbb90922137c0008fb325462dd2248c001177a1d2c59f8b7509222acc3a68bb70e1a274c1ab8afc8e9b00045de852716ea13c4451884509222acc15e895d14b11d2e0008b7509222acc19d874d177a149c27888a3108a46243a5474d80022dd42488ab315ee29648b1874b86c22bf2248c00116ea1d2c59f933109222ef23a5c74b06ba2efa3a5c00113ea2dd2248c0010aee26ec5ba874b278e124452c8bbf0c6a0a1c5dd474b9772479c8a688972216137c5db47499cba025c003896e8e8f049c29482e52ac91ca619f867300151c3e7bc918f1e0d1c2683b8df907c241d2163c03b007e2302070c0e105830b1c3b082c08df300043be87b106651a8e37f86fb058d1946188935c8c231b7490f43e9867e0fa22f0c1792bfd0f1e1e385e513ce57d22e8c6190ec9173e46087bf19a516f681083e5203d16be38490808ae316ec46b44ff82f216d2243c0011586128c8d64461867e474a21ec529023e233a215c33f13390fee9268f0e873305147b681891e450e2e791953f01d60ad4834438799a6245c6fc8051016623e40c48f232a7e528415d906c86fb161c3748916869f16bc2de4105825604140b24343a0860d0480942c3828a014c5f840b7816e50dc45788c0816f000405a82bf0576072c1618343122e1f043db875d016d0d0e2c1800105860d0c0e582bb0bda1edc3d993eb0eba0d748a8846308c209a41de83fb04210d2610881db0b750b0e2f682c309dd0d0e00087190f6e13bc9f588308587457441840e181c20b0a199c1f3065b1dbc062c32d018a3fba196c57128e90c26192834f0add0ba607088c085271d943b587350c310a36146800a851f0e0c2158acf05d21d24243428da19e1aac86b4289846640ca128c43d22a2245a0f1c399048223f20d9c78d14221ffc2e0400186860002077c23f0486002a062c23d001502f64608cd313c20a5c53d40018512031405e85e9051a0c240008251137203bc27781b322ba09c48d981e281df17a40df8825088a06140c4956b09fe00140778bc5065909464dc808c836708042f4828d09de09448ae827129c102de2c180b70b7d06c600293eb0c8a191c4958c1f0add03be2c78451088a19a448186f31c421e8c8a240bd81de0a24a1b80bd110d03be14480c5051a10e436080e103620e1c07782c2836303144128289295d0316144837d06120ccc000818b0526) (ReplayFast.packedGroup 6 0x28da270c001166d1366000896689af00043d8449180021eca23fc0010f69111e0008aae88770004555441d80022ab21ddc00115150e0e0008aa886d3000454b434980022ac2154c001142d0916000836883a300045d441c580022be20dac001174906ae0008ba082cf00045cc414180022e9a088c001174503360008b3c813f000459c401d80022bd2007c01d0ab2159c2b0856d0516033422b800f022250da007c0cd0cd2179c224809f001e18bc7e481670ffe186c36387190c3245841e68e0903d21812007c001019a115c145800f003a15b42b085670ab21a1c088c179281d0336000828b001e007404a8f31118212d42f7804d077a137c3d88830812b000400e809508960a2c0078179030a32949538794813f06fc0e1809f019a00040df81c3038a003c00e856d0ad615842b386811f9a1ec448d82c0819b115c36f949a801f0a2c007809f9232115c05a400f803a003c3348689083a027c4608047089620d400081410bb205d449b409f8002003c3448669003a15b42b58655019a027c651841d0f221aa4026916102ea05cc2dd804f03b6136c07084d1036a002c7cb90411e9503860978110819b05e400e400f819a19ac2f785eb001d033600e80e1019a13bc22b846a819b1a5c000801d01c2033422b8cd3012a112c02387a70b8a15b42b585590dde107410081eb0c3a45842d691c90e2a44cc15491b509c20094280850500d611fc0d584d116b5038604f83ba819b171400e8917286e240c363804d019a0d24a1b8001009a15842b385590b76020403e805f175e135c8b040cd889200742ac82b903fa079c15682bb0e7220b467c844723e6458200ec00103a203342f3866908a6091400e820901c2124219ac91f1b5237e41148dec81c33f2421d861a803b033412281d10dbe142c50586df003a1be419a80e0803b000436b86df087253d400e8b1b070612463ce87b087071b7c070c31101c109160668383048a08260008495041245fa122c0cd070607441224383819a0e0c14581f28883000419f87e28707033422985e708920744220916129de000431881bf0cd2240414586f30f461a1c139912714120004379868704e619a4aee838309b22d2c3a7892d047e125c84843839d3624cc1c1444799f23822220c1d10232583221dc2bf032d03360008441092212d40e88447092a082421d856f0a06458437486d309be000406687b0892312440e88503851620c2248c00103a23eec2208209092a01342f781bf0b06065c4a7847d020e046415982b9057e27bc8b2841710460204318850328f61c043d88e21150e16b2220c1d1148509162208c5f19c209146be444188821242285cc4111820b848bf4491872a114c8bf8adf0a1635ea1bcc537142509ee36b827a83a3124422b844b08aa164c0df85ef03a20de42fa84090b860a2c000855f0aca1e5432695dd0c361ec4235461b8c5e0c4449e45f58d261874225845710bd0de6000809717260de414586930f2907462c985ef037e12440e88097162e0de43bf861d03ba319c67c41d18b263f242f781bf0922115c14585f5000218740e8846a8beb000414585931f9217bc0df849108ae112c37a86ef0d2607422c9c49108ae112c00785eb0516003c37d891919a6025c58b83790df2319c30d86ee8923115c221844b008e11544a884910a0e1324261849512de070c04b800f004a4dc4040946c892b130c00391608923110c22a856f0857000410444139856006a17dc33f00150b4e37d8b048527100c00d428380021edc277883127d652ba0b3c31105250226044801a827b519400d4125882a047e9c1801a81ff2cac24240e58d3a0734a53408589523e4200dc13d0506047c50c801b1532049404280e5067603fc29491630c4a2a3438182fb15761c3455a85810506047c50c80e5010a04940b380ff00362a64294833b0c4a1c0cabd86570232454c28093d32b3a0502141c125023e021400d80e513f203fc09e8a991576149c19d8283156a2f749f94283810a03fc09289f9023e04f455d852700362a64072833b236104f61b38084824b0214141842b023f0214141811f0eae047c14180e501fe4cc45e7801b168a05c49e88662823f039408f8a2301fd047e07f801b12d6039404293310d7e2d1a042c0ff0826006c5a4808502e2164c072408588262af40728413010a298c00d8b4922c60d84583408588260af45e385730a3a165c44c91ab010a2bdc5e940858826039415e8bc7024a006e04280e505a6047c042801b0efa039419f817905a603fc140871b1766160c2fa849111a2231a042c0e501fe0a0c24a8ab90e8e02144f6813c8e8f0a0c5d880e50ce61c2e19f874a827b0a0c24a8ab908262f4407281790efa03fc38d857717621f2c09e44958506104c1af8bd088570d9c55c401b80360392141c28308561d4c3a38a9906ba1c2a215c70b01fe1d1c07282bd06be2d042b9842a85070a0c38580e50e8e12543aa82e506be28e23aac0ff01ca15dc19f83928507039407f8283092a1d4c50c82e524563c3a3a3c0e5175a03fa24ac4950ea62a341b3870a8e53470c9f088c90e8d1c2e0008413092a2c1c35480e5067e1c2c55e80ff0f663e6c2bb81af07260b94531470b81ca104c24a870b160d1256354841301ca0d8c24a8bb50cba1ca224ac0010d520d8c3d980ff01ca104c24a8b49067e))) (q (ReplayFast.packedGroup 6 0x3e607c867281af347c06b8c4e82bb3c8c834815d20d903e607480db0dba16ba074c0db1bf236a4121823b0452002c6ec8ded28724fac038c4490db21b7407c406f913e01c40378c25184e03a42278451087e002c4ee822b1bda0b46197816d812e066453b816c81d319cc060c00b13ba08acad98dec80e3227c0608e1b00e21b74005822b04d237b2060c89f01a2023403886dd001608f411580c101d20f2416840e9896a09ac25b801a81833bd477c82db1db20f94ad98073896a006a037c08d01a20a14140889f0fc60b542278451087e002c11e806f05b63b6447c83a318de3bd477c8097008a062453b83db07ca2ca4268801a80df227c1408285011a0b540578655113e0a0414282d508a2002c0af87e301a201bc00d84bd00f222e40608123031244a2037c0930b0a1f2c3db87e3091212bc29b84310eee57641e0882329ee03a40cd8361069a2394091812100e601bc9618529112e21bc23a84710c72151420888830f8e1cb439788bd0d050b5676885108583420470d833301a20f2477e40f9896a0b5400d40f181e201c400180450c2203e412d88031f060614395879b092103e616080f10006184400581f701f2011432b86ab041a35d42f7844b22d6478c23780b10e92137c3ce84d681f301140df80711ad2384c80b90cd215a014ca898f93101a204c0c281890fc21f4c3958f2d294215a4015814501f20f5c58480e91de62fea160c26301e108363558e172036198485f40f180e2083414282c101e20842160c045050a4c8c0f68423063903c60228d1f1a4223e40c58185296615a40788ad316123b44210847e81e3108c225831c8143231c83e86b9219901c627280f10dba1ba40388cd3120e0624050843f052e02f44f082c107c5028607886e900e2139436e890719a6002c14b851b13ba02f44f0859b043a0284760801b11ae0f9411e907480e313940788071085a112c25a801b1173371c7c983e51f1d01c627280f10dd210b422584b5003601c4246cdf9119e41e2038c0f10da61394216844b096a006c45f88b9087e113c36e86a9091a01c46128c271bda025c0c2846880e3002c31c807100f201d4a898e79101a1e443f084b70312248c3098d691ace0f6c78c90a28c2723d47d644b7a08e0f94821448d81e21b74246442d89ca011407886dd00161b4c37486a92b6610b41eb859d096e402c1159008896f12dc83c907d0b92524225bc22b01a24c8c771442d803645ac25b88b9117e119c31c842d0b3b37e41158dec89cb03c436e86e90016184c00d82430dd21b74005859d07ca23f406b84e51d3923f683a84e5801e1392309c00b0b3a172435483d711fa17dc30988ad1016452c121cdf9048636a247ecde52016035c73444e59182046e8f184e504210426620856e81e30a2c44f848b01b6011c04988fd0a8e06fc2f786ef120245ac8f18531080e361c28a83cf02ea0424078811b0dfa319a480c00f113d23f6145820c81b7036c5a690a681b737e470880db1b5123d63a284d691c31b7424848d99eb2062478e46f997261242050c18901422564160c3db05821be22e2c5c509ad235e4ee851b07ca3f8a468c015012604ca467c3e520e91d867c88f8f07be3e4a387d07720f20f7c83a44d18c6610c4a2783cf0ae105b6268816d0e1e063c466826f15c505b60b6870f830e0aaa0b6c17702f213440ff8b59123216ec0ed804f254e05b452f8f491ede3c1c6e28f7729f200bc40687e11e3204047b482b50e1d1566805907d29f220343f08f19020241a415a953e82db13440ff93e102da006c31885591f1209044674559850a048a0b6c17702f213440ff8b5927c224642b58175254e0c2c0b985591f120a04154876102da17d22acc91916b215642b385610ad615b40ba817902ee4a9c18584d107ae063c120930108b64e3c25e48cf9f0a3c240a28dc689a305dc5ac817927c2158448c85bb03b615ac0ba92a7061605cc2b685670ab2084415c84d1031d231e35786ab20f122fe70b90bf07ca433245ccde520260f9480b44d184220c4448c930104de23e45a784d1130a530a275d07509d6421a457c7610c4a1c042fa866719fd227e2018d4b0035225619e850082fb06fc0e1834f1f9904ce099817c91230f9400d488b804a072ca9840818102006a43ec3630516124243bc4910119217e18889ac87970f2c00d42fb8cbe0bea42cc27304ce50da1d8c4e1259a1ce2067cb4b0762033c06d8eec87630ec478140018002275a42ac0011211214e0008854908f00045ad460f8002183a420c001131d134600084d09073000449c479580021e52288c0010a211a1e000868682a700040a9482980023b6a413c0011c19207e0008f8a903b00044d040fb800203ea408c0011da5202600088f487b300041ec47c580021f12401c0012a751fc600095388fc700044d347db800226523e5c00113491ede00089a88f6b00044cf47b380022e2a3d8c00117011ebe0008aa48f5b00045c447ab80022bba3d1c00113211e860008b848eef00045c8476f80022e523b0c00114991d560008b328ea70004553474f80022bc23a5c001171d1d1e0008b9c8e73000459a47018002293a344c00115e5198e0008b968cab00043db46258002292a30dc00114a917d60008a508bd7000451345d98002295a2c9c0011675142e0008ada8a07000459845018002) (q (ReplayFast.packedGroup 6 0x2c4a98b1101a63e0c591818b03124ab4a4a854907ae1724145807509762c2413086a517ee11fc2fb914b0e8a32a203ac0470fe6009c7e6404b811a012c32a40698016444412d8b230d6e1522025c02b03ee07ec7e4804a80cb3a941248fea8097023432a8dbb10ed009e02580270986132c03780650bce00ac339855d08ca19bc224845307560ed431b86451fae006c03487910b1e260c23e81750b76060c4ba804f03b6026c06281fb01c201d2062ce111c2e37942558e7880eb006c03c807507e6431c80a8f2b0d2a0754a3781008137006c8878075018901a60378876809701bc04d402780de01942f3806922c20ef41db8027009611248ae80c5803600ac6ad910f07ce11940118205072e07c425c80c101ae03140a28c131c89035e804822f1cd103161a080d91ce103067898fc302523ef2034c06f00d211243394069808603040ba817700de0ebc03481bf10460bc432d4069818205dc0bc84390ac2159c2f3806f011a0ebc0328d5b0aba195424885bb06f21ccc03484728183179c0378453011a0314032802b22ba0302062c5650abe035a060c7f1041228d48bf406f851600aa032c457008700ac1458672805700ac032806f06fe130c3f68457008e19cc3e180c1008618c4150404380ca00ac0378457008503062f3846f0a1a0f3c2dd88fa8123101400d406f80de227c01585dd012200ac03280db018a348468f80c11ed9036e0158065184a309c0608dc6818b03744e68d651ac603060c28c10812300ac36b90812192037470d406f80560194228804300ca487c015406788a21b6433940438dba0b02015c42b018a00ac02182690121010e0378065008610ac062802b03d6019c246801b20ea002c83c85c91bf20f2413c842320fa0284506808d107217cc42787451e090246037902905b602446fc805111f206ec0338065008610ac062802b03d6062417680c100ca01bc6fc80512052019c83a802f008610ac062802b03d6123483c838700f604ec06d80eb055a41a2060cdf920ea00bc1c790790f9e1f4414c884b07162292033c06f1bf2010c033806503da112c2cd88f905b645ac8f18ad3031201441eb83f722a60ad40ae406f80ca010c21580c5005607ac033806f03da112c2cd82db01a20302062c0430016019427e84c3098e347c1bd8a0f000e125414080d100de006c13b8c6f03fe178c0c4807904e6443461687010c5e056c0f1402b818a3294062806500860114033818903160614a5980e9005603d4225811a81eb41e4805800b0b3a198483a402b80161674074900b00a60bb4015804300ce246403288cd03fe178c07c82d30c961562074c00b0b3a0bb4015804300ce2464032822b01a2402416d81ed0792410c037842303fe178c07c82d30c96182482595b92a260ad4406892720710316032804300ce56cc2c1843f05a1010e033800b00ca2774669859b00860a1411e80d100de3b6413989130c7209ac7de80531cf21e4406286e30921010e4f0829719a6010c0c68f2301d227747e7802d00ca019c2cd80f5100a201c3f2884f034a054c8348f1900f203f20a9c5ff00ca1d6c32983db02a50696791907500160abc3339180831b01940c4815384d623e207ecfcf005a3c8c07a88050fca07d40058fcf0baa00b455f80db284e244207ac00b28123f3a074c00b19a60194021826d20fa019c2cd8fcf0baa2774016848d0a36516c40b404380ca019c669859b01d2006c24689dd2016025c14b89e1123203d40c48043030e063447c89932966066413987d917261dfc84086e30f1a11fa07ac01b00f23c8c7e7802d19a6002ca068801100a202c3f281011e3254fc83485df0dfa2414a89907c81d32774805805300163f3c2ea802d00ca019c669859b20ea025c1eb80e90162010c79180fd0f9a0e9c157940d122220044038abf101645e43e982b100f641a407a80bd06360a742d081d481fb002c7e785d5005a5782074c06500ce334c04b829713c212d421f80e92101019e032848b02a608a40c4800b00ce277466980dd04e63c8c7e7907d04d600ac2ea900b012b55d4a89406780ca054c11481850316062407e83d700162464003842b034a167417680dd005640a403381ff03d641b407c900b00a60d040ae94a120fa0ad43e8864d20fe212c315898b05a6370483a406780ca054c114818b09160f2421581a50016167406e818901fa001c0c283d71232227c15b83ad1b82019c326809503ce180c16985ac812b41e48058b2d1075019e44f800b02a608a4032848b079206942ce80dd20f2172404a82b7205218f40c480fd07ae57b483e88ab17e6205c80588ad00ce079c44694f701f21a0c0d785fa8453371c06e8f6c834b09bc245415381fa0f5c032848b001641dc70888351f2208ac0c490451e5609cc863826b202a014ca898813102a1f4c44794a1102e42ac0ff90c281fb122c005801b01fa08ac0a9826f2089054e00580fd0456122c06e826f1bd903f60a9848b00ca41dc38484a901fa003c0af4153850a12ac83b40f98016167417681450b7103a637c8a6681b70e6483640d78ada1ee204dc5e722b901c63be81791289019607485af01d2035c07c822901b611340388a1f04de50dc2bf892b016e124432d81b10b561ccc04d81a5103a060c1ec806508f6054c6668b66845308a450f40f9943e03e4114c26f122d) (ReplayFast.packedGroup 6 0x334c460809700ef2464025406faa9a0904037407586ba135c196407189220cb2037d54d04723fd2033cdf1046a22c486d40659c560f84870405387ce0f7c70f82351bdd014612390ea8097020c03b40478142002a021c6af208100d62c78070806716f46f4402f93de16fa016d08307ca422a015d3eb09dd009e037808d005a00cc015802703f6227c023802f024612240e380a504fe00d410a824d104247a4961815e806b00bc01a8847006600b42158027005607ec44f8043000605cc45b879d10ed00be0158027005a07ec44f802f03ee04341d09355097a098c07f4047806a00bc015802d0066009c0fd889f03ca03c41464043806600ac013802d03f6227c0178045264602c404c8b08806b00cc0158027005a07ec021889e805f0994015402d805600b4130802f005600b412d86d1006a254c1338b1101a62c8c43b865b0d4a2dba01ac5dd08c900be0158033005a009c44f86d5243e009c015802d04b6002c4a9854917ee19847f18231208500b601582570066009c0178053009600d470b90bf0bb600b4339842308a201ec863403580a6012c0178033004e00d402880271c1e00e42ed802b03e237941908046806b014c025802f004e00ac033889f00ea00b410281f10ce6108c01a90b900ca405201ac02d006a05141a1802d0bb601ee1f0869a80eb014c0138067113e00bc019802b00ea176c0f8807b004e227c025802b0ce6108c439808d23de1fc46748e1d1e9501ee0168095202901d679481891f1d019e0198053008711440214053805e00cc013802b0016254c2878231005a410c0298067208e12dc40b8b5511b1019e588800b0baa143c0f8832117ed014e016800b0baa097c04a8bf6805f3fac0138fe3005e019c01580331bb201ec59181f117ee014c03a94f9101a204c3e9884b040a27cc04783d71fde4bc4019802b004e3f8c0c48f13121a108c8c0865b0eba3fb2047d4a119fa3c4a03dc00b10d6034c4248ed91016097ca898bf680eb1b947e64067804e3f8c017800b0ba63764015854907ca1aaca48825d1f7900be0138fe31bb200cc015804b005e014690f889e805f00bc0338fe4805f00bc0698ed904be081479d8fdf0312030201ad0ab215242c44399010806702e4028803300ea00d40658aca80eb098c0154065aa26015e2ed957480a300ac0288e3904be00cc01a8e5b1cd2014c0288e39004e3a742ed884310b23a942fc944680a3009c74e80351cb6176c02880570066210c015806500360f9475085dd03e239a419084651d4901960158033004e3a7401a8e5b0bb6014442183d700ca07c473495e1074a108c89e83211d4901960288033004e00d442180571d3a396c75085db036e201c427959314190146019803500561a04028834b04b201d2028c035006600ac028868101960964535405180a2009c01a800b00f6015c019802b011a023c1eb8e5b0d02002c0f8825b04b239a40328a6b00a6026c4289512811f015c01a8681004e00ac471825b04b21552028c027006a00cc005868100ae00ac046825500a1015e01a802b00961f2402b407b9d3a09247f14057806a012c01580271442227a025c02700ae00aa01ac027005600d402580578dc21b6c44f404b805609fc0e380350cae012c1298821110200cc02b8e6900a606e40138e9d005e0e3c2f481fb03ee3a8474b910122960f942fb85cd0846203440988150ce2212c3e9888f0c6e229403d94a10c2a22242bc870723b1012e02b80330056012c0fd80270056023c1318ede811f023c1318ef8811f02ac43a82631de9012e0658032806b00cc02b8027009600ac0058035113e01bc0468051818a096c12c808f1d4a38e47508e690d56014404d408f84b2023c06586611dbd031674e80cb04b23bd2047c0cb04b23be2025c1fb005500d601581fb004e002c0478057006a00cc330804a811f3a7411b904280af0794015404ba08e08dc7504033805600cc023c2631b7100ce0158047221e07ec70981e51bca17dc0138e0f0b9a36a40558ded011e06ec1c78033229e015c40681d30096099470b404b909620640dd80271c1e0e3c320821911120a5470382b3056a36fc8c08e18808f009c7078da9006600ac12c8db9008e096c12a8e171bca07ec64d8dd8808f009c70780471b5200cc0158027113e1b8470982551bca09646dc8e0f04b6385c2e693eb06423762023cda9004e00ac00582551bca386c0238e1304b609641068e171b72040c02b87910c25011e015824903f63762013c0470056009c00580b90d023b0c0f281f7051600d424d804b057e0ad467a87df207208dc74a40b984ae00aa04dc639020625343c8846708fe12f43a286331f5a3a8203ac0d301b238e2023c0270056011c1458455088601d4062809b0172006c03a8047089600ac1458027011a036c59184ab0952057a05cc02b0516023405c80d701b7025c37c40d7817200ac145808d00ea009c005865510ee1d1431987910f3615244f58964817302e4062c02b008e112c06282591b8e3e440698eca818b009c7c140b9804e011c221807508aa00ac145809b830a095c4b787e710ed01d603a8047089617bc01581fb037e0a2c013804b0cb63f243898e0910ee18642e1869d04ae02e203ac08d00560a2c8b0804b0e321952023c02b008e478c26f828b0cb5011e02380b101324c8c3f9802b004e))))) (q (q (q (ReplayFast.packedGroup 6 0x2b9402d897b09c206d454e86bf024e067c04641b586ce016a0b3c36300b5057e145808c825b13d402c412b84c20f2c13c405b825a2904270805b16d20bac14080c109ae586c095405b89c204b45208b6b0ee2016c0b38d0702bd059e14084e080b704b452084df16be2dac2708a9d09ea016c572828101823e6c43e8f6c825713840958ae482bf0d84572412d82be2a7409681af12f602fc1a388c90b060034058415f96d61dc40af8b6909c20a040608a1d211e242c57287030e6e25f44df876682bf13845fc8b6a828308dc13c412b85ca0dd2091c581032d04563fd802504764d6a04fc1ad0796006a046c15f013e023408a81af02463c3c451884502562394172837682570d840464115822a124478a809e822b0d9c04641138622195205fc173035e470a04fc0bf0226027c3398811062d02fe04681730226027c19e802700da04542c1808d017e0d848af88e502460d9c0af94cd028102fe04687e3016646dc05f80c3018e041c017877729d60294091815f0a5213c424b838c822702341ab81130282239409584df02be1cb40b3851d244904ae0da81130282239429f815e822b04544d7411386be0236046822902be04ac08981b512aa225c8a6823111ca47c410a420987961202089c12b02be0234104809f04622394089895f024508261ae82288227057c046812b045208241ae809f2792044c0b3412b84520d74095430d823a19b2095c30d041213ec1868209011a057c998822916da0c4c095833f21650c360af808d087a048a17fc33d004d075e2be931c80d301a40eb42f980320f520f0c5b703c1071e0e38f92837306e47c840a38ac2028a045c17501150bce29590c8823b045408e42f1862610ba006c00d11a1094621f825085df0bbc01342e98b0611f216ac7370a650b461868d6285831cc42e042b78c5e1942158c7910f8900a60148a7c855f0f5c25e429d87ae14f214cc3d7076d0a561eb83bc851b0f5c1dc401b880e006a13cc3ff0035098e200801a84c312cc00d425f87f2006a12ec3ab003509561d7801a84a70fd400d424f87e2006a126c6310035092e316801a810f021c00d42498c46006a123c3ad0035090e30f801a80ff01fc00d423d8a62006a11dc3cf003508de1e6801a835b14dc00d408d82be107419f808d046223945b9841c811b048c0d6808c84630d8c114422f867e009a114c15f045214a42788897045e08c420e81412b0206d2118c15f07f608a6117815f046208dc1148ad9272e2b5a114c12302be15dc9988c0f278e0bfc5b688e5267e08a42a04237846208bc0af841d028206d417f91de8463057c2bb822f2216226430b8231083a05040da8511278e23b417c8583248e027a118c22f02be08c456c867f15ad08c60af851d0aee4cc4607944d278e23941aa8b6c845f057c11784df046227d4603423182be0c7c117c14102be15dc26f8167083a472c9e388e506aa027a114c4a517d107862d985b10f1a078467c8d18844705542df418d831a38a210dd51f003508663548654841b141caeb40e18c66006a00bc01701c1082632a8209069a12440af820d042b0d7404f420d89be059c9e4875684130d3424882090caa04ae171815f06c62394106801b06ba043451684df06e629d4319851502564454a98888b0d82478a106c1271631082632a815f09220d741a688c509be11845b041d783ae002a102c35b14ed05fe46a800b20f208ac823410985c204220bdc17b02fe08fc1138e74800f0a1493140018402141c00382f312e6120400d82050502089c0008d62840b159c2b28d231a4e0f7c4d1416d885605b20fac3531a4507c61b58d2a8303086c0c0802483db093c01341e79be20f7c1f38dee83c7416482983e11be500b6201801b03c6079c0168dfc83cf0f7c1f38dfa83c7100c0f1801a8377100c00d802703ce06ec0f683e11bfe08e46ef41ed93b242120f3c4030036009c0f381ed07ce273c01641ed93aa009a0f3c3df07ca1ef20eac0270fde0f940ea41e3a11637fc1f0908483b7425c40d90ce83ab381411f8db2827704ec0134181885613240c0846883a708e479e41c79e8208e47b941bb9fee08e484541b99e7e08e47b841b7859e52b41ef870f19f63f42080c4030202006a0d2c0270942100c3de801b07ca37c41168ff0831b43a41f290de80cf019c01340338066063411a815d82ba43da0c6cf211bee1f7c81d415d9c5a0f948714129a0b2439411a90c28203009c0948101046637c2094d0c31d6208cc82c4065804e019409483e11fe608b48294129862a009a032c9f7004d014e0fd81f9004e014c5f7806507c208d482941038672009a077c103025203bc83a415389e603bc49a8ea08277168c1df863a8253040c077824b210d046e11190c882073a1c75682411d3904067558dad1d6203fe201889081fb0d44a4f40f980b229ca07ac333287220c2075c2bf05d103a6339839481c70a2c1cf40dd88a2535206dc0e30881030619f80c081af14e400d40d3867a164a065c28b2c41031636287f481830cf427040b98c321ffc42b40a1aa5616ea04dccd30c8a191c2d885a9094e15442b7409999a650dc32286470b6216a4253848e812b3e947d386af1ee1023e7d489b71f6901ee1f283e10a361b8c41a4075817a01d405e808f00f6217a047c35d00e101ee05e807b06b613d4483407b817a) (q (ReplayFast.packedGroup 6 0x1d841ef81d2812b025458e8f770d763ec202dc27b23dd00863d486ef0119007e125808c802f090c0a04009803e005c02d83630012140c4fa8b52801303340078021002e18bc1828737001206b4039827925ce0a4c28a823b010e55245034009819a003c2c18009002e016c03c84a90ff2225c44c914d10de46ac08784d90f8a04b4891875507864c541b08368825b008402d8577001e0c1439b86570f0e1c0c09a869f06de1b1c36e81e125ce171c416889305461bfc46e410f821e016a066c009011a016c882889d1186228c4228899235612b40108017060a197c2bb95f30c0e28740968363019904b63c882b109224a343c34017802e142c19f82810012016c294885c803f005c00f850b0e36016a00fc0ab004200241b0805b0a5215d4251948b1132219c00f85cb050a0a0404683690c5e199c0eb93bd1cc61c0c26682d50e71007e0108361001204fc27a81d9060a108c03680790ffa038420983010ce6083c15f8f888023007c00881bf03860d3c0588680802f04b402d80170042002429484f10c5e052403680790336140c25188990242137c188873902d605ba0cdc073001e0a4a0a4c01704120334396812d0042016c004852909e2226c904862f1132225c2c281210292137c39c84c111060f040cd81ad02d6140c039800f04f105ae43384a302d5066e00b8021025a066c02d80090a5213c444d920909be1ce4260812102920824066872d1132219c44b84a9245e1d54a5f850302a213a2104c3670337005c26c812d00421afc00b836900120334575805a825b005c096836900b60024294944d06ce03320b7c021035a1ce400492c31136482429483b1029222d41cd806d0e0647f4048416bab42054626693bc825b02340048121027e066c02d80170a522bac066857709e2226c90484f5025a140c0b5800900b614a427888992356008432f815082d7136400488db242a1d5407986a509b6063c057866c82a30c442bb8733035a03843b4870324c904b6004852900422bac06684f111321ccc32e84df06221ce421a81ad01c21da43818c6b02dd0086004812d02a20084096801715d100861b1802082a30bac1c8805a825b00841b1805b0012164c096850a80430084046815109ae0c9a0acc5810232065a0a8c593056e0332096c52f09e2226c4428577254a521496881510e71008601080cd00b600242c9852f0aee441444b88991136471c8d5888527661c0c40f858102860532010c02102590546381814c80430024175852f0041053611e8a30825b00247418b71050e341c574836102a22a82010c02100b5048e20a8208822f15ec996407f80820a32004c05b048a01fc0048089021f49343fc4083810601f42c182230215039e087812280ff0914117800984ba01fc420853b00120da408684df062608a49a787390a16145c2b9910b2396225c44c889d019a45348d588c313f2023425680270f1e0a1432f80e70cf22f84281878712e2153420a899881cf5684013828517c101fe9f0800989b2002403f85030b061ca203fc4d90012108c08b873901ce043440f807e81cf0024036825d06d2137c09683130e720bf4281400980da09741b484d91082137c39c910b11461f740ac8503001225c44fc808d095a0a14073814d014a05aa0acc25d1082137c39c815900da0da417ec0890946442c44d885b0a3a13a41ce870307de181c2a18de70a16150406642e7a3c646e446542cb811a092c095407f831e00ec052910b11461f7444c806d04ba0da426c84a309d253245c681d700fe1d54059865d0b760f2c04681930d32538a12ed15f057a06bc05987392216228c3ee825d0a06128c17e806d084e037a12ec583017d091612e8244856f1c8c99b805a84bb016c26f8a3f063e1402122c501002e289402d8a4506c24cc450a415182a2016a118c17309e908a629d915a842f0f2c24282158d3202320cfc3e5012105ae2c1810d010616fa0a6c41500fe018c02e87f9095212049a8889d096219e44618c85011904b61b991db025e042a00bc33f002d021604492ec802f04b400b82bd010a04b48ce874d00b5021602d852902420b9400b812d0b0205cc438823d09be0464518819719b61c0c052839b04ba02145a885771e1e1cfc25195b4810b274c02d401780b6005c0428b731429021600b819f00b64f7c10b8a44802f067c096805b002e0534013935302b2045c51d808504b9005e096819f0596016c0b580270b0214d4a30949d27e61c54215810f2c024d4c261801729ae300c2f0808909521a14b0284570865005e2c0853528c24d4c08793f3056a005c2dd954f17fe4e7a00bc015002d05ae02d949d27e61c0c08785350b020b2c0cb816b02ea54c4a4185bf025e505c03f85250ff2225c44d914d110a4424af58aa0833f137c0964167856e0232096c167025a0b9c172819f148a06bc7cd81b586ce135a0cfc05b02ce04b41728af7147e14741b3944d148d059e09682e70596016c0b38a9b12ee067c5b182450c6a0544046416780b615cc28e89b2825b016c09691d312ed04b602d812d02ce2dcc51f419f80b628fc9ef8a9a825b016c2bb812d072602340b38a9b26620dc45b1863516c9059e8e9805a825b06bc8af91d31abe0d14085805d004d016e02d836702ce2b94270819f16d20b9c54e812d061e0a04060906d21660a2c32a419f82ce) (ReplayFast.packedGroup 6 0x7de2c884f483df098404641e786be00220f1c64d0c0216b20f0c7ff0b89077e374808c83af075c14941d989fe00220ebc1e703c5074e046865517b1071e0df855d0d0106ee49f8929218506e612c8267072e008c3588d5a834b092c130809e833712ac131418d846e0924048417d886e1e1a0b5c0e112f905961ae800882b717bc14a40f180b63db2069c355001101ae14f800880a70a2c02986550031019e0c0802680a7062410f80190316061412b82d701a61d743af871300d6014c374808d09220d7434e800900ce15244b286ab062d019e00486e9011a07e40f2833d01e1014e3af87590eba0b5c26f842b043e056c00181f9008a0ad4029806682b72c8c145808d092201a409ec4ad06ba0302035c42b0dbe184403540d383120b5c26f8311085600640c5818504ae0b2400181f903f6011417884f50252034c36f87b882531ba41b3849081a707ec0fc8053035a47f400d405383f607e414a805280d71ee4339800302d5019e022810f00360a4c28a91e3015a15c2029c05300ce04a2032cacf004e239c11a818d1e6900ce01d82df0b4900660c581850312095c03580d3015e059401983251f9a114422b84450bca0724184855f0df61ee438e815b0db604f468180650b4a07bc00c817c8067095c0c48185031601ac06980ad02ca06fc00181e503f617b4215803308a2151c22287b91c16072437d815b02fb33e441b403384ae06240c2818b00d6034c0b2842b03f2009c15a81f703f607940018acf02fa066c45b86fb060600cc09e419b80a657220bec42b0312112c00784432b9202341f184ab0df604f41814165884605940fc81e503f607dc0be8acf051e066c225800f2b92023425681b88337009c3c28f3521c638b487b82c3204505f60b281cd0856000c14587b882cb0c947e6845108ae111490983090abe059436d94fa82cb3f3403282032c31034e03581850312095c06983251f9a19cc5cd86e102ca0b249c3820306fe01920b2c42b078d034e0be806b031606140c48257000607e40fd81f7008a009c058816501a60ad42f685b503030cf400440d3839a034c2158e5c81a7009c2e1840905a600243c18103051e034a0b2c04503f2009c0fb81fb00d6062c0c482570b4e17c489a8165051e45543c28f3521c638b487b937d21fd05960fb9135159e554c2d985a703f6079438e818102ca137411e8cf90daa23ba0b2c5b30b4e1c740fb81fb03ca07e434284d5046e066c27a81650a2e181436a838128d1066e244870303f206bc0cd871f0e821cf40d28827037308bc0d541a59b42225c44c91c72b424b14404419b8006069c28c4181a26a169c0fd81f92b92014c34284d502dd014e0fd81f900a60a4a035c18b030a062412b821f00d606040f281fb03ee44740cd873504ca18120cdc54f0bda0ad410f85b50335060610f83251f9a2e6c89a842b062245b42e8406b84ae06940c080af015a062412b862106321cd427a87fb00d63f34228930908ae019436581ef19f20ff2035c7350c4202bc05681f903ca07dc2a78429223a0ad467c857104ce01aa0d2c1a50bda153a0d2c6291f9a114422b92bf040601920c0c18b030a062412b81810aca157c204819b1f9a1ee4351882c833700240fc82fe831b05147164181815e062c0c2818904ae060427a8591031a000c0fb854f07c6105c47f418d864a382c7e641818a7606040fc83fd07da3f320c0c477269d01960d28065052505be11b801a82d70234284850712de278c22b866f04f212ac0ef4169895206320a4c9810dda02320a0c5050a2a09e209ac135028104e624f84a90f4104d66628cc31f3603fc0a4808d095612b4060817902d2160ca73813929f6115c7d781350d62096c7db41398272096c3cb41698ce63b547da41498516050602d8f7a826b0a4c0fc9276821f08ec02f801a81ff03fc09a8b9e81ff04d47ae8f91021e05a411981f91ca207ec07f84570cf619ca07fcfa31b9603fc7ce413584ae043a096cfa516ae07ec7d186ab02bd043e02d8f70819b0c4426b40958efa135a047c6f50119016e04a8ce704de02544838ce71152070c047805b12d2020404380cc812b023c02d81bf012a043c2bf804508ae04b40138293044e038412686551ecd04b6040830c821f06fc9f5824d001e0a4c040803f019a09bc4a040cd88b211140c08824812b016c6528271012a0084049c24d0119023e02d80cd011e0aacad98ca4811f016c066808f287217a42bf8675008a190c32382810162024c2418486819b339c4548907012e19243398675049a179c91a81ba80b7016c04780cd19ce241c32486730cea189c08740cd80b6023c06682ab025a01140e68684819b016c04794390bd215fc0228685019a089c09a40cd9eb60f7c1f08f5f0402370a047cf91037209041138fa528723d7202dc05b19663e446588241044e08fc7d28f5d0f26394202dc05b019a0aac6528097025a003c0468095011e4a9c1ae8490825b04b412081358ec20804013412d986a3e7c10083e11b9d033602d812d019a2f242bf412d8bd202348ae87c10d6a3e5c1138f62819b016c215844508ae11640668761044e04b47ad8cad0dcd04b61ef83e11b9a32d47af81fd03d20a6c4128f871e9a3dfc1aa836d059a12a400e40cd84021b5c6e983e11f41016e67388a9120e192422b805b0199043e2f380cd838e))) (q (ReplayFast.packedGroup 6 0x232169c31b12f10b061608008859b282c04642c38d521f02002c6a900090ade3ca808c85670c6c3df42af8d521192153c6a90ab9004e0098008854b3efc00442978d7e0232145c31b22f90a268c6808c85071aa498442778d5216aa137c6a9102109b6710808c84cf20dc0464265a7da0232130c36f0119097ea39800884b32fb400442518d5247ba126c6a9076508d69b0808c84430c6c21c421d8d524faa107c6a929f507fe6de808c83eb27e404641f390fe02320f8c9b1001107aeb05800883cb1f5400441dda48a00220edd613011907563dd80088367546c00441b1863620920cbc3590011064618d9150830f102400441838f0200220c0c21d001105fe198800882f3088400441778cd202320b6c7a7011905ae370808c82bb1b7c046415b8dba02320aac6d301190516366808c825f1b2404641158d8e0232089c6970119039e346808c817f18bc04640bd8d26023205bc68f011902b630e808c81471aa4353407d8de2023203bc6eb011901ce335808c80e31b5c046406f866e0022033c1790011013e153800880930ca400440478d5211fa021c6a9092100d6152800880570d6c004402986ae0022005c0670016160c014802b29ce065c01a8043001e118c132825102aa0aca021c03500ce002c01488c10b0600ac0cb804910621244157841506ce118c073815a806b019c00580291182160c0158197057e539c418807305061244399816b06ce13d2015c00b00ce00a441888c1122e160c05a856b02ee05e48cf8b0d254e003c1078283016e124418882af0f3e3f2412f87688053019c0058043005611242c180b50506238439980350a76011c0d893eb2316060c014803f014500a60058067004e0cd4014826e808f1ccc021800b00ce02dc11a897c806b23842c780430b06002c033804707a20b8401a879d281d011e04682850b5606c49f5836306ba05cc2f0800909ea514a015c02b295d010e2248067001602d403986dd0db207cc27781db1792075401f80830b4a13d400a835b0871002e03384511232112c056806f00ee002c05e82010856010c9538a77029213240fa807103e207a45ff85cd009e01f427a836709ae1d141264043885601bc2288067001602f403b80af015a10fc2278a0f08d60f8c021879d04b9010e03384b100e61b4ca9585a5017e07a49e6400b80ee01bc056806708a210fc227844b0302002c089876d123202bc3368061009e002c03a8201015a4a9c02381491eda3e3c7c98f4b1f2e010c2e991ff0f2223d2089c42b030e09dc2348ca4820b0644083945880ef01bc03384511232113c03a8077020a09dc0b68ca4820b002408180270312183c27a83130a764d3c082812f17fd01de033845100de10ac0138009020602bc0568919087e113c0b980bf112a01dc0c4811303322c5c264826700f20452089c02700ce0bbc23582ed00f205140398113097d01de48c88b3194901c650792a70d6501be1ae817900ee0574228806700de135c61d406f82fe09c40bf821d02f201dc03780710402019c2288919085622dc0f480f70f1505fe0bc807708a2019c507815d885622da03bc06f015e02b403384510efa0cc412e846b00e61b4ca9580770b4901ee0d0805d01161692038c06708a201d2037c17908a2112c033802702ba277414b89e100de22dc3be817f065a01ec038417f80ce01cc038415d86b607940c481b308a2019c0ee85a70b5217b40ae814909ea0bc41ae84d682bb10ac0bf8189004e02bc056806708a2246421f844b04e609b4501825907b607ac35380730da613d40ae813f04823c9c84490a11cd641aa0f5c47909ea552c009417f804e1144225806705de0d7413084eb02fe09720eec42b031206cc0bc806708a2246421f844f089607ac145869303ba1a840468211050a0c4423f900f212e427484486611c0907ae215817900ce114448c843f089e1f641ae81490faa135c0668a10836705e40338451123210fc22785e303d607fc2158289011a0a1415b87d906ba06cc23f846b1e4e403c69d90731c0a492c3ef906a856f24642fe828b8faa193c507864c85131b3c30e87d90fa90796227806708a210fc2158ca504ee0cba033c28b0512000c0f281f903f60adc225805300ce05e44b0880309221df445b42b7851207e401382b7030104568db8114856f160c0bc9473032e0434159c35b09e90a8e0df82b30b690a2612b82a308a2526c470836704ae0a8c228828b0aba526c47082f5006a0a2427a8ee0856311fca4d42a384ae0a7e340828f80a6493a146c65f062d0a260418066850f014c51e426f922e11344cd842309de1b7432a81b1016e1d1462583850bae0ea4426880f0e221bdc19e892106560022133c37b1355099609d80ef10620f94371815284c3245c2258285044e0904046905502ff01cc1f2846b0dc605fa12ec49108d509662c7877d07c509368ff8ce519d6090467441d3835a074a125d1ef26360a4a122c2891801075e013802d044e075a121c1bd27d605ea11ac5dd04f619bc8ae8098826b0de409a423392da425a00bc1ad002d04d632a81348463017c2d2422389ea03fa10fc6f3011908263798208832b179c261837f043d05668fa823102b1039e2c080e709ea065210fc4c3286a26d2107c56b02ea0c2a0b7c24902dd06ee0dd893f0d7a1ad4866420997b20232067c6c7019d) (q (ReplayFast.packedGroup 6 0x160c0188021011e116c39d8cd3082e00d4028811309ad0146023800b02824b9c0d682790a26018c4f78619184215c201ac00b016e005c26b40318002003c023800b0282001c002802d25ce160c0bb8031007e10ac0f48081005e27bc5ff85bb088a15c42648e0b006a015c16982370e7a02dc3024031800205dc0398007000a160c00780470016108c1808551044a52b416682cf022a1114018833d00ce382c0f28017012900c683a8fcf15f641f2003c00b0002003c0238005084607040df81c3060252b463e81b71312033406d809d20e90016000800b050200140df81c312321ed418082cf022a12a424b81250fb50016000800f008e002c002889f067a00ac000800b001e011c002889f067a001c27a8013061e3552003c00b00b5001600580050112001c27a805a800f001c00280010102002c00792e7010e009426485bb008e05042c18591228200ac890836700a206647428031031203542b882db05a6382a003c00500020204005800f25ce021c2dd8007019201c40d4811c80e3160c0d4819280af002c890856f04ce1de416940398016088a018c001001e011c005811b059e10ac0f481fd2242032c13e84d7017a22ec0d691fd04f1001600284a90062001425480010a4a002c00792e70b0603fc0c280511ac600e4abd822b208a35940cc403980164b9c01c4051867a00e6015804b09e900160058001001e4b9c003800505021d2c249803100a231d401c40518786124c140800b017603fc21d81af06c200ac2fa8367003a0cf429681111ac2162201cc0010016003c97385831dee31cc120822701823c047728067088a11a2018c00b0002003c973858308be1174041817b044201c45f1400580ba03240b980050b4a00f44d740078016000400792e70b06105418d800708ba099c057823517ae085403d85bb0dfe07ca003c00b000208540924005835e457c02e810a80030014000800702ca0972003c00105190016000800b008e09c4010400180a20a14023800b0506115c222802d000206c4002806317ae001c13c81d302ca0c72003c00b050a011c0288457005a0014030805d0002087425580071fa6420c775900d0072015ca79400580a2002c142804708ae00b401d8001012e087415380250992001425585a5187a0a6c04540058002192402881b108ae0a0c023800b000a09e40e9816504e6048c051400580a2011c00580010362192414183cb02ca028c0218208800301440058285008e115c016803b08b20a9c1418001110e06dc2a88225059e52b416e800504760f2c18e879b1cba00c47054005808e002c13c81ad04310006028800b050a011c22b802d0076111422c82a7000a0b0c215800101424482028c285008e002c03e824300a250dc0a382c30d6209140dd405180fa0144023821d04d2082a03ec583016a002c1c4894f1182117c48b84ab0832013404d8081005d0146142804700160144121807d286e051c16186b11d1e07f406c8e0280fb002c2c18051048612ac324824b049a055c5f1819100e300ac27a405180160e24460891703fa026a023c051008e081c17f405180e2014402382850016420484884ad018101c603e805100e217740c08251055e2b9c04c407d80a2039c0388181054e02b403e40e78b1e010a056c00b09fa141c4198c1f05a225cc0cd407d80e201442ee8317054e0abc2c180470016083c174817502e601f4092923309560f4c5ff824280fb032402e82fe80e3011c1468051808e002c2c1815f00a201c4007845b082e0c0c10082fe80a3057c005805100fa20c407382b308d501460af800b001e09ec9738221040207b40494047815a00ac023805100e205140058165056d01462c1830101fa10ac028825f03e213d2028c1770bc606fc033805081fb002c235827100f902b6023815e80a3116422280ad03c9013e0f384d6808f0144255804f01fa002c02382730c9e048c0b2814e808f060400580e102ca011c4bf40fd84ae013a04dc2850016230409d849d01b209cc74686ad1d1d013e02781c70136177413b828301fa307c495830a81fb12ac02780e103f60594158409b8d0207ec48b404f8956026c07e8a0f1232334c2f1842b04920764027830a81fb07ec147409b89561264256800b10c2049404d8207004e0cfc3a5409b8bba0a9c141818704a2111422c84570956002c03381d90136254421582fd0402141c131405180160a140288d291a4e04b416780fd037e178c13b8283061504b609681818bba0bd2096c2850016014432f908c80a3002c0fd80510642294a028c00b03f6060412d825100a20d2c029812c8643059402142a381c208ec04840098546002218ec6a923810ac635482b084bb1aa412e41d38d52074a125c6a90495090e3548242826b1aa409a41a58d5223ba000c6a9000102360d2808c838f1aa40e3431b8d22023204ac09500110c66354931a825704ac04640b9817200220a7c6a9029d0316062808c81830c6c06040e381c60232065c0cb01190c5e35488a0862b0c6c64e430b914e0022067c0cf011903d607a808c81d31aa4074430990be0232072c31b01c9012e0258008860b0df404643038636173a007c00f01190c06199808c85fb3014004427b84f6023217cc2f901190bd6354915c85e31e94046419986360662176c6c301190b864a1808c85bf279404642d58fae) (ReplayFast.packedGroup 6 0x40038003005e2bdc38d8808805f000401680070e3629ba016c3670005001e0018007005a0d9c541402d8002001c0168a2f14d200e42fa402d86c2000a003c003021a06bc9c68001000d0086086800100060584003c1af031e00ec991915e800700040038003005e00840fa802d01a600c45608ad5152600e63b887ea8063008401680d303ea000c0008281067e00c43b8877b0ee62c2a018c001143a20fc8d5883d229a2f9c5938e91287900b600084df0cca0c4c0fa810d00061dd4018802d0ee62f9a018c0010eea000c3b98ac0805b0cec530935711be103a010c001000600b45608be5006205c419d95110042057c1b184d7126100c6000802d17ca2b040018281067e48fc5f38197054a008429084c4805b0004001803900621314023839d093e0004140822f067e01fc01690b8808f000c044822e80735924001403180024fcc261842b0006019c1e3870a805f001c018802f0006288c0b24031800e000c018871b000227d440440318002001c00184df00620c7c1a24031800e1c6c001402f806200bc0fa800305021c6c0008ac7211e2a3a018c02f00060004086806b0452137c900828106724d2c2928088805f00bc9a48002805f0004001871b1589008600088788007000c21d80090042007401781f50222486447888f72322137c33188f31056185c3968127021a0c4c0188703058a0a4416c81cf034647c405980bb0e96057c10a804904f900c600081f502221e8428f800b234e1d2a017c00103ea044490c88f111ee464426f86630c2e049c3d091e3021a0c4c17382c900821c0c28f81a3011a02ec3a540218006002426f8001000600240fa81110ee21e842be843b0cc613040698171005e00843a580bb18a2029c3fb819c805f000406986630f4204e41ce913b25ad008629d81ef005d000e00080030f5e00840198039113246ac96b80308073000427387ae806700cc00083490e5a1ebc25184470a4e4262019c0010f5e128c26f838327aa226443393bd02960e6c1ce800b0ea5008600080030f5e128c2ba81f5088e149c2ca88992356568496b82a501f5000e0af80210066000c00087b303ea0cf43ba88530f5a42d401380132b3e1db2019c001004200cc0b287b28067008425184e71132219cad093bd02961c0c1cd93f3006607d43b78747073a002a019c0210946139c44c95a10e064fcc0b287472b460742010c577278e008425184e70a822264018c867094656849de814b0e060e6c9f981d50e9e1a241ce870d00160712010c0010aee4f1c06987ab13f615040598855091212a410b40078002001c01085f505521764312857509464f1c2a080d30bd5008627a815f05021c12003c165000213d40af80310912001c25180210c49001e000890f000e3ee2018c4f5006200cc18a8f9a806700041b18033055218945c185ea806700c427a82128063000411184f502da3ee401880330e36286a019c96301f211b40f7403180023ee40018624805f000409883cb0b1a007c005809f0e6e0c1c8d2804113fe09d2016d0c103be41d2012c22f004700040194021867e03c200bc00101ea13ba009c001055615fca1c88a88013002421d400f80021a1c26b80f48013000400487a0801706b4165400980aa06aa003c15f02da044c0ff80c5043d0016000817b037a50e41c44003878a139a000c00102be001c0048053000a0a9c0018081010e0c32004c001000607e4005800904ae356a004c00b000e000400181f902be011c0dc8123000a09dc15382830406004c01186b1072e072418e816506c60392002c001000607e40af8047001600141a58d010d02096c56640058002000c0fc800b000a095c59140058002002c00181f902be011c03484ad018200141908fcc800b000402980070006020404381c3012e0094083866c8007000412b8003000e002c0238293048e0e6c000815f000a0a7c22b82af00461ac41cb4003800e002c023829304aa091c000815f0006014c004813502dd002600380010006014c00580470526115400981bf048e009c0af810527c2002406084ad00710026033800903b9000e009800b000e011c14982550856000400181bf048e057c007828304ee0c642298645002e0bcc10c804306f21ccc08782e9005d005e0058007008e0a4c2158001000606fc123802702be12b4060830a801f004c00580270002057c4ed8587027a010a003c00104ae00040af800703f2009c25580470016003c2c381010bd2013414a833d03d5001e000815f0956002c00980071ab5004e12b8000801f00040af84ab0016001e02980fe800b002c6ad8b2308ae3fc4828822d21710006000800f008e002c9738005005a001c00b870f04660cf4009806300c200c401080bd001600040078583000e011c002801704661c3c19e92e7005a004c03180610062116c20b856300ea012c0e681e0809710ac02f81cd006b16b405c804b04b21c5414e4031808e01cc0bb811503c20be430282c102ca135a009c067002627bc4d785a4802f001c0058001001e011c9738031006a01cc0bb822100a2087c0b284d7002e02e2028c0310016000400792e7006a0884033817700e6001c002858304e6045405e80cf1a7a11140f240358062001c0058001001e011c002802d0042023c39d864f006a044c26b805100e900c60058001001e011c002802d000e)))) (q (q (ReplayFast.packedGroup 6 0x7e399816d035a007c3b1402180360d9c00d80030a5215dc2cb8897229a04fc27a80ff03de00848f88164804300040018529001a15dc2cb889910ce1ebc0a587528037000c29485770b2e225c00d80210002003424384a3002a1ecc3d580c725fe1eba010c0010036000c294800d00421ecca2687aa8043006c0018529001a15dc2cb88992356219c9e292d70296102c010874f042a07bc08f4021800614a400685770b2e225c09f802b09ea00cc07f92ff03de1dba00dc003027e0d8427a801b09ae3e6c19e80d2803706b400f8d18802b07bc10b400f800604fc0f384f4801b003c001813f02be0a0400684f503660ce47b6400d8502000c09f800f02b2137c0b991cd036a10ac00a800c802306b40b3400f8002003c001801b05ca00440108be5004a3654606402582ca00045f2800305ca218a010c01b16e6000a008c01b00062dcc00880010036000c012827f02c62f9c19f8020804b006c00182e505020cfc188906c8037006c0168011000202fc3328003067e057c54a8001067e0a04840822f16162c9c385877102b62744682870f00162c52008c001017e000c09f873302da0a240b3919b0e2606b40088281045e0cfc178802504da420401a8076805b000400d800f164a1c6c587401b867e0a04001813f02be006a010c70b0156057475480191f35006e7b6836109e9003e1178001003601b400182eb001e1dd427c8a810689006e00182eb07220004001813f09ea01643a2892f07d21312007c745009e003c0af8016801f003c00182eb0e8a05cc21582810036079c03784d7001a3e341569276801b062c00c800d1a7645b4235401b809e00560008097016201140af8300801f000400182eb0e8a060c04a800f000e02c404b800c801f02547c68d9d057205fc93b400d8002006418094d508d5001e0e580190601000e0008007001a003c06b84a90006457c0d780ff018e13da007c007001e4e5c016400f80020054003861b0e3629b2006c00d0042006c44b91c7002a00b400192c724320d84519400d8002003400181730b020af48e681592c0252d4a3094b90d0a4ab41278015005a1e4426b80070006057c16a80311c52424406881a91e05003600a802d0f22003400796011462135c38a815f12320b7a00dc001002a27c484a8006801f000400a802d0f22135c01089f1000e4804006815f01c6052401886790b2a225c8e393dc801b00840068489009a003a006c00f0e3e144c003800d04f212a4024400d8002001c00a802d0f22135c00785130036142400181730b2201044e885e7001a11bc08c8a3104121c540f183dd05ee47b200dc001007a006c2f382a102b20a62007c001002a00b43c884d7000e000c0b985910076003c01e81950bce0f1c33a8a310c92478c1bf82ec807b05a4149400f80020054016879109ae00ec001803d001e00fc0b5859100a20c0402280dd0f1202c4322841f07c6521a01fc507186e360c0cf8d90801f05ac00a802d0f220dfc007403d800205cc2c884c30b0245b42ab403b800200ec01e8581023258044de8cda807b00ec00a8047007e00f4b0c8007091200544f8802d05ee50cc84c4047800200ec4e8812f00061644025812b008e00ec028c16b002a00b43c8800e809700042d284f704620174106403b80020054016879109ae00ec00682090c865354180400d8002000c0b9804b0022008c02980b1239a0034a8a814080770054016879109ae00ec01f815f286e082413980ce809b1c7c02440318002128c24b8a64802b057c0008031016a013400a80bf0006256c061831106120844135859f03ad013600a803100970004003800302be001425184a9092e0224532803987960b52017c2e10fd10056018802f006a005c00a815b058d00d60ef81f900950056017803903de00c4001801702b623040fe8015129234242d2806300ba076a00ac001005e00c400b815b118207a41918489060a0554008803903de02fc0018591021a16940248015026e018c02e871f0a32106c30280f7051600d2017c03903de00c4001834709be08bc01740398002000c01c84f70a2e06b401880bf062209843b581df01d6069c0c74039800213dc0d68489006202fc00181730b220c4401c825300921c7c28c950b0ed61da42a98563136a077c15f81088073000401884df0622013400184f7007200440d68489017e1d140c680910546144c88e876903be056c1828619061203bc0a9813b03960ad415f86770ae202ac0bc8103115d013600091e30e86077c025c16b0729012601680071b42225c8e392c4807306bc0424031800200c426f80392b22002c0018af7008f0004052802d000e27d44574039800200c401c808100da0c4426f800315ee06b405280bf000e09843b48513008e002c13c84890b32228c45787dd2c6d011e00091170076137c8f182e701da06240d081328073000418884df006206b405f8003007209943b48513003602440948742807300040188027011a0c4405f912d09be000c57b81ad014a1c5cac8818d0526024488e815b03be01d40e582b50162025c0ec8339115d00c60018af709be0094017c001000e149425492010b2a226430b88670c4a1c0428f815126d100b6001802f005a0d9c2ec402d8002000c15e81af005e001c01687b30e8e128c9ea88990c2e2bdc08681d10152086a017c00306ce) (q (ReplayFast.packedGroup 5 0x56a43d740058002001c001852909e2225c8a6800d12c657ec05980090f62001400a400b8002002c0098003000e14a400685770b2e226438183672b521eca005c001001a001c2bb80030a52165c1b08897238e002490c87aa8013000c00385290aee165c44c80130e0656a2003c001001a1e8400987030006002c0d58009000e003c243874b2b4223ac469911300520072003c001001a1e8433380ab000e004c3818003027e008c68a81590cc5003e006800b001207bc01c400b801a137c331800b0ee2003c088400b800200343d0866700261c0c0558d150006148c2be8787022e23a41cd886d0016052c3a5400f800200343d0866700261c0c05584df0cc634540084007800200343d080130e06000c003857d0cce02ac26f86631a2a0234243874b2b4210343fb817d0a9a1dc4a99811106ce10ea003c00100261c0c00681ab0006005c00e911311a646ac3d0857d000e198c00481730cce4b5c3c38771239a003c0884017801a002401380c10051001e000800d0356000c3d08017022200240b985910026135c00d82e3003e156c1e386671d8a01949cc80070fe5007e079887a803700040068017022206ac3d086671455005e000800d03561e84001813f002e007441380130e06000c88987270c7e0e6c4698a050126009200bc1970182009a009c001001a005c3da87a1003e002421d82970222004c00e92ff240627ec432854b016602ec3a5801502724f12009c0010006003400b801f001204fc27a801b0cc61e84209813900f2374401180210025007e000800d002e006c33187a10cce02ac00f81ab0e1a345404983610002003400b87a10156199c00d86630e1a3454001813f003a209c2128727222618fc03688d307360096b1a8292803f00040068017051204443d08361003a162c015401b8006007c00d80790299007e000858105c656b200dc1190002160400680170f42000c2719153073608f409c83eb10d24ef200bc01b000b00040068139000604fc00f80230042004c00b800509ea05540ad84f7058e245c2d28063051600aa010c1f9006a00ba00fc15f0002000c03c800d027214a42bb859711461f7400f802509da38146fe80b3004213da012c001001a04e40018079003e009c1208239044e08fc6ee80df09ee02cc01083011c5a50e46fb4021800604fc0fb84f502aa056c106813b040a0bba00fc02701fe374c6e2815b0482373a00dc001001a006c01084a3003e0d8c3d5401f8002006c00f800d0042128c3d680030a5215dc2cb889b110a4a940a683448043006c1b380210036000c294800d0aee165c44b914d027e13d407f81ef06c605941dd87990e9d) (ReplayFast.packedGroup 4 0x46ac44b91c70a4e002c004800d003a1c349ed802d002a00d401d8196801b221400b8581007a08f4518868b0e06005401683630069002e005800d005e004a006c0110aee003c00b8c63113a230c1718029001a00ca014c10d01ae086c8cc803e804f003c9ea8897229a147457b801b004e00549f391f102ca007a013caf70036034c9e38363003d008630380328027004c00b83110091004e008800f0aee318c44d8013003a160408c802b047a28c40208048802715dc631889b110a226430b8527002632043868f0d0052133c3a887270e421c9401b8027002a4adc17b8021216d01260178023216d011e0908ad08083011c188800b05760102023c31100160aec017828700e901160178003851a000a000c001034a000a021c0010531010600080e9000500fe0008828807b050c001403ba7c6000a01cc003000209ba01ac001101100ceaf98002806300048f1402f800257e4001402da766000a015c67d000500a69448002804f182c0014025850a000a011c65f0005008632c8002803f00043d9401d80020d1200dc0010f5d005e00087ac802b00043d5401380021e8a008c0010f41003e2568002801b1834001400b8432000a004c0010c49001e0218002800b000400195f905f5000e0008007000614a427888990016004c381800d000a))) (q (ReplayFast.packedGroup 3 0x3c00584df003a4f5444c86170a3a15dc188800301e6134c009800d0ec9000e18882c9005e009401180030062426c2a7801582ca001a000c011001e002c00a800109be0b5c00e8043002e00bc0118f32802f00440078529002d00560058011001e03840d685290622005400bc703002e007c01d8164802f368444c91ab0aee1dc40118786802b1da43b28733000d004e008800f0016001c39984df003a4f5444d92090e0615dc079810d0012003400981ad1a321da400a82e3008d004e008800901e601e490a8e630242006c1b28014801b137c00e800f27aa22744618020801700442bb800f002e318c44d88851132) (q (ReplayFast.packedGroup 1 0x4003947e8007000400a8039004a02ac84e80191d7d0006002800b09be00740088577004e002400793d51132185c0018703105e03cc00040038022) (ReplayFast.packedGroup 0 0xa0114017800302ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39642 : (runProg 6 (evenMask 217) (s39642,get4 s39642 0) p39642).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3946 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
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
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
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
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 15] [40] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 15] [40] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6567 := (m.poolC false [27, 63] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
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
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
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
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h62 h64 h78 h84 h87 h90 h94 h95 h112 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u31 := (R u95 Z1572 95)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s39642 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3488,Z7483,(R u1 Z3 1)⟩,⟨(R u84 Z1031 84),(R Z4696 u112 112),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1885,(R Z5854 u112 112),Z1885,Z1885⟩,⟨(R u113 Z2612 113),Z6825,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3713,(R (R Z7659 u64 64) u94 94),(R u84 Z177 84)⟩,⟨(R u22 (R u8 Z1215 8) 22),(R Z5048 u112 112),(R u22 (R u8 Z1215 8) 22),(R u22 (R u8 Z1215 8) 22)⟩,⟨Z2044,Z6184,Z2044,Z2044⟩,⟨Z2801,Z6971,Z2801,Z2801⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z4076,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1446,(R Z5675 u112 112),Z1446,Z1446⟩,⟨(R u107 Z2228 107),Z6426,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2942,Z7159,Z2942,Z2942⟩⟩,⟨⟨(R u109 Z663 109),Z4542,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u95 Z1661 95),Z5761,(R u95 Z1661 95),(R u95 Z1661 95)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6638,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u109 Z3151 109),(R Z7349 u16 16),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3533,(R Z7560 u64 64),(R u65 Z30 65)⟩,⟨Z1088,Z4933,Z1088,Z1088⟩,⟨Z1939,Z5984,Z1939,Z1939⟩,⟨(R u84 Z2663 84),Z6869,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R u65 Z239 65),Z3763,(R Z7687 u64 64),(R u65 Z239 65)⟩,⟨(R u90 Z1283 90),Z5265,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2063,(R Z6248 u16 16),Z2063,Z2063⟩,⟨(R u87 Z2831 87),(R Z7004 u94 94),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u43 Z522 43),Z4212,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1473,Z5697,Z1473,Z1473⟩,⟨(R u43 Z2245 43),(R Z6460 u94 94),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u43 Z3002 43),(R Z7226 u64 64),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R (R Z748 u16 16) u31 31),(R Z4571 u112 112),(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨Z1749,(R Z5780 u112 112),Z1749,Z1749⟩,⟨(R u49 Z2496 49),(R Z6712 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u95 Z3250 95),(R (R Z7382 u16 16) u64 64),(R u95 Z3250 95),(R u95 Z3250 95)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3616,(R Z7596 u64 64),(R u65 Z65 65)⟩,⟨(R u22 Z1110 22),(R Z5007 u112 112),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z1975,Z6044,Z1975,Z1975⟩,⟨(R u49 Z2694 49),Z6904,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u87 Z342 87),Z3826,(R (R Z7781 u64 64) u94 94),(R u87 Z342 87)⟩,⟨(R (R u90 Z1354 90) u94 94),(R Z5287 u112 112),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6289 u16 16) u64 64),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2865 u64 64),(R Z7036 u64 64),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z568,Z4470,Z568,Z568⟩,⟨(R u95 Z1599 95),Z5719,(R u95 Z1599 95),(R u95 Z1599 95)⟩,⟨(R u45 Z2300 45),Z6518,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u107 Z3045 107),(R Z7302 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4601 u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1784,(R Z5802 u112 112),Z1784,Z1784⟩,⟨(R u113 Z2519 113),Z6758,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3321,Z7413,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3665,(R Z7626 u64 64),(R u65 Z117 65)⟩,⟨(R u87 Z1181 87),Z5026,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1993,(R Z6105 u16 16),Z1993,Z1993⟩,⟨(R u22 Z2750 22),Z6941,(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R u8 Z376 8),Z3874,Z7823,(R u8 Z376 8)⟩,⟨Z1410,Z5656,Z1410,Z1410⟩,⟨Z2205,(R Z6348 u64 64),Z2205,Z2205⟩,⟨Z2882,Z7089,Z2882,Z2882⟩⟩,⟨⟨Z613,Z4504,Z613,Z613⟩,⟨(R u95 (R u87 Z1615 87) 95),Z5739,(R u95 (R u87 Z1615 87) 95),(R u95 (R u87 Z1615 87) 95)⟩,⟨(R u109 Z2321 109),(R Z6577 u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3091,(R Z7328 u16 16),Z3091,Z3091⟩⟩,⟨⟨(R u84 Z971 84),Z4648,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1850,Z5827,Z1850,Z1850⟩,⟨(R u113 Z2551 113),Z6789,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3413,Z7449,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3496,(R Z7492 u94 94),(R u1 Z18 1)⟩,⟨(R u84 Z1036 84),Z4712,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1889,(R Z5863 u112 112),Z1889,Z1889⟩,⟨Z2636,Z6833,Z2636,Z2636⟩⟩,⟨⟨(R u84 Z187 84),Z3721,(R Z7672 u64 64),(R u84 Z187 84)⟩,⟨(R u87 (R u84 Z1232 84) 87),Z5247,(R u87 (R u84 Z1232 84) 87),(R u87 (R u84 Z1232 84) 87)⟩,⟨Z2049,(R Z6200 u94 94),Z2049,Z2049⟩,⟨Z2815,Z6976,Z2815,Z2815⟩⟩,⟨⟨(R u78 Z492 78),Z4092,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u90 (R u84 Z1450 84) 90),Z5681,(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,⟨(R u107 Z2233 107),Z6436,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u62 Z2952 62),(R (R Z7179 u16 16) u94 94),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R u78 Z708 78),Z4551,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1671,Z5765,Z1671,Z1671⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6666,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R (R u62 Z3180 62) u64 64),(R Z7358 u16 16),(R (R u62 Z3180 62) u64 64),(R (R u62 Z3180 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3572,(R Z7569 u94 94),(R u1 Z36 1)⟩,⟨(R u22 Z1098 22),Z4993,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1955,Z6002,Z1955,Z1955⟩,⟨(R u84 Z2669 84),(R Z6873 u64 64),(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R u8 Z260 8),Z3773,(R Z7734 u94 94),(R u8 Z260 8)⟩,⟨(R u90 Z1290 90),Z5271,(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨(R u8 Z2067 8),(R (R Z6260 u16 16) u94 94),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2840,(R (R Z7008 u64 64) u94 94),Z2840,Z2840⟩⟩,⟨⟨Z533,Z4224,Z533,Z533⟩,⟨(R u95 Z1503 95),Z5702,(R u95 Z1503 95),(R u95 Z1503 95)⟩,⟨(R u43 Z2249 43),Z6472,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u43 Z3011 43),(R Z7258 u94 94),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u95 Z758 95),Z4575,(R u95 Z758 95),(R u95 Z758 95)⟩,⟨Z1756,Z5787,Z1756,Z1756⟩,⟨(R u113 Z2507 113),(R Z6722 u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3297,(R (R Z7387 u16 16) u64 64),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3632,(R Z7601 u94 94),(R u65 Z69 65)⟩,⟨(R u22 Z1114 22),Z5012,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1981,Z6054,Z1981,Z1981⟩,⟨(R u113 Z2714 113),(R Z6917 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z348 u72 72),Z3842,(R (R Z7786 u64 64) u94 94),(R Z348 u72 72)⟩,⟨(R (R u90 Z1359 90) u94 94),(R Z5293 u112 112),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6300,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2869,(R Z7058 u16 16),Z2869,Z2869⟩⟩,⟨⟨(R Z587 u16 16),Z4476,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u95 (R u87 Z1603 87) 95),Z5724,(R u95 (R u87 Z1603 87) 95),(R u95 (R u87 Z1603 87) 95)⟩,⟨(R u45 Z2309 45),Z6546,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3067,(R Z7308 u16 16),Z3067,Z3067⟩⟩,⟨⟨(R (R Z907 u20 20) u26 26),Z4608,(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨Z1807,(R Z5807 u112 112),Z1807,Z1807⟩,⟨(R u49 Z2523 49),(R Z6772 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3326,Z7419,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3674,(R Z7634 u94 94),(R u65 Z127 65)⟩,⟨(R u95 (R u87 Z1185 87) 95),(R Z5031 u112 112),(R u95 (R u87 Z1185 87) 95),(R u95 (R u87 Z1185 87) 95)⟩,⟨Z2006,Z6120,Z2006,Z2006⟩,⟨Z2763,(R Z6950 u94 94),Z2763,Z2763⟩⟩,⟨⟨Z406,Z3878,(R Z7836 u64 64),Z406⟩,⟨Z1423,Z5660,Z1423,Z1423⟩,⟨(R u43 Z2213 43),(R Z6366 u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2886,(R Z7109 u94 94),Z2886,Z2886⟩⟩,⟨⟨Z617,Z4516,Z617,Z617⟩,⟨(R u95 Z1621 95),(R Z5744 u112 112),(R u95 Z1621 95),(R u95 Z1621 95)⟩,⟨(R u109 Z2325 109),(R Z6584 u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3102,(R Z7332 u16 16),Z3102,Z3102⟩⟩,⟨⟨(R u84 Z1018 84),Z4664,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1858,Z5832,Z1858,Z1858⟩,⟨(R u113 Z2555 113),(R Z6805 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3420,(R Z7457 u94 94),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3503,(R Z7522 u94 94),(R u65 Z22 65)⟩,⟨(R u84 Z1040 84),Z4726,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u45 Z1905 45),Z5954,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R Z2650 u20 20),(R Z6850 u94 94),(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨(R u1 Z206 1),Z3737,(R Z7677 u64 64),(R u1 Z206 1)⟩,⟨Z1254,Z5252,Z1254,Z1254⟩,⟨Z2054,Z6218,Z2054,Z2054⟩,⟨Z2819,Z6980,Z2819,Z2819⟩⟩,⟨⟨(R u90 Z499 90),(R Z4104 u112 112),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 (R u84 Z1454 84) 90),Z5686,(R u90 (R u84 Z1454 84) 90),(R u90 (R u84 Z1454 84) 90)⟩,⟨(R u107 Z2237 107),Z6444,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z2970 u26 26),Z7189,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u78 Z719 78),Z4557,(R u78 Z719 78),(R u78 Z719 78)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5770,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6686 u64 64),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3211,(R (R Z7364 u16 16) u94 94),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3585,Z7574,(R u1 Z41 1)⟩,⟨(R u22 Z1102 22),Z4998,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1964,Z6014,Z1964,Z1964⟩,⟨(R u84 Z2673 84),(R Z6885 u16 16),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z3795,(R Z7738 u94 94),(R (R Z296 u72 72) u86 86)⟩,⟨(R u90 Z1337 90),Z5276,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2078,(R Z6270 u16 16),Z2078,Z2078⟩,⟨Z2846,Z7022,Z2846,Z2846⟩⟩,⟨⟨(R u107 Z548 107),(R Z4234 u112 112),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u95 Z1507 95),Z5709,(R u95 Z1507 95),(R u95 Z1507 95)⟩,⟨(R u107 Z2270 107),Z6480,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u107 Z3028 107),(R (R Z7264 u64 64) u94 94),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u78 Z806 78),Z4585,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1772,Z5792,Z1772,Z1772⟩,⟨(R u113 Z2511 113),Z6729,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R (R Z3313 u112 112) u126 126),(R Z7392 u16 16),(R (R Z3313 u112 112) u126 126),(R (R Z3313 u112 112) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3641,Z7612,(R u1 Z89 1)⟩,⟨(R u22 Z1120 22),(R Z5016 u112 112),(R u22 Z1120 22),(R u22 Z1120 22)⟩,⟨Z1985,(R Z6068 u94 94),Z1985,Z1985⟩,⟨(R u113 Z2725 113),(R Z6926 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u8 Z359 8),Z3858,(R Z7791 u94 94),(R u8 Z359 8)⟩,⟨Z1368,(R Z5303 u112 112),Z1368,Z1368⟩,⟨Z2177,(R Z6314 u94 94),Z2177,Z2177⟩,⟨Z2873,(R Z7065 u16 16),Z2873,Z2873⟩⟩,⟨⟨Z592,Z4490,Z592,Z592⟩,⟨(R u95 (R u87 Z1607 87) 95),Z5729,(R u95 (R u87 Z1607 87) 95),(R u95 (R u87 Z1607 87) 95)⟩,⟨(R u109 Z2313 109),Z6556,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3074 u64 64),(R (R Z7319 u16 16) u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R Z957 u20 20) u23 23),Z4624,(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨(R u107 Z1827 107),Z5813,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2527 49),(R Z6777 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3352,Z7427,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3682,Z7648,(R u8 Z148 8)⟩,⟨(R u95 (R u87 Z1189 87) 95),Z5038,(R u95 (R u87 Z1189 87) 95),(R u95 (R u87 Z1189 87) 95)⟩,⟨Z2018,(R Z6136 u94 94),Z2018,Z2018⟩,⟨(R Z2783 u86 86),(R Z6962 u94 94),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨Z455,Z3882,(R Z7841 u64 64),Z455⟩,⟨(R (R Z1437 u20 20) u26 26),Z5665,(R (R Z1437 u20 20) u26 26),(R (R Z1437 u20 20) u26 26)⟩,⟨(R u43 Z2218 43),Z6402,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2890,Z7131,Z2890,Z2890⟩⟩,⟨⟨(R u45 Z634 45),Z4525,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R (R Z1648 u16 16) u31 31) u64 64),Z5751,(R (R (R Z1648 u16 16) u31 31) u64 64),(R (R (R Z1648 u16 16) u31 31) u64 64)⟩,⟨Z2329,(R Z6588 u94 94),Z2329,Z2329⟩,⟨(R u62 (R u45 Z3108 45) 62),(R Z7337 u16 16),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨(R u84 Z1022 84),(R Z4676 u112 112),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1866,Z5839,Z1866,Z1866⟩,⟨Z2575,Z6812,Z2575,Z2575⟩,⟨Z3434,Z7468,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3519,(R Z7535 u94 94),(R u65 Z26 65)⟩,⟨(R Z1068 u23 23),Z4928,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u109 Z1925 109),(R Z5966 u16 16),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2654 u20 20),(R Z6854 u94 94),(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨(R u65 Z227 65),Z3759,Z7682,(R u65 Z227 65)⟩,⟨(R Z1276 u26 26),Z5259,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u8 Z2059 8),(R Z6240 u16 16),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨(R u87 Z2823 87),Z6997,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z4120,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u84 Z1459 84),Z5692,(R u84 Z1459 84),(R u84 Z1459 84)⟩,⟨(R u107 Z2241 107),Z6452,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u90 Z2988 90),Z7210,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R (R u78 Z723 78) u94 94),Z4566,(R (R u78 Z723 78) u94 94),(R (R u78 Z723 78) u94 94)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5775,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6698 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3237 u31 31),(R (R Z7368 u16 16) u94 94),(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3595,(R Z7579 u94 94),(R u1 Z45 1)⟩,⟨(R u22 Z1106 22),Z5003,(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z1969,(R Z6028 u64 64),Z1969,Z1969⟩,⟨(R u49 Z2682 49),(R Z6892 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u8 Z305 8),Z3820,(R Z7776 u94 94),(R u8 Z305 8)⟩,⟨(R u90 Z1347 90),Z5281,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R Z2098 u72 72),(R Z6280 u16 16),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2853,(R Z7030 u64 64),Z2853,Z2853⟩⟩,⟨⟨(R u107 Z557 107),Z4240,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u22 Z1521 22),Z5713,(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u107 Z2277 107),Z6488,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u107 Z3037 107),(R Z7295 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4592,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1779,(R Z5797 u112 112),Z1779,Z1779⟩,⟨(R u113 Z2515 113),(R Z6739 u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3317,Z7398,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3653,Z7618,(R u1 Z101 1)⟩,⟨(R u87 Z1177 87),Z5022,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1989,Z6086,Z1989,Z1989⟩,⟨(R u62 Z2736 62),Z6936,(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨(R u8 Z366 8),Z3863,(R (R Z7796 u64 64) u94 94),(R u8 Z366 8)⟩,⟨(R Z1386 u31 31),Z5309,(R Z1386 u31 31),(R Z1386 u31 31)⟩,⟨Z2201,Z6334,Z2201,Z2201⟩,⟨Z2878,(R Z7073 u94 94),Z2878,Z2878⟩⟩,⟨⟨Z608,(R Z4495 u112 112),Z608,Z608⟩,⟨(R u95 Z1611 95),Z5734,(R u95 Z1611 95),(R u95 Z1611 95)⟩,⟨(R u109 Z2317 109),(R Z6567 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3079,(R (R Z7323 u16 16) u94 94),Z3079,Z3079⟩⟩,⟨⟨(R u87 (R u84 Z967 84) 87),(R Z4632 u112 112),(R u87 (R u84 Z967 84) 87),(R u87 (R u84 Z967 84) 87)⟩,⟨Z1840,Z5819,Z1840,Z1840⟩,⟨(R u49 Z2531 49),(R Z6784 u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3392,Z7431,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3707,(R Z7655 u94 94),(R u8 Z159 8)⟩,⟨(R u87 Z1193 87),Z5043,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2028,(R Z6168 u64 64),Z2028,Z2028⟩,⟨Z2787,Z6967,Z2787,Z2787⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3886,(R Z7847 u64 64),(R (R Z480 u14 14) u26 26)⟩,⟨(R u90 Z1442 90),Z5669,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u43 Z2224 43),(R Z6414 u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u49 Z2908 49),(R Z7140 u94 94),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4532,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u95 Z1657 95),(R Z5756 u112 112),(R u95 Z1657 95),(R u95 Z1657 95)⟩,⟨(R u45 Z2334 45),(R Z6596 u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 Z3143 109),(R Z7341 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u84 Z1027 84),Z4690,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1875,(R Z5846 u112 112),Z1875,Z1875⟩,⟨(R u49 Z2588 49),(R Z6820 u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3463,Z7475,Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3489,Z7484,(R u1 Z5 1)⟩,⟨(R u84 Z1032 84),(R Z4700 u112 112),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1886,(R Z5856 u112 112),Z1886,Z1886⟩,⟨(R u113 Z2614 113),Z6826,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3716,Z7667,(R u84 Z181 84)⟩,⟨(R u22 Z1216 22),(R Z5050 u112 112),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2046,Z6186,Z2046,Z2046⟩,⟨(R Z2809 u23 23),Z6972,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u78 Z486 78),Z4080,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u84 Z1447 84),Z5676,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u107 Z2229 107),Z6428,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2946,(R Z7162 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u78 Z698 78),Z4544,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1668,Z5762,Z1668,Z1668⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6650 u64 64),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R Z3153 u126 126),(R (R Z7352 u16 16) u64 64),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3553,(R Z7563 u64 64),(R u65 Z32 65)⟩,⟨(R Z1093 u86 86),Z4936,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1943,Z5990,Z1943,Z1943⟩,⟨(R u84 Z2664 84),Z6870,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z244,Z3764,(R Z7700 u94 94),Z244⟩,⟨(R u90 Z1284 90),Z5268,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u8 Z2064 8),(R Z6252 u16 16),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R u87 Z2832 87),(R Z7005 u94 94),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u43 Z525 43),Z4216,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1484,(R Z5698 u112 112),Z1484,Z1484⟩,⟨(R u43 Z2246 43),Z6466,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u43 Z3005 43),(R Z7229 u94 94),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R (R Z749 u16 16) u31 31),(R Z4572 u112 112),(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,⟨Z1753,(R Z5782 u112 112),Z1753,Z1753⟩,⟨(R u49 Z2499 49),Z6713,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u95 Z3252 95),(R Z7383 u16 16),(R u95 Z3252 95),(R u95 Z3252 95)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3618,(R Z7598 u94 94),(R u65 Z66 65)⟩,⟨(R u22 Z1111 22),Z5008,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z1976,Z6046,Z1976,Z1976⟩,⟨(R u113 Z2708 113),Z6905,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u87 Z343 87),Z3829,(R Z7782 u94 94),(R u87 Z343 87)⟩,⟨(R (R u90 Z1355 90) u94 94),Z5288,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6290 u16 16) u64 64),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2866 u64 64),(R Z7053 u16 16),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z573,Z4471,Z573,Z573⟩,⟨(R u95 (R u87 Z1600 87) 95),(R Z5720 u112 112),(R u95 (R u87 Z1600 87) 95),(R u95 (R u87 Z1600 87) 95)⟩,⟨(R u45 Z2301 45),(R Z6530 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3047,(R Z7303 u16 16),Z3047,Z3047⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4602 u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u43 Z1789 43),Z5803,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2520 113),(R Z6766 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3322,(R Z7414 u94 94),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3670,Z7627,(R u65 Z118 65)⟩,⟨(R u95 (R u87 Z1182 87) 95),Z5028,(R u95 (R u87 Z1182 87) 95),(R u95 (R u87 Z1182 87) 95)⟩,⟨Z1994,(R Z6108 u16 16),Z1994,Z1994⟩,⟨(R u62 Z2751 62),Z6942,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z3875,(R Z7829 u64 64),(R (R u8 Z377 8) u16 16)⟩,⟨Z1413,Z5657,Z1413,Z1413⟩,⟨Z2206,Z6350,Z2206,Z2206⟩,⟨Z2883,(R Z7098 u94 94),Z2883,Z2883⟩⟩,⟨⟨Z614,Z4510,Z614,Z614⟩,⟨(R u95 (R u87 Z1616 87) 95),Z5740,(R u95 (R u87 Z1616 87) 95),(R u95 (R u87 Z1616 87) 95)⟩,⟨(R u109 Z2322 109),(R Z6578 u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3099,(R Z7329 u16 16),Z3099,Z3099⟩⟩,⟨⟨(R u87 Z981 87),Z4652,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1852,(R Z5828 u112 112),Z1852,Z1852⟩,⟨(R u113 Z2552 113),(R Z6792 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3415,(R Z7454 u94 94),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3498,(R Z7503 u94 94),(R u65 Z19 65)⟩,⟨(R u84 Z1037 84),Z4717,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1890,(R Z5865 u112 112),Z1890,Z1890⟩,⟨Z2639,Z6842,Z2639,Z2639⟩⟩,⟨⟨(R Z189 u72 72),Z3724,Z7673,(R Z189 u72 72)⟩,⟨(R u87 (R u84 Z1234 84) 87),Z5248,(R u87 (R u84 Z1234 84) 87),(R u87 (R u84 Z1234 84) 87)⟩,⟨Z2050,Z6206,Z2050,Z2050⟩,⟨Z2816,Z6977,Z2816,Z2816⟩⟩,⟨⟨(R u78 Z496 78),Z4096,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u90 Z1451 90),(R Z5682 u112 112),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u107 Z2234 107),Z6438,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u62 Z2957 62),(R Z7184 u16 16),(R u62 Z2957 62),(R u62 Z2957 62)⟩⟩,⟨⟨(R u78 Z712 78),Z4552,(R u78 Z712 78),(R u78 Z712 78)⟩,⟨(R Z1677 u94 94),Z5767,(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6670 u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R (R u62 Z3181 62) u64 64),(R Z7360 u16 16),(R (R u62 Z3181 62) u64 64),(R (R u62 Z3181 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3575,Z7571,(R u1 Z37 1)⟩,⟨(R u22 Z1099 22),Z4994,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1956,Z6006,Z1956,Z1956⟩,⟨(R u84 Z2670 84),Z6874,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u22 (R u8 Z263 8) 22),Z3774,(R Z7735 u94 94),(R u22 (R u8 Z263 8) 22)⟩,⟨Z1306,(R Z5272 u112 112),Z1306,Z1306⟩,⟨(R u8 Z2068 8),(R Z6265 u16 16),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2841,Z7016,Z2841,Z2841⟩⟩,⟨⟨(R u107 Z542 107),Z4228,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u95 Z1504 95),Z5704,(R u95 Z1504 95),(R u95 Z1504 95)⟩,⟨(R u43 Z2250 43),Z6474,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u43 Z3016 43),(R Z7259 u94 94),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u95 Z764 95),Z4576,(R u95 Z764 95),(R u95 Z764 95)⟩,⟨Z1768,Z5789,Z1768,Z1768⟩,⟨(R u113 Z2508 113),Z6724,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3299,(R Z7388 u16 16),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3633,(R Z7602 u94 94),(R u65 Z70 65)⟩,⟨(R u22 Z1115 22),Z5013,(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z1982,Z6056,Z1982,Z1982⟩,⟨(R u113 Z2718 113),(R Z6919 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u8 Z354 8),Z3847,(R Z7787 u94 94),(R u8 Z354 8)⟩,⟨Z1360,(R Z5298 u112 112),Z1360,Z1360⟩,⟨Z2155,Z6302,Z2155,Z2155⟩,⟨Z2870,(R (R Z7059 u16 16) u94 94),Z2870,Z2870⟩⟩,⟨⟨(R Z588 u16 16),Z4480,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u95 Z1604 95),Z5726,(R u95 Z1604 95),(R u95 Z1604 95)⟩,⟨(R u45 Z2310 45),Z6548,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3068,(R (R Z7311 u16 16) u94 94),Z3068,Z3068⟩⟩,⟨⟨(R u90 (R u84 Z923 84) 90),Z4612,(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨(R u107 Z1815 107),(R Z5808 u112 112),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2524 49),(R Z6773 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3327,Z7420,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z139,Z3675,(R Z7642 u64 64),Z139⟩,⟨(R u87 Z1186 87),Z5032,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2008,Z6124,Z2008,Z2008⟩,⟨Z2772,Z6959,Z2772,Z2772⟩⟩,⟨⟨(R u1 Z414 1),Z3879,Z7837,(R u1 Z414 1)⟩,⟨Z1432,Z5662,Z1432,Z1432⟩,⟨(R u43 Z2214 43),Z6386,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2887,Z7112,Z2887,Z2887⟩⟩,⟨⟨Z618,Z4518,Z618,Z618⟩,⟨Z1625,(R Z5746 u112 112),Z1625,Z1625⟩,⟨(R u109 Z2326 109),(R Z6585 u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3103,(R Z7333 u16 16),Z3103,Z3103⟩⟩,⟨⟨(R u84 Z1019 84),Z4672,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1859,Z5834,Z1859,Z1859⟩,⟨(R u113 Z2556 113),Z6806,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3427,(R Z7458 u94 94),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3505,(R Z7532 u94 94),(R u65 Z23 65)⟩,⟨(R u84 Z1041 84),Z4728,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1913,Z5956,Z1913,Z1913⟩,⟨(R Z2651 u20 20),(R Z6851 u94 94),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u65 Z221 65),Z3738,Z7678,(R u65 Z221 65)⟩,⟨Z1267,(R Z5253 u112 112),Z1267,Z1267⟩,⟨(R u8 Z2056 8),(R Z6230 u64 64),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R u87 Z2820 87),(R Z6981 u64 64),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u90 Z501 90),Z4108,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u90 Z1455 90),Z5687,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u107 Z2238 107),(R Z6446 u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u90 Z2976 90),(R Z7193 u94 94),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R (R u78 Z720 78) u94 94),Z4560,(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5771,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R Z2456 u64 64),(R Z6688 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R (R Z3234 u31 31) u64 64),(R (R Z7365 u16 16) u94 94),(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3586,Z7575,(R u1 Z42 1)⟩,⟨(R u22 Z1103 22),Z4999,(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z1965,Z6018,Z1965,Z1965⟩,⟨(R u84 Z2674 84),Z6886,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨Z300,Z3799,(R (R Z7740 u64 64) u94 94),Z300⟩,⟨(R u90 Z1341 90),Z5278,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2081,(R Z6272 u16 16),Z2081,Z2081⟩,⟨Z2847,Z7023,Z2847,Z2847⟩⟩,⟨⟨(R u107 Z551 107),(R Z4235 u112 112),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1509,Z5710,Z1509,Z1509⟩,⟨(R u107 Z2271 107),Z6482,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u107 Z3031 107),Z7279,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u78 Z815 78),Z4586,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1774,Z5793,Z1774,Z1774⟩,⟨(R u113 Z2512 113),(R Z6730 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R (R Z3314 u112 112) u126 126),(R Z7393 u16 16),(R (R Z3314 u112 112) u126 126),(R (R Z3314 u112 112) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3644,Z7613,(R u1 Z91 1)⟩,⟨(R u22 Z1121 22),Z5017,(R u22 Z1121 22),(R u22 Z1121 22)⟩,⟨Z1986,Z6074,Z1986,Z1986⟩,⟨(R u113 Z2726 113),(R Z6928 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u8 Z360 8),Z3859,(R Z7792 u94 94),(R u8 Z360 8)⟩,⟨(R Z1383 u31 31),(R Z5304 u112 112),(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨Z2178,(R Z6316 u94 94),Z2178,Z2178⟩,⟨Z2874,(R Z7066 u16 16),Z2874,Z2874⟩⟩,⟨⟨Z597,Z4492,Z597,Z597⟩,⟨(R u95 Z1608 95),Z5731,(R u95 Z1608 95),(R u95 Z1608 95)⟩,⟨(R u109 Z2314 109),Z6560,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3075 u64 64),(R Z7320 u16 16),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R Z958 u20 20) u23 23),Z4625,(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨(R u107 Z1828 107),Z5815,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2528 49),(R (R Z6778 u16 16) u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3357,Z7428,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3683,(R Z7651 u64 64),(R u8 Z152 8)⟩,⟨(R u87 Z1190 87),Z5039,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2020,Z6146,Z2020,Z2020⟩,⟨(R (R Z2784 u86 86) u126 126),Z6964,(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩⟩,⟨⟨Z459,Z3883,Z7843,Z459⟩,⟨(R (R Z1439 u20 20) u26 26),Z5666,(R (R Z1439 u20 20) u26 26),(R (R Z1439 u20 20) u26 26)⟩,⟨(R u43 Z2221 43),Z6404,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2891,(R Z7136 u64 64),Z2891,Z2891⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4527,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R (R (R Z1649 u16 16) u31 31) u64 64),Z5753,(R (R (R Z1649 u16 16) u31 31) u64 64),(R (R (R Z1649 u16 16) u31 31) u64 64)⟩,⟨(R u45 Z2330 45),(R Z6590 u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u62 (R u45 Z3113 45) 62),(R Z7338 u16 16),(R u62 (R u45 Z3113 45) 62),(R u62 (R u45 Z3113 45) 62)⟩⟩,⟨⟨(R u84 Z1023 84),Z4680,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1867,Z5840,Z1867,Z1867⟩,⟨(R u49 Z2576 49),Z6813,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3437,Z7469,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3521,(R Z7536 u94 94),(R u65 Z27 65)⟩,⟨(R u87 Z1082 87),Z4929,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u109 Z1930 109),Z5974,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2659,(R (R Z6855 u64 64) u94 94),Z2659,Z2659⟩⟩,⟨⟨(R u65 Z231 65),Z3760,Z7683,(R u65 Z231 65)⟩,⟨(R Z1278 u26 26),Z5262,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2060,(R Z6242 u16 16),Z2060,Z2060⟩,⟨Z2827,(R Z7000 u64 64),Z2827,Z2827⟩⟩,⟨⟨(R u90 Z505 90),Z4206,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1466,(R Z5693 u112 112),Z1466,Z1466⟩,⟨Z2242,Z6454,Z2242,Z2242⟩,⟨(R u90 Z2992 90),Z7215,(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨Z724,Z4568,Z724,Z724⟩,⟨Z1731,Z5776,Z1731,Z1731⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6700 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3239,(R (R (R Z7369 u16 16) u64 64) u94 94),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3613,(R Z7587 u64 64),(R u65 Z62 65)⟩,⟨(R u22 Z1107 22),Z5004,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z1970,Z6030,Z1970,Z1970⟩,⟨(R u49 Z2687 49),Z6895,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u8 Z309 8),Z3823,(R Z7777 u94 94),(R u8 Z309 8)⟩,⟨(R u90 Z1348 90),Z5282,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R (R Z2099 u72 72) u112 112),(R Z6282 u16 16),(R (R Z2099 u72 72) u112 112),(R (R Z2099 u72 72) u112 112)⟩,⟨Z2856,Z7031,Z2856,Z2856⟩⟩,⟨⟨(R u107 Z558 107),Z4244,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u62 Z1523 62),Z5714,(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u107 Z2278 107),(R Z6490 u64 64),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u107 Z3041 107),(R (R Z7298 u16 16) u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4594,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1780,Z5798,Z1780,Z1780⟩,⟨(R u113 Z2516 113),Z6742,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3318,Z7399,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3654,Z7619,(R u1 Z104 1)⟩,⟨(R u87 Z1178 87),Z5023,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1990,Z6094,Z1990,Z1990⟩,⟨(R u62 (R u22 Z2743 22) 62),(R Z6937 u94 94),(R u62 (R u22 Z2743 22) 62),(R u62 (R u22 Z2743 22) 62)⟩⟩,⟨⟨(R u8 Z369 8),Z3866,Z7819,(R u8 Z369 8)⟩,⟨(R u95 Z1387 95),Z5653,(R u95 Z1387 95),(R u95 Z1387 95)⟩,⟨Z2202,Z6336,Z2202,Z2202⟩,⟨Z2879,Z7078,Z2879,Z2879⟩⟩,⟨⟨Z609,(R Z4496 u112 112),Z609,Z609⟩,⟨(R u95 (R u87 Z1612 87) 95),Z5735,(R u95 (R u87 Z1612 87) 95),(R u95 (R u87 Z1612 87) 95)⟩,⟨(R u109 Z2318 109),(R Z6568 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3080,(R Z7325 u16 16),Z3080,Z3080⟩⟩,⟨⟨(R u87 (R u84 Z968 84) 87),Z4636,(R u87 (R u84 Z968 84) 87),(R u87 (R u84 Z968 84) 87)⟩,⟨Z1843,(R Z5823 u112 112),Z1843,Z1843⟩,⟨(R u49 Z2532 49),Z6786,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3395,Z7432,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3708,(R Z7656 u94 94),(R Z165 u20 20)⟩,⟨(R u95 (R u87 Z1194 87) 95),Z5044,(R u95 (R u87 Z1194 87) 95),(R u95 (R u87 Z1194 87) 95)⟩,⟨Z2029,(R Z6172 u16 16),Z2029,Z2029⟩,⟨Z2790,Z6968,Z2790,Z2790⟩⟩,⟨⟨(R (R Z482 u14 14) u26 26),Z3906,(R Z7848 u64 64),(R (R Z482 u14 14) u26 26)⟩,⟨(R u90 Z1443 90),Z5671,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u43 Z2225 43),(R Z6416 u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u113 Z2924 113),(R Z7141 u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4534 u112 112),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u95 Z1658 95),Z5757,(R u95 Z1658 95),(R u95 Z1658 95)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z6598 u64 64) u94 94),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨(R u109 Z3145 109),(R (R Z7342 u16 16) u64 64),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u84 Z1028 84),Z4692,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1876,Z5849,Z1876,Z1876⟩,⟨(R u49 Z2591 49),Z6822,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3464,Z7476,Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3493,(R Z7485 u64 64),(R u1 Z6 1)⟩,⟨(R u84 Z1033 84),(R Z4706 u112 112),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1887,Z5857,Z1887,Z1887⟩,⟨Z2626,(R Z6828 u64 64),Z2626,Z2626⟩⟩,⟨⟨Z182,Z3718,Z7668,Z182⟩,⟨(R u22 (R u8 Z1217 8) 22),Z5051,(R u22 (R u8 Z1217 8) 22),(R u22 (R u8 Z1217 8) 22)⟩,⟨Z2047,Z6188,Z2047,Z2047⟩,⟨(R Z2810 u23 23),(R Z6973 u94 94),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u90 Z488 90),Z4084,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u84 Z1448 84),Z5677,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u107 Z2230 107),Z6430,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u62 Z2947 62),(R Z7175 u16 16),(R u62 Z2947 62),(R u62 Z2947 62)⟩⟩,⟨⟨(R u78 Z699 78),Z4549,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1669,(R Z5763 u112 112),Z1669,Z1669⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6658,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u62 Z3176 62),(R (R Z7353 u16 16) u94 94),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3555,Z7567,(R u65 Z34 65)⟩,⟨(R u22 Z1096 22),Z4991,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1946,(R Z5994 u94 94),Z1946,Z1946⟩,⟨Z2665,Z6871,Z2665,Z2665⟩⟩,⟨⟨Z247,Z3765,(R Z7701 u94 94),Z247⟩,⟨(R u90 Z1286 90),Z5269,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u8 Z2065 8),(R Z6256 u16 16),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨(R u87 Z2833 87),(R Z7006 u94 94),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u43 Z530 43),Z4218,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R Z1489 u31 31),(R Z5699 u112 112),(R Z1489 u31 31),(R Z1489 u31 31)⟩,⟨(R u43 Z2247 43),Z6468,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u43 Z3007 43),Z7234,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z752,Z4573,Z752,Z752⟩,⟨Z1754,Z5783,Z1754,Z1754⟩,⟨(R u49 Z2505 49),Z6718,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3258,(R Z7384 u16 16),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3619,(R Z7599 u94 94),(R u65 Z67 65)⟩,⟨(R u22 Z1112 22),Z5009,(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z1979,Z6050,Z1979,Z1979⟩,⟨(R u113 Z2712 113),(R Z6908 u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u87 Z345 87),Z3830,(R Z7783 u94 94),(R u87 Z345 87)⟩,⟨(R (R u90 Z1356 90) u94 94),Z5289,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6292 u16 16) u64 64),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2867,(R Z7055 u16 16),Z2867,Z2867⟩⟩,⟨⟨Z579,Z4472,Z579,Z579⟩,⟨(R u95 Z1601 95),Z5721,(R u95 Z1601 95),(R u95 Z1601 95)⟩,⟨(R u45 Z2306 45),(R Z6534 u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3052,(R (R Z7306 u16 16) u64 64),Z3052,Z3052⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4603 u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u43 Z1802 43),Z5804,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2521 113),(R Z6767 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3323,Z7417,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3671,(R Z7629 u64 64),(R u65 Z125 65)⟩,⟨(R u95 (R u87 Z1183 87) 95),Z5029,(R u95 (R u87 Z1183 87) 95),(R u95 (R u87 Z1183 87) 95)⟩,⟨Z1995,Z6112,Z1995,Z1995⟩,⟨(R u62 (R u22 Z2752 22) 62),Z6943,(R u62 (R u22 Z2752 22) 62),(R u62 (R u22 Z2752 22) 62)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z3876,Z7833,(R (R u8 Z378 8) u16 16)⟩,⟨Z1419,(R Z5658 u112 112),Z1419,Z1419⟩,⟨(R u43 Z2210 43),Z6354,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2884,Z7101,Z2884,Z2884⟩⟩,⟨⟨Z615,Z4512,Z615,Z615⟩,⟨(R u95 Z1617 95),Z5742,(R u95 Z1617 95),(R u95 Z1617 95)⟩,⟨(R u109 Z2323 109),(R Z6580 u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3100,(R Z7330 u16 16),Z3100,Z3100⟩⟩,⟨⟨(R u84 Z1016 84),(R Z4656 u112 112),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1853,(R Z5829 u112 112),Z1853,Z1853⟩,⟨(R u113 Z2553 113),(R Z6797 u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3417,(R Z7455 u94 94),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3500,Z7506,(R u65 Z20 65)⟩,⟨(R u84 Z1038 84),Z4719,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u45 Z1892 45),(R Z5867 u112 112),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2645,(R Z6847 u64 64),Z2645,Z2645⟩⟩,⟨⟨Z194,Z3733,Z7674,Z194⟩,⟨(R u87 Z1236 87),Z5249,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2051,Z6210,Z2051,Z2051⟩,⟨(R u87 Z2817 87),Z6978,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z4100,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u90 Z1452 90),Z5683,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u107 Z2235 107),Z6440,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u62 Z2958 62),(R (R Z7187 u16 16) u64 64),(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨(R u78 Z715 78),Z4554,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1678,Z5768,Z1678,Z1678⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6674,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R (R u62 Z3182 62) u64 64),(R (R Z7361 u16 16) u64 64),(R (R u62 Z3182 62) u64 64),(R (R u62 Z3182 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3578,Z7572,(R u1 Z38 1)⟩,⟨(R u22 Z1100 22),Z4996,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1959,Z6008,Z1959,Z1959⟩,⟨Z2671,(R Z6880 u64 64),Z2671,Z2671⟩⟩,⟨⟨(R u78 Z282 78),Z3793,(R Z7736 u94 94),(R u78 Z282 78)⟩,⟨(R u90 Z1335 90),Z5273,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u8 Z2069 8),(R Z6266 u16 16),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2843,Z7018,Z2843,Z2843⟩⟩,⟨⟨(R u107 Z545 107),Z4232,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u95 Z1505 95),Z5706,(R u95 Z1505 95),(R u95 Z1505 95)⟩,⟨(R u43 Z2251 43),Z6476,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u43 Z3018 43),(R Z7260 u94 94),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z772,Z4578,Z772,Z772⟩,⟨Z1769,Z5790,Z1769,Z1769⟩,⟨(R u113 Z2509 113),Z6725,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3308,(R Z7389 u16 16),Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3637,(R Z7603 u94 94),(R u65 Z71 65)⟩,⟨(R u22 Z1116 22),Z5014,(R u22 Z1116 22),(R u22 Z1116 22)⟩,⟨Z1983,Z6062,Z1983,Z1983⟩,⟨(R u113 Z2719 113),(R Z6920 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u8 Z356 8),Z3849,(R Z7788 u94 94),(R u8 Z356 8)⟩,⟨Z1362,Z5299,Z1362,Z1362⟩,⟨Z2175,Z6304,Z2175,Z2175⟩,⟨Z2871,(R Z7062 u16 16),Z2871,Z2871⟩⟩,⟨⟨(R Z590 u16 16),Z4484,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u95 Z1605 95),(R Z5727 u112 112),(R u95 Z1605 95),(R u95 Z1605 95)⟩,⟨(R u45 Z2311 45),Z6550,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3072,(R Z7315 u16 16),Z3072,Z3072⟩⟩,⟨⟨(R u90 (R u84 Z924 84) 90),Z4618,(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨(R u107 Z1818 107),(R Z5810 u112 112),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2525 49),(R Z6774 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3328,(R Z7422 u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z141,Z3677,(R Z7643 u94 94),Z141⟩,⟨(R u87 Z1187 87),Z5033,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2012,Z6132,Z2012,Z2012⟩,⟨(R Z2781 u126 126),Z6960,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u65 Z440 65),Z3880,Z7838,(R u65 Z440 65)⟩,⟨(R (R Z1434 u20 20) u26 26),Z5663,(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨(R u43 Z2216 43),Z6394,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2888,(R Z7117 u64 64),Z2888,Z2888⟩⟩,⟨⟨(R u45 Z631 45),Z4520,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1636,Z5747,Z1636,Z1636⟩,⟨(R u109 Z2327 109),(R Z6586 u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3104,(R (R Z7334 u16 16) u94 94),Z3104,Z3104⟩⟩,⟨⟨(R u84 Z1020 84),(R Z4673 u112 112),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1862,Z5836,Z1862,Z1862⟩,⟨(R u113 Z2557 113),(R Z6809 u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3432,(R Z7459 u94 94),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3506,(R Z7533 u94 94),(R u65 Z24 65)⟩,⟨Z1042,Z4926,Z1042,Z1042⟩,⟨(R u109 Z1918 109),Z5962,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2652 u20 20),(R Z6852 u94 94),(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R u65 Z225 65),Z3756,Z7679,(R u65 Z225 65)⟩,⟨Z1273,Z5254,Z1273,Z1273⟩,⟨Z2057,(R Z6234 u16 16),Z2057,Z2057⟩,⟨Z2821,(R Z6983 u94 94),Z2821,Z2821⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z4112,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u84 Z1457 84),(R Z5688 u112 112),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u107 Z2239 107),(R Z6448 u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u90 Z2982 90),Z7203,(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R (R u78 Z721 78) u94 94),Z4562,(R (R u78 Z721 78) u94 94),(R (R u78 Z721 78) u94 94)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5773,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2457 u16 16),Z6690,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R (R Z3235 u31 31) u64 64),(R (R Z7366 u16 16) u94 94),(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3589,Z7576,(R u1 Z43 1)⟩,⟨(R u22 Z1104 22),Z5001,(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1966,(R Z6025 u64 64),Z1966,Z1966⟩,⟨Z2675,Z6888,Z2675,Z2675⟩⟩,⟨⟨(R u8 Z302 8),Z3800,(R Z7758 u64 64),(R u8 Z302 8)⟩,⟨(R u90 Z1342 90),Z5279,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2087,(R Z6274 u16 16),Z2087,Z2087⟩,⟨Z2850,(R Z7026 u64 64),Z2850,Z2850⟩⟩,⟨⟨(R u107 Z554 107),(R Z4236 u112 112),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1510,Z5711,Z1510,Z1510⟩,⟨(R u107 Z2272 107),Z6484,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u107 Z3033 107),(R Z7289 u64 64),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R (R Z828 u72 72) u112 112),Z4587,(R (R Z828 u72 72) u112 112),(R (R Z828 u72 72) u112 112)⟩,⟨Z1775,Z5795,Z1775,Z1775⟩,⟨(R u113 Z2513 113),(R Z6732 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3315 u112 112),(R (R Z7394 u16 16) u64 64),(R Z3315 u112 112),(R Z3315 u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3649,Z7614,(R u1 Z92 1)⟩,⟨(R u87 Z1175 87),Z5018,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1987,Z6078,Z1987,Z1987⟩,⟨Z2731,Z6933,Z2731,Z2731⟩⟩,⟨⟨(R u8 Z363 8),Z3860,(R (R Z7793 u64 64) u94 94),(R u8 Z363 8)⟩,⟨Z1384,(R Z5306 u112 112),Z1384,Z1384⟩,⟨Z2195,Z6326,Z2195,Z2195⟩,⟨Z2876,(R (R Z7067 u16 16) u64 64),Z2876,Z2876⟩⟩,⟨⟨Z602,(R Z4493 u112 112),Z602,Z602⟩,⟨(R u95 (R u87 Z1609 87) 95),Z5732,(R u95 (R u87 Z1609 87) 95),(R u95 (R u87 Z1609 87) 95)⟩,⟨(R u109 Z2315 109),(R Z6565 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3077 u64 64),(R Z7321 u16 16),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R (R Z959 u20 20) u23 23),Z4627,(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨(R u107 Z1830 107),Z5817,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2529 49),Z6780,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3359,Z7429,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3684,(R Z7653 u94 94),(R u8 Z154 8)⟩,⟨(R u95 (R u87 Z1191 87) 95),Z5041,(R u95 (R u87 Z1191 87) 95),(R u95 (R u87 Z1191 87) 95)⟩,⟨Z2021,Z6148,Z2021,Z2021⟩,⟨(R (R Z2785 u86 86) u126 126),Z6965,(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨Z463,Z3884,Z7844,Z463⟩,⟨(R u90 Z1440 90),(R Z5667 u112 112),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u43 Z2222 43),Z6406,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2892,(R Z7138 u94 94),Z2892,Z2892⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4528,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R (R (R Z1650 u16 16) u31 31) u64 64),Z5754,(R (R (R Z1650 u16 16) u31 31) u64 64),(R (R (R Z1650 u16 16) u31 31) u64 64)⟩,⟨(R u45 Z2331 45),(R Z6592 u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u62 (R u45 Z3115 45) 62),(R Z7339 u16 16),(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨(R u84 Z1024 84),Z4682,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1870,Z5842,Z1870,Z1870⟩,⟨(R u49 Z2578 49),Z6814,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3460,Z7470,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3527,(R (R Z7538 u64 64) u94 94),(R u65 Z28 65)⟩,⟨(R u87 Z1083 87),Z4931,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u109 Z1931 109),Z5978,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u84 Z2661 84),Z6863,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u65 Z232 65),Z3761,(R Z7684 u64 64),(R u65 Z232 65)⟩,⟨(R Z1279 u26 26),(R Z5263 u112 112),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2061,(R Z6244 u16 16),Z2061,Z2061⟩,⟨(R u87 Z2828 87),(R Z7002 u94 94),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z512,Z4208,Z512,Z512⟩,⟨Z1471,Z5694,Z1471,Z1471⟩,⟨(R u43 Z2243 43),Z6456,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z2993 u126 126),(R Z7218 u94 94),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4569 u112 112),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1742,Z5778,Z1742,Z1742⟩,⟨(R u49 Z2490 49),(R Z6708 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u95 Z3241 95),(R Z7377 u16 16),(R u95 Z3241 95),(R u95 Z3241 95)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3614,(R Z7588 u94 94),(R u65 Z63 65)⟩,⟨(R u22 Z1108 22),Z5005,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1972,(R Z6040 u16 16),Z1972,Z1972⟩,⟨(R u49 Z2688 49),Z6897,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z326 u23 23),Z3824,(R Z7778 u94 94),(R Z326 u23 23)⟩,⟨(R u90 Z1349 90),Z5284,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R (R Z2100 u72 72) u112 112),(R Z6284 u16 16),(R (R Z2100 u72 72) u112 112),(R (R Z2100 u72 72) u112 112)⟩,⟨Z2859,Z7032,Z2859,Z2859⟩⟩,⟨⟨Z559,Z4252,Z559,Z559⟩,⟨(R u62 (R u22 Z1528 22) 62),Z5716,(R u62 (R u22 Z1528 22) 62),(R u62 (R u22 Z1528 22) 62)⟩,⟨(R Z2294 u112 112),(R Z6492 u64 64),(R Z2294 u112 112),(R Z2294 u112 112)⟩,⟨(R u107 Z3042 107),(R Z7300 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4596,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1781,Z5799,Z1781,Z1781⟩,⟨(R u113 Z2517 113),(R Z6747 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3319,(R Z7402 u94 94),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3656,(R Z7622 u64 64),(R u65 Z115 65)⟩,⟨(R u95 (R u87 Z1179 87) 95),(R Z5024 u112 112),(R u95 (R u87 Z1179 87) 95),(R u95 (R u87 Z1179 87) 95)⟩,⟨Z1991,(R Z6098 u64 64),Z1991,Z1991⟩,⟨(R u62 Z2748 62),Z6939,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R u8 Z372 8),Z3868,Z7820,(R u8 Z372 8)⟩,⟨(R u95 Z1392 95),Z5654,(R u95 Z1392 95),(R u95 Z1392 95)⟩,⟨Z2203,Z6340,Z2203,Z2203⟩,⟨Z2880,(R Z7081 u64 64),Z2880,Z2880⟩⟩,⟨⟨Z610,Z4498,Z610,Z610⟩,⟨(R u95 (R u87 Z1613 87) 95),Z5737,(R u95 (R u87 Z1613 87) 95),(R u95 (R u87 Z1613 87) 95)⟩,⟨(R u109 Z2319 109),(R Z6574 u94 94),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3089,(R Z7326 u16 16),Z3089,Z3089⟩⟩,⟨⟨(R u87 (R u84 Z969 84) 87),Z4640,(R u87 (R u84 Z969 84) 87),(R u87 (R u84 Z969 84) 87)⟩,⟨Z1847,Z5824,Z1847,Z1847⟩,⟨(R u113 Z2549 113),Z6787,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3399,(R Z7433 u64 64),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3710,(R Z7657 u94 94),(R u84 Z175 84)⟩,⟨(R u87 Z1197 87),Z5046,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2032,Z6178,Z2032,Z2032⟩,⟨Z2793,Z6969,Z2793,Z2793⟩⟩,⟨⟨(R Z483 u26 26),Z3946,(R Z7850 u64 64),(R Z483 u26 26)⟩,⟨(R u84 Z1444 84),Z5673,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u107 Z2226 107),Z6422,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u113 Z2928 113),(R (R Z7144 u64 64) u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4536 u112 112),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u95 Z1659 95),Z5758,(R u95 Z1659 95),(R u95 Z1659 95)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z6600 u64 64) u94 94),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨(R u109 Z3147 109),(R (R Z7344 u16 16) u94 94),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u84 Z1029 84),(R Z4693 u112 112),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1879,Z5851,Z1879,Z1879⟩,⟨(R u113 Z2602 113),Z6823,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3465,(R Z7478 u64 64),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3495,Z7489,(R u1 Z9 1)⟩,⟨(R u84 Z1034 84),(R Z4708 u112 112),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1888,Z5859,Z1888,Z1888⟩,⟨Z2628,(R Z6830 u94 94),Z2628,Z2628⟩⟩,⟨⟨(R u84 Z183 84),Z3719,Z7669,(R u84 Z183 84)⟩,⟨(R u8 Z1221 8),Z5053,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2048,(R Z6198 u94 94),Z2048,Z2048⟩,⟨(R Z2813 u23 23),Z6975,(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z4088,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1449,Z5679,Z1449,Z1449⟩,⟨(R u107 Z2232 107),Z6434,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2949,(R Z7176 u16 16),Z2949,Z2949⟩⟩,⟨⟨(R u78 Z702 78),Z4550,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1670,Z5764,Z1670,Z1670⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6662,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R (R u62 Z3179 62) u64 64),(R Z7357 u16 16),(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3560,Z7568,Z35⟩,⟨(R u22 Z1097 22),Z4992,(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z1949,(R Z5996 u94 94),Z1949,Z1949⟩,⟨(R u84 Z2667 84),Z6872,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u8 Z251 8),Z3767,(R (R Z7704 u64 64) u94 94),(R u8 Z251 8)⟩,⟨(R u90 Z1287 90),Z5270,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2066,(R (R Z6258 u16 16) u94 94),Z2066,Z2066⟩,⟨Z2834,(R Z7007 u94 94),Z2834,Z2834⟩⟩,⟨⟨(R u43 Z531 43),Z4220,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1490 u31 31),(R Z5701 u112 112),(R Z1490 u31 31),(R Z1490 u31 31)⟩,⟨(R u43 Z2248 43),Z6470,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u43 Z3009 43),(R Z7237 u64 64),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u95 Z756 95),Z4574,(R u95 Z756 95),(R u95 Z756 95)⟩,⟨Z1755,Z5785,Z1755,Z1755⟩,⟨(R u113 Z2506 113),Z6719,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3295,(R Z7385 u16 16),Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3620,(R Z7600 u94 94),(R u65 Z68 65)⟩,⟨(R u22 Z1113 22),Z5011,(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1980,Z6052,Z1980,Z1980⟩,⟨(R u113 Z2713 113),Z6910,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u87 Z346 87),Z3831,(R Z7784 u94 94),(R u87 Z346 87)⟩,⟨(R (R u90 Z1358 90) u94 94),Z5291,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6298,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2868,(R Z7056 u16 16),Z2868,Z2868⟩⟩,⟨⟨(R Z586 u16 16),Z4474,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u95 Z1602 95),Z5722,(R u95 Z1602 95),(R u95 Z1602 95)⟩,⟨(R u45 Z2308 45),Z6542,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3061,(R Z7307 u16 16),Z3061,Z3061⟩⟩,⟨⟨Z883,(R Z4604 u112 112),Z883,Z883⟩,⟨(R u43 Z1804 43),Z5806,(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨Z2522,(R (R Z6770 u16 16) u94 94),Z2522,Z2522⟩,⟨Z3325,Z7418,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3672,(R Z7632 u64 64),(R u65 Z126 65)⟩,⟨(R u87 Z1184 87),Z5030,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1996,Z6118,Z1996,Z1996⟩,⟨(R u62 (R u22 Z2754 22) 62),(R Z6945 u64 64),(R u62 (R u22 Z2754 22) 62),(R u62 (R u22 Z2754 22) 62)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z3877,Z7834,(R (R u8 Z379 8) u16 16)⟩,⟨Z1420,Z5659,Z1420,Z1420⟩,⟨(R u43 Z2212 43),Z6356,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2885,Z7103,Z2885,Z2885⟩⟩,⟨⟨Z616,Z4514,Z616,Z616⟩,⟨(R u95 (R u87 Z1618 87) 95),(R Z5743 u112 112),(R u95 (R u87 Z1618 87) 95),(R u95 (R u87 Z1618 87) 95)⟩,⟨(R u109 Z2324 109),(R Z6582 u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3101,(R (R Z7331 u16 16) u64 64),Z3101,Z3101⟩⟩,⟨⟨(R u84 Z1017 84),Z4660,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1856,(R Z5831 u112 112),Z1856,Z1856⟩,⟨(R u113 Z2554 113),Z6800,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3418,(R Z7456 u94 94),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3501,(R Z7511 u64 64),(R u65 Z21 65)⟩,⟨(R u84 Z1039 84),Z4720,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u45 Z1898 45),Z5870,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2649,(R Z6849 u94 94),Z2649,Z2649⟩⟩,⟨⟨(R u1 Z200 1),Z3735,Z7675,(R u1 Z200 1)⟩,⟨(R u84 Z1245 84),Z5250,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R u8 Z2053 8),Z6214,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2818,Z6979,Z2818,Z2818⟩⟩,⟨⟨(R u78 Z498 78),(R Z4102 u112 112),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u90 (R u84 Z1453 84) 90),Z5684,(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,⟨(R u107 Z2236 107),Z6442,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u62 Z2963 62),Z7188,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R (R u78 Z718 78) u94 94),Z4556,(R (R u78 Z718 78) u94 94),(R (R u78 Z718 78) u94 94)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5769 u112 112),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6678,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R (R u62 Z3184 62) u64 64),(R (R Z7363 u16 16) u94 94),(R (R u62 Z3184 62) u64 64),(R (R u62 Z3184 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3581,Z7573,(R u1 Z39 1)⟩,⟨(R u22 Z1101 22),(R Z4997 u112 112),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1962,Z6010,Z1962,Z1962⟩,⟨(R u84 Z2672 84),(R Z6882 u64 64),(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨(R u78 Z291 78),Z3794,(R Z7737 u94 94),(R u78 Z291 78)⟩,⟨(R u90 Z1336 90),Z5274,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2076,(R Z6268 u16 16),Z2076,Z2076⟩,⟨Z2844,(R Z7021 u64 64),Z2844,Z2844⟩⟩,⟨⟨(R u107 Z547 107),(R Z4233 u112 112),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u95 Z1506 95),Z5708,(R u95 Z1506 95),(R u95 Z1506 95)⟩,⟨(R u43 Z2252 43),Z6478,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u43 Z3019 43),(R Z7261 u94 94),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R u78 Z804 78),Z4580,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1770,(R Z5791 u112 112),Z1770,Z1770⟩,⟨(R u113 Z2510 113),Z6727,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R (R Z3311 u112 112) u126 126),(R (R Z7391 u16 16) u64 64),(R (R Z3311 u112 112) u126 126),(R (R Z3311 u112 112) u126 126)⟩⟩⟩,⟨⟨⟨Z88,Z3639,(R (R Z7604 u64 64) u94 94),Z88⟩,⟨(R u22 Z1119 22),Z5015,(R u22 Z1119 22),(R u22 Z1119 22)⟩,⟨Z1984,(R Z6066 u94 94),Z1984,Z1984⟩,⟨(R u113 Z2720 113),(R (R Z6923 u16 16) u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u8 Z357 8),Z3854,(R (R Z7790 u64 64) u94 94),(R u8 Z357 8)⟩,⟨Z1364,Z5302,Z1364,Z1364⟩,⟨Z2176,Z6312,Z2176,Z2176⟩,⟨Z2872,(R Z7064 u16 16),Z2872,Z2872⟩⟩,⟨⟨(R Z591 u16 16),Z4488,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u95 (R u87 Z1606 87) 95),Z5728,(R u95 (R u87 Z1606 87) 95),(R u95 (R u87 Z1606 87) 95)⟩,⟨(R u45 Z2312 45),Z6554,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3073 u64 64),(R Z7316 u16 16),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z936,Z4620,Z936,Z936⟩,⟨(R u107 Z1819 107),Z5811,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2526 49),(R Z6775 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3351,(R Z7425 u94 94),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3680,Z7645,(R u8 Z146 8)⟩,⟨(R u95 (R u87 Z1188 87) 95),Z5035,(R u95 (R u87 Z1188 87) 95),(R u95 (R u87 Z1188 87) 95)⟩,⟨Z2017,(R Z6134 u94 94),Z2017,Z2017⟩,⟨(R (R Z2782 u86 86) u126 126),Z6961,(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨(R u65 Z449 65),Z3881,(R Z7839 u64 64),(R u65 Z449 65)⟩,⟨(R (R Z1435 u20 20) u26 26),Z5664,(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨(R u43 Z2217 43),(R Z6398 u64 64),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2889,Z7122,Z2889,Z2889⟩⟩,⟨⟨(R u45 Z633 45),Z4524,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R (R Z1647 u31 31) u64 64),Z5749,(R (R Z1647 u31 31) u64 64),(R (R Z1647 u31 31) u64 64)⟩,⟨(R u109 Z2328 109),(R Z6587 u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3105,(R Z7336 u16 16),Z3105,Z3105⟩⟩,⟨⟨(R u84 Z1021 84),(R Z4675 u112 112),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1863,(R Z5838 u112 112),Z1863,Z1863⟩,⟨(R u113 Z2558 113),Z6811,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3433,(R (R Z7460 u64 64) u94 94),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3517,(R Z7534 u94 94),(R u65 Z25 65)⟩,⟨(R u22 Z1051 22),Z4927,(R u22 Z1051 22),(R u22 Z1051 22)⟩,⟨(R u109 Z1924 109),(R Z5965 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2653 u20 20),(R Z6853 u94 94),(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨(R u65 Z226 65),Z3758,(R Z7681 u64 64),(R u65 Z226 65)⟩,⟨(R Z1275 u26 26),Z5258,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u8 Z2058 8),(R Z6236 u16 16),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R u87 Z2822 87),(R Z6992 u94 94),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u78 Z503 78),Z4118,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1458,Z5690,Z1458,Z1458⟩,⟨(R u107 Z2240 107),Z6450,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u90 Z2987 90),(R Z7206 u94 94),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R (R u78 Z722 78) u94 94),Z4564,(R (R u78 Z722 78) u94 94),(R (R u78 Z722 78) u94 94)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5774 u112 112),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6694,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R (R Z3236 u31 31) u64 64),(R (R Z7367 u16 16) u94 94),(R (R Z3236 u31 31) u64 64),(R (R Z3236 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3591,(R Z7577 u64 64),(R u1 Z44 1)⟩,⟨(R u22 Z1105 22),Z5002,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1967,(R Z6026 u64 64),Z1967,Z1967⟩,⟨Z2681,Z6889,Z2681,Z2681⟩⟩,⟨⟨(R u8 Z304 8),Z3818,(R Z7765 u64 64),(R u8 Z304 8)⟩,⟨(R u90 Z1343 90),(R Z5280 u112 112),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R (R Z2097 u72 72) u112 112),(R Z6278 u16 16),(R (R Z2097 u72 72) u112 112),(R (R Z2097 u72 72) u112 112)⟩,⟨Z2852,Z7027,Z2852,Z2852⟩⟩,⟨⟨(R u107 Z556 107),Z4238,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1517 u94 94),(R Z5712 u112 112),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2276 107),Z6486,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u107 Z3035 107),(R Z7294 u16 16),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4588,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1778,Z5796,Z1778,Z1778⟩,⟨(R u113 Z2514 113),Z6736,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R (R Z3316 u112 112) u126 126),(R (R Z7396 u16 16) u64 64),(R (R Z3316 u112 112) u126 126),(R (R Z3316 u112 112) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3652,(R Z7617 u64 64),(R u1 Z100 1)⟩,⟨(R u95 (R u87 Z1176 87) 95),Z5020,(R u95 (R u87 Z1176 87) 95),(R u95 (R u87 Z1176 87) 95)⟩,⟨Z1988,Z6082,Z1988,Z1988⟩,⟨Z2734,Z6934,Z2734,Z2734⟩⟩,⟨⟨(R u8 Z365 8),Z3861,(R (R Z7795 u64 64) u94 94),(R u8 Z365 8)⟩,⟨(R Z1385 u31 31),Z5307,(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨Z2196,Z6328,Z2196,Z2196⟩,⟨Z2877,Z7069,Z2877,Z2877⟩⟩,⟨⟨Z605,(R Z4494 u112 112),Z605,Z605⟩,⟨(R u95 Z1610 95),(R Z5733 u112 112),(R u95 Z1610 95),(R u95 Z1610 95)⟩,⟨(R u109 Z2316 109),(R Z6566 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3078 u64 64),(R Z7322 u16 16),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R Z960 u20 20),Z4628,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1837,(R Z5818 u112 112),Z1837,Z1837⟩,⟨(R u49 Z2530 49),Z6781,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3388,Z7430,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z156,Z3688,(R Z7654 u94 94),Z156⟩,⟨(R u95 (R u87 Z1192 87) 95),(R Z5042 u112 112),(R u95 (R u87 Z1192 87) 95),(R u95 (R u87 Z1192 87) 95)⟩,⟨Z2025,Z6156,Z2025,Z2025⟩,⟨(R (R Z2786 u86 86) u126 126),Z6966,(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩⟩,⟨⟨Z474,Z3885,(R Z7845 u64 64),Z474⟩,⟨(R u90 (R u84 Z1441 84) 90),Z5668,(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,⟨(R u43 Z2223 43),Z6410,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u49 Z2902 49),(R Z7139 u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4530,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R (R Z1651 u16 16) u64 64),Z5755,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z6594 u94 94),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨(R u45 Z3121 45),(R Z7340 u16 16),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u84 Z1026 84),Z4684,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1874,(R Z5843 u112 112),Z1874,Z1874⟩,⟨(R u49 Z2579 49),(R Z6817 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3462,Z7474,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3528,(R Z7551 u64 64),(R u65 Z29 65)⟩,⟨(R u87 Z1084 87),(R Z4932 u112 112),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨(R u109 Z1936 109),Z5982,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2662,Z6865,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z237 65),Z3762,(R Z7686 u64 64),(R u65 Z237 65)⟩,⟨(R u90 Z1281 90),Z5264,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u8 Z2062 8),(R Z6246 u16 16),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2830,(R Z7003 u94 94),Z2830,Z2830⟩⟩,⟨⟨(R u43 Z519 43),Z4210,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1472,Z5695,Z1472,Z1472⟩,⟨(R u43 Z2244 43),(R Z6458 u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2999,Z7223,Z2999,Z2999⟩⟩,⟨⟨(R (R Z747 u16 16) u31 31),(R Z4570 u112 112),(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨Z1744,(R Z5779 u112 112),Z1744,Z1744⟩,⟨(R u49 Z2492 49),(R Z6710 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u95 Z3244 95),(R Z7379 u16 16),(R u95 Z3244 95),(R u95 Z3244 95)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3615,Z7593,(R u65 Z64 65)⟩,⟨(R u22 Z1109 22),Z5006,(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨Z1973,Z6042,Z1973,Z1973⟩,⟨(R u49 Z2693 49),(R Z6900 u64 64),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u87 Z340 87),Z3825,(R Z7779 u94 94),(R u87 Z340 87)⟩,⟨(R u90 Z1353 90),Z5286,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R (R Z2101 u72 72) u112 112),(R Z6288 u16 16),(R (R Z2101 u72 72) u112 112),(R (R Z2101 u72 72) u112 112)⟩,⟨(R Z2864 u64 64),(R Z7033 u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z565,Z4469,Z565,Z565⟩,⟨(R u62 (R u22 Z1534 22) 62),Z5718,(R u62 (R u22 Z1534 22) 62),(R u62 (R u22 Z1534 22) 62)⟩,⟨(R u45 Z2299 45),(R Z6498 u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u107 Z3044 107),(R Z7301 u16 16),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4600,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1782,Z5801,Z1782,Z1782⟩,⟨(R u113 Z2518 113),(R Z6755 u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3320,Z7411,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3658,Z7623,(R u65 Z116 65)⟩,⟨(R u87 Z1180 87),Z5025,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1992,(R Z6100 u64 64),Z1992,Z1992⟩,⟨(R u62 (R u22 Z2749 22) 62),Z6940,(R u62 (R u22 Z2749 22) 62),(R u62 (R u22 Z2749 22) 62)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3873,(R Z7822 u64 64),(R (R u8 Z375 8) u16 16)⟩,⟨(R u95 Z1397 95),Z5655,(R u95 Z1397 95),(R u95 Z1397 95)⟩,⟨Z2204,(R Z6346 u64 64),Z2204,Z2204⟩,⟨Z2881,(R Z7086 u94 94),Z2881,Z2881⟩⟩,⟨⟨Z612,Z4500,Z612,Z612⟩,⟨(R u95 Z1614 95),(R Z5738 u112 112),(R u95 Z1614 95),(R u95 Z1614 95)⟩,⟨(R u109 Z2320 109),(R Z6576 u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3090,(R Z7327 u16 16),Z3090,Z3090⟩⟩,⟨⟨(R u84 Z970 84),Z4646,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1849,Z5825,Z1849,Z1849⟩,⟨(R u113 Z2550 113),Z6788,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3412,(R Z7444 u94 94),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z176,Z3712,(R Z7658 u94 94),Z176⟩,⟨Z1201,(R Z5047 u112 112),Z1201,Z1201⟩,⟨Z2043,Z6182,Z2043,Z2043⟩,⟨Z2795,(R Z6970 u64 64),Z2795,Z2795⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4056,(R Z7851 u64 64),(R (R Z484 u14 14) u26 26)⟩,⟨Z1445,Z5674,Z1445,Z1445⟩,⟨(R u107 Z2227 107),Z6424,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u113 Z2937 113),Z7152,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u109 Z660 109),Z4540,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u95 Z1660 95),Z5760,(R u95 Z1660 95),(R u95 Z1660 95)⟩,⟨(R u109 Z2360 109),Z6630,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u109 Z3150 109),(R Z7348 u16 16),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u84 Z1030 84),(R Z4694 u112 112),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1884,(R Z5853 u112 112),Z1884,Z1884⟩,⟨(R u113 Z2605 113),Z6824,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3467,Z7479,Z3467,Z3467⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39642 ok39642)
