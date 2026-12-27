import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
private def s35741 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457359) (lf 57349) (lf 57349)) (node (lf 103915460059301) (lf 954857685445673004) (lf 103915460059301) (lf 103915460059301)) (node (lf 59928820162573) (lf 7231889363602151653384) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449976939) (lf 129753513033766) (lf 7449976939) (lf 7449976939))) (node (node (lf 109960357789828) (lf 3539327) (lf 109960357789828) (lf 109960357789828)) (node (lf 4093943829) (lf 1144014369366736950) (lf 4093943829) (lf 4093943829)) (node (lf 5436448841) (lf 91268860657676) (lf 5436448841) (lf 5436448841)) (node (lf 62129722695761) (lf 13960085584) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12282159239) (lf 107214866743354) (lf 12282159239) (lf 12282159239)) (node (lf 94902964506261946789871642) (lf 1144026463994642508) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 8120901705) (lf 882802293517877262) (lf 8120901705) (lf 8120901705)) (node (lf 17114783975) (lf 134154378182736) (lf 17114783975) (lf 17114783975))) (node (node (lf 31338833174537) (lf 7379472340983537303592) (lf 31338833174537) (lf 31338833174537)) (node (lf 125908377215173) (lf 1098994319501459506) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852630117) (lf 6936741473815424745508) (lf 7852630117) (lf 7852630117)) (lf 3514795))) (node (node (node (lf 1335443) (lf 3473761) (lf 1335443) (lf 1335443)) (node (lf 8707655931444491223180) (lf 102261024309294) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306960662733) (lf 6936777487219280986120) (lf 130306960662733) (lf 130306960662733)) (node (lf 7584194605) (lf 8707691958588081111082) (lf 7584194605) (lf 7584194605))) (node (node (lf 909820592747806859) (lf 94562295316515) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 101717107957911) (lf 1116994970223116346) (lf 101717107957911) (lf 101717107957911)) (node (lf 696403) (lf 1062946278478807052) (lf 696403) (lf 696403)) (node (lf 1085498367919587504) (lf 114361155321906) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1810573) (lf 131952334995520) (lf 1810573) (lf 1810573)) (node (lf 1548349) (lf 950340894362599432) (lf 1548349) (lf 1548349)) (node (lf 1728715) (lf 107761669537806) (lf 1728715) (lf 1728715)) (lf 136905641238713)) (node (node (lf 128104447402121) (lf 7822257249148155150376) (lf 128104447402121) (lf 128104447402121)) (node (lf 13490512007) (lf 14161526846) (lf 13490512007) (lf 13490512007)) (node (lf 1892455) (lf 9002812838871671652388) (lf 1892455) (lf 1892455)) (lf 3522841))) (node (node (node (lf 13221568645) (lf 3309933) (lf 13221568645) (lf 13221568645)) (node (lf 131953275011240) (lf 954876376337989678) (lf 131953275011240) (lf 131953275011240)) (node (lf 61028197523471) (lf 8560226073697495678984) (lf 61028197523471) (lf 61028197523471)) (node (lf 1067481769849749676) (lf 127554758180906) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 13892706439) (lf 13086752814) (lf 13892706439) (lf 13892706439)) (node (lf 9076626847213796245654) (lf 954876376337989696) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9003002018649834406084) (lf 8560226075896518934540) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 958579) (lf 129754720993336) (lf 958579) (lf 958579))) (node (node (lf 1351843) (lf 954875284275494988) (lf 1351843) (lf 1351843)) (node (lf 35738356211759) (lf 1098994316951322636) (lf 35738356211759) (lf 35738356211759)) (node (lf 1040479) (lf 9002749779680795328532) (lf 1040479) (lf 1040479)) (lf 17114816699)) (node (node (lf 8560118009301034107016) (lf 9150503887250951602216) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 110514274869385) (lf 792710509358055432) (lf 110514274869385) (lf 110514274869385)) (node (lf 66528037642341) (lf 8560226089090658467876) (lf 66528037642341) (lf 66528037642341)) (lf 3326251))) (node (node (node (lf 10134610055) (lf 3539321) (lf 10134610055) (lf 10134610055)) (node (lf 4094107699) (lf 918834384642506806) (lf 4094107699) (lf 4094107699)) (node (lf 1071971074416656582) (lf 8781289767206029213708) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 132507192090831) (lf 12349472824) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 12013723795) (lf 918841538581725238) (lf 12013723795) (lf 12013723795)) (node (lf 991289) (lf 918844281589432392) (lf 991289) (lf 991289)) (node (lf 1777815) (lf 8781388847497343172622) (lf 1777815) (lf 1777815)) (node (lf 2023543) (lf 129754989428796) (lf 2023543) (lf 2023543))) (node (node (lf 88859811120685952419553314) (lf 1144030866671910996) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 175926223028284) (lf 950362886608748582) (lf 175926223028284) (lf 175926223028284)) (node (lf 1925351) (lf 9002839851673342902292) (lf 1925351) (lf 1925351)) (lf 140204578889967)) (node (node (lf 1053944578863022218) (lf 837764095133827116) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8560226109437932765320) (lf 6124985639985762959368) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 128108608430249) (lf 828759099599945766) (lf 128108608430249) (lf 128108608430249)) (lf 3506497)))) (node (node (node (node (lf 1106053) (lf 3424597) (lf 1106053) (lf 1106053)) (node (lf 130303739125901) (lf 1080958476085887020) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344827885064449117683724) (lf 93467615510536) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16846266603) (lf 828759099868381226) (lf 16846266603) (lf 16846266603))) (node (node (lf 109962438189188) (lf 92369915854888) (lf 109962438189188) (lf 109962438189188)) (node (lf 11363464596172407341076) (lf 954865381221597242) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 62128917192777) (lf 7231889365801174908940) (lf 62128917192777) (lf 62128917192777)) (node (lf 1657386792527921232) (lf 1071986465498316908) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 1261056275651919880) (lf 1144021520219095098) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 103916399648939) (lf 9371900865823608832078) (lf 103916399648939) (lf 103916399648939)) (node (lf 16711885013) (lf 1071953477867782158) (lf 16711885013) (lf 16711885013)) (node (lf 2039929) (lf 130857722298476) (lf 2039929) (lf 2039929))) (node (node (lf 57728185999397) (lf 8855211866882985787432) (lf 57728185999397) (lf 57728185999397)) (node (lf 117111747289221) (lf 1062965522885083192) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852564517) (lf 8781415881189735350308) (lf 7852564517) (lf 7852564517)) (lf 3293453))) (node (node (node (lf 872488965) (lf 3162467) (lf 872488965) (lf 872488965)) (node (lf 34637770743847) (lf 109955995140142) (lf 34637770743847) (lf 34637770743847)) (node (lf 121509793800333) (lf 97865662087176) (lf 121509793800333) (lf 121509793800333)) (node (lf 110016382146554406048989228) (lf 8707709972986590625834) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 5167751181) (lf 918841537910636588) (lf 5167751181) (lf 5167751181)) (node (lf 135802505339063) (lf 927851479636181056) (lf 135802505339063) (lf 135802505339063)) (node (lf 1990867) (lf 97865930522636) (lf 1990867) (lf 1990867)) (node (lf 1085497268139327664) (lf 134152364916786) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 14832607381) (lf 139646432968739) (lf 14832607381) (lf 14832607381)) (node (lf 499771) (lf 14161084424) (lf 499771) (lf 499771)) (node (lf 1810525) (lf 114358739402766) (lf 1810525) (lf 1810525)) (lf 1121531563521933496)) (node (node (lf 101716168319113) (lf 927833887450071080) (lf 101716168319113) (lf 101716168319113)) (node (lf 8486430125394151096454) (lf 13959323728) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040927463) (lf 101166076067876) (lf 16040927463) (lf 16040927463)) (lf 3195173))) (node (node (node (lf 11074183301) (lf 3342703) (lf 11074183301) (lf 11074183301)) (node (lf 1466419) (lf 1080980466318344238) (lf 1466419) (lf 1466419)) (node (lf 100949364644900102929432590) (lf 8781713103371979554824) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856929839) (lf 130853293113386) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 5435940873) (lf 116561319460910) (lf 5435940873) (lf 5435940873)) (node (lf 4362543159) (lf 1144027563506122816) (lf 4362543159) (lf 4362543159)) (node (lf 9003002017000365523092) (lf 8707908114877520871436) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121131093) (lf 7674728343549600366652) (lf 8121131093) (lf 8121131093))) (node (node (lf 1351717) (lf 1117004870861127756) (lf 1351717) (lf 1351717)) (node (lf 69823216705591) (lf 950350790772703252) (lf 69823216705591) (lf 69823216705591)) (node (lf 1585320401457315920) (lf 792727002838024212) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 8255348845)) (node (node (lf 58827831894059) (lf 9371900844932887904296) (lf 58827831894059) (lf 58827831894059)) (node (lf 119311039013061) (lf 8707493781512778776584) (lf 119311039013061) (lf 119311039013061)) (node (lf 62129453998121) (lf 8707908128071660404772) (lf 62129453998121) (lf 62129453998121)) (lf 3506485))) (node (node (node (lf 13356032135) (lf 3391869) (lf 13356032135) (lf 13356032135)) (node (lf 4094058533) (lf 1080963973643763766) (lf 4094058533) (lf 4094058533)) (node (lf 1071970524325265550) (lf 7231790286609372577804) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 140203773485263) (lf 1071960077219250236) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 5704425491) (lf 107214598307894) (lf 5704425491) (lf 5704425491)) (node (lf 136901614297257) (lf 954873078608461896) (lf 136901614297257) (lf 136901614297257)) (node (lf 2023623) (lf 8560036925811680657422) (lf 2023623) (lf 2023623)) (node (lf 8121147447) (lf 114361960628286) (lf 8121147447) (lf 8121147447))) (node (node (lf 127005875314855) (lf 131954482479200) (lf 127005875314855) (lf 127005875314855)) (node (lf 1614019) (lf 14161362986) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 104463537258516) (lf 1990891) (lf 1990891)) (lf 140204511772910)) (node (node (lf 59926403964965) (lf 954857684640202796) (lf 59926403964965) (lf 59926403964965)) (node (lf 1663051) (lf 6567779555349635563528) (lf 1663051) (lf 1663051)) (node (lf 136904835899561) (lf 1071953479478394918) (lf 136904835899561) (lf 136904835899561)) (lf 3195205)))) (node (node (node (node (lf 1597573) (lf 3359063) (lf 1597573) (lf 1597573)) (node (lf 103915728511117) (lf 954863182198259758) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912724082885) (lf 855780695350951944) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040943819) (lf 1044931881982558250) (lf 16040943819) (lf 16040943819))) (node (node (lf 2885787659) (lf 107213658521640) (lf 2885787659) (lf 2885787659)) (node (lf 34638441930791) (lf 1144016568389730362) (lf 34638441930791) (lf 34638441930791)) (node (lf 114912858317001) (lf 93467883945996) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507192074449) (lf 16376004724) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1261056277933621256) (lf 112161125400640) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 138001528610995) (lf 1080980466318442580) (lf 138001528610995) (lf 138001528610995)) (node (lf 1007709) (lf 7674674275065304383502) (lf 1007709) (lf 1007709)) (lf 13872496543863466164280)) (node (node (lf 101716168335525) (lf 900812289283047464) (lf 101716168335525) (lf 101716168335525)) (node (lf 8412634141899923931268) (lf 950373883201585212) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241477) (lf 846773497975242788) (lf 15638241477) (lf 15638241477)) (lf 3440913))) (node (node (node (lf 2483134469) (lf 3342691) (lf 2483134469) (lf 2483134469)) (node (lf 61027123585067) (lf 6442975278) (lf 61027123585067) (lf 61027123585067)) (node (lf 8117504253868195217548) (lf 7231970428395444469768) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057823949) (lf 7674728333653995716650) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 11610988677) (lf 94568939520044) (lf 11610988677) (lf 11610988677)) (node (lf 105015642841239) (lf 1117002666804314176) (lf 105015642841239) (lf 105015642841239)) (node (lf 102762974726248130400632900) (lf 8781478918390379118604) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16846332147) (lf 9002857885863061717048) (lf 16846332147) (lf 16846332147))) (node (node (lf 1564823) (lf 918844280247222307) (lf 1564823) (lf 1564823)) (node (lf 4362575917) (lf 116010289037324) (lf 4362575917) (lf 4362575917)) (node (lf 6241820749) (lf 8781713106670514438158) (lf 6241820749) (lf 6241820749)) (lf 1121530463204868280)) (node (node (lf 128105521225897) (lf 1116985074618204200) (lf 128105521225897) (lf 128105521225897)) (node (lf 44535120437257) (lf 15570985064) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577847527) (lf 8707709969688055742500) (lf 16577847527) (lf 16577847527)) (lf 3162407))) (node (node (node (lf 1105927) (lf 3506545) (lf 1105927) (lf 1105927)) (node (lf 133603213631667) (lf 136347495694382) (lf 133603213631667) (lf 133603213631667)) (node (lf 114912858300559) (lf 6051171644292049518604) (lf 114912858300559) (lf 114912858300559)) (node (lf 69826572574767) (lf 1062947380406353970) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 149538950201356) (lf 136352529055790) (lf 149538950201356) (lf 149538950201356)) (node (lf 4362543159) (lf 1144030862041055296) (lf 4362543159) (lf 4362543159)) (node (lf 680007) (lf 134149814779916) (lf 680007) (lf 680007)) (node (lf 136905641320661) (lf 8707800054874742849596) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 774711505958748292) (lf 113262784675918) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 140200551866551) (lf 950367283447365652) (lf 140200551866551) (lf 140200551866551)) (node (lf 843843) (lf 882802293920530452) (lf 843843) (lf 843843)) (lf 1711434936395464764)) (node (node (lf 90068884532266470469812234) (lf 954857684640055340) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 119310502109321) (lf 6124958618387998687240) (lf 119310502109321) (lf 119310502109321)) (node (lf 108807456308923179341512744) (lf 129753378816036) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3359035))) (node (node (node (lf 73733) (lf 3506557) (lf 73733) (lf 73733)) (node (lf 7852154917) (lf 900819987475267638) (lf 7852154917) (lf 7852154917)) (node (lf 5436465229) (lf 6936714439023520940044) (lf 5436465229) (lf 5436465229)) (node (lf 1080995317913796814) (lf 936856486444400708) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 14295408773) (lf 102265520652346) (lf 14295408773) (lf 14295408773)) (node (lf 136351858475176) (lf 927853679867445324) (lf 136351858475176) (lf 136351858475176)) (node (lf 1777753) (lf 6936741461720796839950) (lf 1777753) (lf 1777753)) (node (lf 8523800631) (lf 134153170223166) (lf 8523800631) (lf 8523800631))) (node (node (lf 1035927981128999074) (lf 139651063988320) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 46734412161093) (lf 116012436815952) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990819) (lf 129752305074196) (lf 1990819) (lf 1990819)) (lf 1148555360443678910)) (node (node (lf 33538124849165) (lf 1144008871808335916) (lf 33538124849165) (lf 33538124849165)) (node (lf 13758980235) (lf 8560027915313891016712) (lf 13758980235) (lf 13758980235)) (node (lf 132506789159081) (lf 101166210285606) (lf 132506789159081) (lf 132506789159081)) (lf 3408201)))) (node (node (node (node (lf 1597575) (lf 3318163) (lf 1597575) (lf 1597575)) (node (lf 130304812884133) (lf 102258876825646) (lf 130304812884133) (lf 130304812884133)) (node (lf 130305886871693) (lf 1062946278210371592) (lf 130305886871693) (lf 130305886871693)) (node (lf 9224444023324234301610) (lf 11812552746) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13624254603) (lf 1080971124227833896) (lf 13624254603) (lf 13624254603)) (node (lf 93696104730989123407855638) (lf 7822347331036307374138) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 114912791199944) (lf 855780695619387404) (lf 114912791199944) (lf 114912791199944)) (node (lf 132507057856689) (lf 9002857882564526833714) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1220749) (lf 116559171977280) (lf 1220749) (lf 1220749)) (node (lf 1126004373065261234) (lf 1117024657037197408) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 104576584825608356753915930) (lf 7674692289463813898254) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 136905775554793)) (node (node (lf 97318121824393) (lf 819747497601056808) (lf 97318121824393) (lf 97318121824393)) (node (lf 5302198343) (lf 1098994320172548156) (lf 5302198343) (lf 5302198343)) (node (lf 15906676901) (lf 1098975077108449316) (lf 15906676901) (lf 15906676901)) (lf 3375385))) (node (node (node (lf 4630814725) (lf 3309929) (lf 4630814725) (lf 4630814725)) (node (lf 61026049777679) (lf 918844280247222318) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854109071898083468) (lf 9002857859474782650376) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1080994218402152652) (lf 8560226092389193351210) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1171471) (lf 1144021519279570988) (lf 1171471) (lf 1171471)) (node (lf 135802505322663) (lf 112156629106752) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311307415701) (lf 8781496932788888633356) (lf 119311307415701) (lf 119311307415701)) (node (lf 16846315699) (lf 114361557975096) (lf 16846315699) (lf 16846315699))) (node (node (lf 303139) (lf 109964249792584) (lf 303139) (lf 303139)) (node (lf 1564735) (lf 950363984375562252) (lf 1564735) (lf 1564735)) (node (lf 1810645) (lf 792723704303091732) (lf 1810645) (lf 1810645)) (lf 1007675)) (node (node (lf 8560118009301034123428) (lf 900812290893873192) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 99135754527527676485877768) (lf 16376291444) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15503777959) (lf 104464611000356) (lf 15503777959) (lf 15503777959)) (lf 3162411))) (node (node (node (lf 9597689991) (lf 3408249) (lf 9597689991) (lf 9597689991)) (node (lf 1089973376620322978) (lf 837769592691966006) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 131405532717255) (lf 6936615359831718608908) (lf 131405532717255) (lf 131405532717255)) (node (lf 110621361578709332567834702) (lf 936849889374634040) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 3422724115) (lf 100059853537315) (lf 3422724115) (lf 3422724115)) (node (lf 4362543145) (lf 1117024657037197376) (lf 4362543145) (lf 4362543145)) (node (lf 103367511432038938879508502) (lf 792723703900438542) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 136355885498580) (lf 8707908141265799938108) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 1026915284114751620) (lf 116561319559252) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 35738356260921) (lf 950350791846445092) (lf 35738356260921) (lf 35738356260921)) (node (lf 1925349) (lf 1098975076034707476) (lf 1925349) (lf 1925349)) (lf 14093884496544902529118)) (node (node (lf 837764100167843978) (lf 819749696624312364) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 128107132035209) (lf 8559928836122088685576) (lf 128107132035209) (lf 128107132035209)) (node (lf 136905372803303) (lf 6567806593440074252326) (lf 136905372803303) (lf 136905372803303)) (lf 3375425))) (node (node (node (lf 4899282953) (lf 3408255) (lf 4899282953) (lf 4899282953)) (node (lf 7852236857) (lf 927841585239539766) (lf 7852236857) (lf 7852236857)) (node (lf 6510223439) (lf 90169349013516) (lf 6510223439) (lf 6510223439)) (node (lf 1974385) (lf 1044949474571255888) (lf 1974385) (lf 1974385))) (node (node (lf 1237139) (lf 918841538850160698) (lf 1237139) (lf 1237139)) (node (lf 34638710399019) (lf 9150539935839179931724) (lf 34638710399019) (lf 34638710399019)) (node (lf 729173) (lf 8781415869095107444750) (lf 729173) (lf 729173)) (node (lf 16712130791) (lf 134153572876356) (lf 16712130791) (lf 16712130791))) (node (node (lf 1384489) (lf 774711497971826728) (lf 1384489) (lf 1384489)) (node (lf 97926681115943859833552900) (lf 1728688) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315726437) (lf 792724804888477732) (lf 7315726437) (lf 7315726437)) (lf 3252619)) (node (node (lf 97318390292645) (lf 918828888426643500) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679437) (lf 6272640657369000624136) (lf 1679437) (lf 1679437)) (node (lf 8855486620552901755048) (lf 8560226090190170095654) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3391821))))) (node (node (node (node (node (lf 90117) (lf 3490127) (lf 90117) (lf 90117)) (node (lf 95119232770189) (lf 8855392013067104190508) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928551661581) (lf 7674611221371986198536) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315742763) (lf 130853024677926) (lf 7315742763) (lf 7315742763))) (node (node (lf 900812293645844612) (lf 10939531331) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7852236837) (lf 900822184887844922) (lf 7852236837) (lf 7852236837)) (node (lf 62128917192781) (lf 792727002301153292) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312605488510992464) (lf 1062977067220303976) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3825393673) (lf 1080971125435793466) (lf 3825393673) (lf 3825393673)) (node (lf 94905178124558541550665770) (lf 9372062994310682837068) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 729161) (lf 936845489046421518) (lf 729161) (lf 729161)) (node (lf 17114783927) (lf 129757942218856) (lf 17114783927) (lf 17114783927))) (node (node (lf 57728185999399) (lf 7600833269868454576168) (lf 57728185999399) (lf 57728185999399)) (node (lf 117111478853765) (lf 14161428530) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315693637) (lf 7674611236765148987428) (lf 7315693637) (lf 7315693637)) (lf 3547567))) (node (node (node (lf 1597587) (lf 3490145) (lf 1597587) (lf 1597587)) (node (lf 8707709976289488486540) (lf 1080966172666970158) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 121510062301325) (lf 8560090965708674318344) (lf 121510062301325) (lf 121510062301325)) (node (lf 62129722466349) (lf 101166478721066) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1155085) (lf 94568939257900) (lf 1155085) (lf 1155085)) (node (lf 135802102669491) (lf 1144016568389992506) (lf 135802102669491) (lf 135802102669491)) (node (lf 942163) (lf 1071953477733564428) (lf 942163) (lf 942163)) (node (lf 8892402629997261095088) (lf 127555295051826) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1810621) (lf 131954482479168) (lf 1810621) (lf 1810621)) (node (lf 4362575931) (lf 950362884595482632) (lf 4362575931) (lf 4362575931)) (node (lf 2056403) (lf 8560226076996030562318) (lf 2056403) (lf 2056403)) (lf 136905641107641)) (node (node (lf 101716705222821) (lf 837761896110571560) (lf 101716705222821) (lf 101716705222821)) (node (lf 15503843527) (lf 1062965523690389572) (lf 15503843527) (lf 15503843527)) (node (lf 7449944167) (lf 97867541135396) (lf 7449944167) (lf 7449944167)) (lf 3244315))) (node (node (node (lf 10000375941) (lf 3342701) (lf 10000375941) (lf 10000375941)) (node (lf 16107577516) (lf 113256140750894) (lf 16107577516) (lf 16107577516)) (node (lf 100949364644900102929465414) (lf 114358336749576) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1080994217999302828) (lf 8781713122063677227050) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 113259295359110) (lf 109964249595950) (lf 113259295359110) (lf 113259295359110)) (node (lf 9076653869361651826838) (lf 113256140750912) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8117540287063797563540) (lf 8707800028486463782924) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7852679253) (lf 130854232637496) (lf 7852679253) (lf 7852679253))) (node (node (lf 1368227) (lf 112161125564492) (lf 1368227) (lf 1368227)) (node (lf 69823350956087) (lf 14161117196) (lf 69823350956087) (lf 69823350956087)) (node (lf 12986944728738600517712) (lf 90169885884436) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 16846315707)) (node (node (lf 32438747504683) (lf 9371864816135868874792) (lf 32438747504683) (lf 32438747504683)) (node (lf 128107132035271) (lf 6789032397843495747592) (lf 128107132035271) (lf 128107132035271)) (node (lf 62129454227529) (lf 8707800041680603316260) (lf 62129454227529) (lf 62129454227529)) (lf 3375413))) (node (node (node (lf 11208351879) (lf 3187075) (lf 11208351879) (lf 11208351879)) (node (lf 3825623077) (lf 927841584031465526) (lf 3825623077) (lf 3825623077)) (node (lf 936862535504150670) (lf 78074720927756) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 140203907735783) (lf 936852088397889596) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 945853788350218387) (lf 927848737836482614) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 4362543145) (lf 8855355999663247949896) (lf 4362543145) (lf 4362543145)) (node (lf 1728711) (lf 90169483231246) (lf 1728711) (lf 1728711)) (node (lf 8121147507) (lf 130854501072956) (lf 8121147507) (lf 8121147507))) (node (node (lf 88859811084653856798556166) (lf 131948912312355) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 175926223028280) (lf 1062965521677123622) (lf 175926223028280) (lf 175926223028280)) (node (lf 1990887) (lf 101165002326036) (lf 1990887) (lf 1990887)) (lf 140204578889919)) (node (node (lf 1417261) (lf 900814488306450476) (lf 1417261) (lf 1417261)) (node (lf 8560262138234951729288) (lf 792714907404632072) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136905372803301) (lf 936845490657034278) (lf 136905372803301) (lf 136905372803301)) (lf 3522881)))) (node (node (node (node (lf 1138821) (lf 3473749) (lf 1138821) (lf 1138821)) (node (lf 103915728511141) (lf 1116987273641721900) (lf 103915728511141) (lf 103915728511141)) (node (lf 100344827939109294114947084) (lf 801737499822407688) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726091) (lf 846773498377895978) (lf 15906726091) (lf 15906726091))) (node (node (lf 1138699) (lf 107213658374184) (lf 1138699) (lf 1138699)) (node (lf 11363716799950966112276) (lf 102261024358458) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 6510223433) (lf 7674611223571009454092) (lf 6510223433) (lf 6510223433)) (node (lf 132507192107241) (lf 1099008063262589036) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1261056277933637652) (lf 109962102112320) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 138001394393267) (lf 1080977167783559246) (lf 138001394393267) (lf 138001394393267)) (node (lf 16711885001) (lf 11812323342) (lf 16711885001) (lf 16711885001)) (node (lf 66528440393833) (lf 134156257230956) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 57727112224777) (lf 9150359772062875484200) (lf 57727112224777) (lf 57727112224777)) (node (lf 125908377182341) (lf 1098979471933464632) (lf 125908377182341) (lf 125908377182341)) (node (lf 6778560549) (lf 93469494558756) (lf 6778560549) (lf 6778560549)) (lf 3326221))) (node (node (node (lf 2483101701) (lf 3195235) (lf 2483101701) (lf 2483101701)) (node (lf 25841409253391) (lf 112155286831150) (lf 25841409253391) (lf 25841409253391)) (node (lf 130305886822541) (lf 8781478916191355863048) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057873101) (lf 8781496949281563050026) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 9887797121270128132100) (lf 927848737165393964) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 101717107859607) (lf 954873077803057216) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728659) (lf 6936804511016068513804) (lf 1728659) (lf 1728659)) (node (lf 1990771) (lf 7010609525898806263864) (lf 1990771) (lf 1990771))) (node (node (lf 14832607373) (lf 139648916504640) (lf 14832607373) (lf 14832607373)) (node (lf 4094124077) (lf 950340894631034892) (lf 4094124077) (lf 4094124077)) (node (lf 6510321749) (lf 8707908115977032499214) (lf 6510321749) (lf 6510321749)) (lf 1121531563521802424)) (node (node (lf 128105521160357) (lf 954855485616947240) (lf 128105521160357) (lf 128105521160357)) (node (lf 1646665) (lf 14161674320) (lf 1646665) (lf 1646665)) (node (lf 16577798375) (lf 7010609514903689986084) (lf 16577798375) (lf 16577798375)) (lf 3227941))) (node (node (node (lf 13221666949) (lf 3375473) (lf 13221666949) (lf 13221666949)) (node (lf 3959873587) (lf 1117009263874179118) (lf 3959873587) (lf 3959873587)) (node (lf 100949364644899552838074382) (lf 129751499767816) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 69826572574823) (lf 134151828045866) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 5435924489) (lf 10939531310) (lf 5435924489) (lf 5435924489)) (node (lf 466999) (lf 116554675683392) (lf 466999) (lf 466999)) (node (lf 729159) (lf 127552744914956) (lf 729159) (lf 729159)) (node (lf 958565) (lf 8560172059089269456956) (lf 958565) (lf 958565))) (node (node (lf 88255274378863047984037892) (lf 1144026466477916236) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 69823216705583) (lf 116010289102868) (lf 69823216705583) (lf 69823216705583)) (node (lf 843877) (lf 8707628896098669903892) (lf 843877) (lf 843877)) (lf 7852630077)) (node (node (lf 90067113590792198824411146) (lf 1144006672785342504) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 128107132035269) (lf 8781280757807751200776) (lf 128107132035269) (lf 128107132035269)) (node (lf 66527500509225) (lf 8781695104366632828964) (lf 66527500509225) (lf 66527500509225)) (lf 3359031))) (node (node (node (lf 7305658333200028598407) (lf 3416479) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 4094058517) (lf 1116992771199598646) (lf 4094058517) (lf 4094058517)) (node (lf 1712209) (lf 81373255860236) (lf 1712209) (lf 1712209)) (node (lf 140203773452495) (lf 12617908284) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 5704425491) (lf 1116999922186387510) (lf 5704425491) (lf 5704425491)) (node (lf 12416630952) (lf 1080973869248675912) (lf 12416630952) (lf 12416630952)) (node (lf 1630359) (lf 8707610878401625505806) (lf 1630359) (lf 1630359)) (node (lf 8523800691) (lf 127556100358206) (lf 8523800691) (lf 8523800691))) (node (node (lf 127004935774343) (lf 136350381572192) (lf 127004935774343) (lf 127004935774343)) (node (lf 1630403) (lf 116010826203192) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 107762072190996) (lf 1925315) (lf 1925315)) (lf 140204511772862)) (node (node (lf 33538124898317) (lf 94564442964012) (lf 33538124898317) (lf 33538124898317)) (node (lf 5302231115) (lf 6789140484234552836104) (lf 5302231115) (lf 5302231115)) (node (lf 128108474212521) (lf 11812519974) (lf 128108474212521) (lf 128108474212521)) (lf 3227973)))) (node (node (node (node (lf 1138823) (lf 3424599) (lf 1138823) (lf 1138823)) (node (lf 130304812916909) (lf 100062001020974) (lf 130304812916909) (lf 130304812916909)) (node (lf 130306155323595) (lf 882802293115224072) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040943787) (lf 1062946280492073002) (lf 16040943787) (lf 16040943787))) (node (node (lf 2885804043) (lf 900827139132686376) (lf 2885804043) (lf 2885804043)) (node (lf 34638307680295) (lf 900822186498523194) (lf 34638307680295) (lf 34638307680295)) (node (lf 132505178595533) (lf 801737500090843148) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507192074417) (lf 6936804531906789441586) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3959644179) (lf 112155286855744) (lf 3959644179) (lf 3959644179)) (node (lf 138001528610987) (lf 1117009263874277460) (lf 138001528610987) (lf 138001528610987)) (node (lf 761883) (lf 8781478919489890746382) (lf 761883) (lf 761883)) (lf 13872496543863466033208)) (node (node (lf 92919941079177) (lf 918826688060964904) (lf 92919941079177) (lf 92919941079177)) (node (lf 8412670170696942895236) (lf 1044951124644003900) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241445) (lf 936845490522816548) (lf 15638241445) (lf 15638241445)) (lf 3457297))) (node (node (node (lf 4630618117) (lf 3178857) (lf 4630618117) (lf 4630618117)) (node (lf 61026049810447) (lf 131948912050222) (lf 61026049810447) (lf 61026049810447)) (node (lf 8707800064226900869260) (lf 7674692286165279014920) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057823917) (lf 8560172049193664806954) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 13758472325) (lf 107213927219244) (lf 13758472325) (lf 13758472325)) (node (lf 135802505322675) (lf 1144024264971190336) (lf 135802505322675) (lf 135802505322675)) (node (lf 102762089264516544363790356) (lf 101164465455116) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443662515) (lf 103366441533496) (lf 16443662515) (lf 16443662515))) (node (node (lf 1564815) (lf 918844288233209928) (lf 1564815) (lf 1564815)) (node (lf 499757) (lf 950357387305697292) (lf 499757) (lf 499757)) (node (lf 761941) (lf 129751902421006) (lf 761941) (lf 761941)) (lf 2056315)) (node (node (lf 128104984289417) (lf 1144006672785080360) (lf 128104984289417) (lf 128104984289417)) (node (lf 57729259970569) (lf 1099008065611399276) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911047) (lf 8781496945983028166692) (lf 16040911047) (lf 16040911047)) (lf 3211559))) (node (node (node (lf 1006706695) (lf 3424627) (lf 1006706695) (lf 1006706695)) (node (lf 133602945163411) (lf 139646433230894) (lf 133602945163411) (lf 133602945163411)) (node (lf 131405666967751) (lf 6272532573176966791180) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129856700463) (lf 1098976177425383474) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 149538950201352) (lf 139651063988270) (lf 149538950201352) (lf 149538950201352)) (node (lf 66524816023607) (lf 131948912312384) (lf 66524816023607) (lf 66524816023607)) (node (lf 974919) (lf 8781316789903305113614) (lf 974919) (lf 974919)) (node (lf 136905641205973) (lf 8781587031169715273788) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1026915284316102818) (lf 1117005970372755534) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 17114325179) (lf 1044951121959649300) (lf 17114325179) (lf 17114325179)) (node (lf 876611) (lf 936845489449074708) (lf 876611) (lf 876611)) (lf 1711434935858593852)) (node (node (lf 102815948431499) (lf 94564442816556) (lf 102815948431499) (lf 102815948431499)) (node (lf 128106595131529) (lf 6272532570977943535624) (lf 128106595131529) (lf 128106595131529)) (node (lf 108807751456828358694338600) (lf 130852890460196) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3391803))) (node (node (node (lf 335881) (lf 3539325) (lf 335881) (lf 335881)) (node (lf 7852154901) (lf 918834385984782390) (lf 7852154901) (lf 7852154901)) (node (lf 53331750412361) (lf 7231862344203410636812) (lf 53331750412361) (lf 53331750412361)) (node (lf 1144046262788374734) (lf 1044942877501489220) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 116558232961156) (lf 102259078201402) (lf 116558232961156) (lf 116558232961156)) (node (lf 16644513960) (lf 8855365009061525962828) (lf 16644513960) (lf 16644513960)) (node (lf 6510288981) (lf 7674611224670521081870) (lf 6510288981) (lf 6510288981)) (node (lf 7986798647) (lf 114362363281476) (lf 7986798647) (lf 7986798647))) (node (node (lf 1035920284480454790) (lf 1117024662070427760) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 46734143692805) (lf 127557510234216) (lf 46734143692805) (lf 46734143692805)) (node (lf 1597603) (lf 130851816718356) (lf 1597603) (lf 1597603)) (lf 3162371)) (node (node (lf 59927477723173) (lf 7527172396562072010796) (lf 59927477723173) (lf 59927477723173)) (node (lf 15772278987) (lf 8781388844198808289288) (lf 15772278987) (lf 15772278987)) (node (lf 136904835670185) (lf 103365233573926) (lf 136904835670185) (lf 136904835670185)) (lf 3424585)))) (node (node (node (node (lf 1204363) (lf 3375457) (lf 1204363) (lf 1204363)) (node (lf 130303739076749) (lf 918836583665713198) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510062301381) (lf 1071953477465128968) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941613) (lf 8707664936990316838954) (lf 1941613) (lf 1941613))) (node (node (lf 11476787339) (lf 1144021519011135528) (lf 11476787339) (lf 11476787339)) (node (lf 93696104730989123407757334) (lf 927843784262795322) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 131955422773452) (lf 882802293383659532) (lf 131955422773452) (lf 131955422773452)) (node (lf 132507057660081) (lf 103366038880306) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1548437) (lf 116561319460928) (lf 1548437) (lf 1548437)) (node (lf 1126004373065261226) (lf 1144046255204073568) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 1810643) (lf 8707709957593427836942) (lf 1810643) (lf 1810643)) (lf 136905775554745)) (node (node (lf 128104984289447) (lf 9150404808059149271080) (lf 128104984289447) (lf 128104984289447)) (node (lf 6912860231) (lf 12617146428) (lf 6912860231) (lf 6912860231)) (node (lf 16443547845) (lf 11812503588) (lf 16443547845) (lf 16443547845)) (lf 3408153))) (node (node (node (lf 9463472261) (lf 3342697) (lf 9463472261) (lf 9463472261)) (node (lf 61027123585039) (lf 109957605818414) (lf 61027123585039) (lf 61027123585039)) (node (lf 1695823) (lf 103363220307976) (lf 1695823) (lf 1695823)) (node (lf 1080994218402152620) (lf 8707800044979138199594) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 5301985295) (lf 107214597963822) (lf 5301985295) (lf 5301985295)) (node (lf 7010591510958326464662) (lf 1080976068271767616) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704738771093) (lf 103363488743436) (lf 134704738771093) (lf 134704738771093)) (node (lf 9224480056519836713138) (lf 8781695115361749106744) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 319523) (lf 1080973874818842696) (lf 319523) (lf 319523)) (node (lf 35738356244535) (lf 950367282910494732) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810637) (lf 6789140490831622602772) (lf 1810637) (lf 1810637)) (lf 8523833403)) (node (node (lf 8560081976655523119240) (lf 9371846801737359360040) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 99135754527527676485861384) (lf 5239505895649074839560) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9076870068535266164902) (lf 7674728330355460833316) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3195179))) (node (node (node (lf 10134560903) (lf 3424633) (lf 10134560903) (lf 10134560903)) (node (lf 1089971177395601554) (lf 9150422830154240180278) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 113813078204559) (lf 7674485122781442850828) (lf 113813078204559) (lf 113813078204559)) (node (lf 110621361578709332567834670) (lf 1044936280431722552) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1812127763) (lf 100066497396790) (lf 1812127763) (lf 1812127763)) (node (lf 532537) (lf 1144046255204073536) (lf 532537) (lf 532537)) (node (lf 1777875) (lf 6936714440123032567822) (lf 1777875) (lf 1777875)) (node (lf 1117027414004498644) (lf 8781695117560772362300) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1368103) (lf 1080980471888609364) (lf 1368103) (lf 1368103)) (node (lf 1441187619047702584) (lf 116010289233956) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990885) (lf 11812372500) (lf 1990885) (lf 1990885)) (lf 14093884496544902398014)) (node (node (lf 1053944578930204834) (lf 9150404810258172526636) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 128107668906121) (lf 8707502788712033533960) (lf 128107668906121) (lf 128107668906121)) (node (lf 132506789404873) (lf 6936741474914936373286) (lf 132506789404873) (lf 132506789404873)) (lf 3408193))) (node (node (node (lf 110512261111943) (lf 3441023) (lf 110512261111943) (lf 110512261111943)) (node (lf 3825508373) (lf 954863183003811894) (lf 3825508373) (lf 3825508373)) (node (lf 7583965263) (lf 792724803277864972) (lf 7583965263) (lf 7583965263)) (node (lf 62129856946281) (lf 1062963873080770640) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12282159251) (lf 927848738104918074) (lf 12282159251) (lf 12282159251)) (node (lf 33539064487979) (lf 9371900864724097204300) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510288969) (lf 93468018163726) (lf 6510288969) (lf 6510288969)) (node (lf 16712130743) (lf 127557308317776) (lf 16712130743) (lf 16712130743))) (node (node (lf 31338833174565) (lf 6715389554328785485864) (lf 31338833174565) (lf 31338833174565)) (node (lf 117111747322053) (lf 950362887414054962) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852597349) (lf 7674593222366639472676) (lf 7852597349) (lf 7852597349)) (lf 3293443)) (node (node (lf 103915728511147) (lf 8855355984270085161004) (lf 103915728511147) (lf 103915728511147)) (node (lf 59928551710733) (lf 6567788562548890320904) (lf 59928551710733) (lf 59928551710733)) (node (lf 9150634525732254580904) (lf 114360350015526) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3440973))))) (node (node (node (node (node (lf 90119) (lf 3375445) (lf 90119) (lf 90119)) (node (lf 130303739125925) (lf 9150539918246993887276) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827939109294114947140) (lf 8560054936911655288840) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449960491) (lf 134151559610406) (lf 7449960491) (lf 7449960491))) (node (node (lf 900812293645844612) (lf 774711505823563816) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7852236821) (lf 918836583665762362) (lf 7852236821) (lf 7852236821)) (node (lf 6510223437) (lf 6789167508031340363788) (lf 6510223437) (lf 6510223437)) (node (lf 1657386792662171728) (lf 1071984266475061352) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 3825377289) (lf 1116999922454822970) (lf 3825377289) (lf 3825377289)) (node (lf 94905178124558541550665754) (lf 954876377143345230) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 991321) (lf 1044931880103510030) (lf 991321) (lf 991321)) (node (lf 16577781943) (lf 130857453863016) (lf 16577781943) (lf 16577781943))) (node (node (lf 57727112241161) (lf 7822194198753371848744) (lf 57727112241161) (lf 57727112241161)) (node (lf 125907571875973) (lf 950362887816708152) (lf 125907571875973) (lf 125907571875973)) (node (lf 7315693605) (lf 8560054952304818077732) (lf 7315693605) (lf 7315693605)) (lf 3178765))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8707709974640019669132) (lf 1116994970222805038) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306155323533) (lf 8707664918298619166728) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315693645) (lf 7674692304856976687146) (lf 7315693645) (lf 7315693645))) (node (node (lf 5167489035) (lf 94562496806956) (lf 5167489035) (lf 5167489035)) (node (lf 105015777091751) (lf 9372026955618059157562) (lf 105015777091751) (lf 105015777091751)) (node (lf 1745107) (lf 1098975075497836556) (lf 1745107) (lf 1745107)) (node (lf 1085498367919390896) (lf 129754318340146) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 12684796045) (lf 136350381572160) (lf 12684796045) (lf 12684796045)) (node (lf 35738222026797) (lf 1062965519663857672) (lf 35738222026797) (lf 35738222026797)) (node (lf 2056395) (lf 8707800029585975410702) (lf 2056395) (lf 2056395)) (lf 136904835801273)) (node (node (lf 97318121808009) (lf 900812289283194920) (lf 97318121808009) (lf 97318121808009)) (node (lf 13893165191) (lf 1098994320709419076) (lf 13893165191) (lf 13893165191)) (node (lf 7047274535) (lf 6936804524210208047140) (lf 7047274535) (lf 7047274535)) (lf 3293467))) (node (node (node (lf 11074117765) (lf 3162479) (lf 11074117765) (lf 11074117765)) (node (lf 16107577512) (lf 1117005965339246638) (lf 16107577512) (lf 16107577512)) (node (lf 100948774286038799349235726) (lf 8781695088973470040072) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1957999) (lf 9003074050948594499626) (lf 1957999) (lf 1957999))) (node (node (lf 1006739465) (lf 112163272884270) (lf 1006739465) (lf 1006739465)) (node (lf 9076653868811560468630) (lf 1080977167783411776) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003002018649834406036) (lf 8781587004781436207116) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8121131093) (lf 134152767569976) (lf 8121131093) (lf 8121131093))) (node (node (lf 1400995) (lf 112163273048140) (lf 1400995) (lf 1400995)) (node (lf 69823350956079) (lf 116010289053710) (lf 69823350956079) (lf 69823350956079)) (node (lf 12986944728738600517712) (lf 8560036929110215540756) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 16846250171)) (node (node (lf 25841543503883) (lf 927833888658145320) (lf 25841543503883) (lf 25841543503883)) (node (lf 114912455614601) (lf 6936606350433440595976) (lf 114912455614601) (lf 114912455614601)) (node (lf 66528037642313) (lf 9002947946860493013028) (lf 66528037642313) (lf 66528037642313)) (lf 3391797))) (node (node (node (lf 13355835527) (lf 3219847) (lf 13355835527) (lf 13355835527)) (node (lf 3825623061) (lf 954863182198341686) (lf 3825623061) (lf 3825623061)) (node (lf 1071971074416656526) (lf 6051198665889813790732) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 132507192058063) (lf 1044938479454978108) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1220629) (lf 954870335600754742) (lf 1220629) (lf 1220629)) (node (lf 8120705081) (lf 9371864833728054919240) (lf 8120705081) (lf 8120705081)) (node (lf 2023635) (lf 792724803412082702) (lf 2023635) (lf 2023635)) (node (lf 8523817079) (lf 134153036005436) (lf 8523817079) (lf 8523817079))) (node (node (lf 88859811120682653817520134) (lf 131952334995552) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 175926223011896) (lf 1098994318696153126) (lf 175926223011896) (lf 175926223011896)) (node (lf 1892547) (lf 9002857866071852417044) (lf 1892547) (lf 1892547)) (lf 140204578824383)) (node (node (lf 33538124898341) (lf 918828887084367916) (lf 33538124898341) (lf 33538124898341)) (node (lf 8560262142083443769480) (lf 81372987424776) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132506789388489) (lf 1044931881714122790) (lf 132506789388489) (lf 132506789388489)) (lf 3547567)))) (node (node (node (node (lf 1204357) (lf 3490133) (lf 1204357) (lf 1204357)) (node (lf 97318390243469) (lf 1144008871808598060) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939107644646129676) (lf 828759097586679816) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906726059) (lf 882802295396925482) (lf 15906726059) (lf 15906726059))) (node (node (lf 1006739467) (lf 878304193193394216) (lf 1006739467) (lf 1006739467)) (node (lf 11363716799950965997588) (lf 1080966172667019322) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 7583965257) (lf 8560054939110678544396) (lf 7583965257) (lf 7583965257)) (node (lf 132507192107217) (lf 15839133804) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10330573028832359645192) (lf 109964249595968) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 138001394393259) (lf 1117005965339394126) (lf 138001394393259) (lf 138001394393259)) (node (lf 136354006204616) (lf 6789203537927871021070) (lf 136354006204616) (lf 136354006204616)) (node (lf 66528306077753) (lf 134156391448686) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 57728185999369) (lf 9371720700947792756776) (lf 57728185999369) (lf 57728185999369)) (node (lf 8412670172896167502018) (lf 14161477688) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906709733) (lf 801737501701455908) (lf 15906709733) (lf 15906709733)) (lf 3293455))) (node (node (node (lf 4630585349) (lf 3228003) (lf 4630585349) (lf 4630585349)) (node (lf 61026049810471) (lf 113254932676654) (lf 61026049810471) (lf 61026049810471)) (node (lf 130306960629901) (lf 101164197019656) (lf 130306960629901) (lf 130306960629901)) (node (lf 132507057873069) (lf 103365502009386) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 11610988683) (lf 954857689941966892) (lf 11610988683) (lf 11610988683)) (node (lf 135802102669479) (lf 109957605818432) (lf 135802102669479) (lf 135802102669479)) (node (lf 1744981) (lf 7674674273965792755724) (lf 1744981) (lf 1744981)) (node (lf 111830139851395719213236274) (lf 8707709980683172020280) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 120958896734348) (lf 139646432993344) (lf 120958896734348) (lf 120958896734348)) (node (lf 4362575917) (lf 950349690724188172) (lf 4362575917) (lf 4362575917)) (node (lf 6510321741) (lf 8781695092272004923406) (lf 6510321741) (lf 6510321741)) (lf 9187586568371679461560)) (node (node (lf 128104447385737) (lf 92365419708456) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729259986953) (lf 1062977069569114216) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257863) (lf 7674692301558441803812) (lf 15638257863) (lf 15638257863)) (lf 3309861))) (node (node (node (lf 13221798021) (lf 3457393) (lf 13221798021) (lf 13221798021)) (node (lf 7717969971) (lf 1144030862041055278) (lf 7717969971) (lf 7717969971)) (node (lf 114912858300615) (lf 130851011411976) (lf 114912858300615) (lf 114912858300615)) (node (lf 62129856897071) (lf 882803395311206450) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 149534520999944) (lf 13087014958) (lf 149534520999944) (lf 149534520999944)) (node (lf 8120639543) (lf 1080980466318344256) (lf 8120639543) (lf 8120639543)) (node (lf 974937) (lf 129751768203276) (lf 974937) (lf 974937)) (node (lf 958549) (lf 107764756545596) (lf 958549) (lf 958549))) (node (node (lf 95119098552453) (lf 1144026468625399884) (lf 95119098552453) (lf 95119098552453)) (node (lf 69823216672815) (lf 950360686377500692) (lf 69823216672815) (lf 69823216672815)) (node (lf 876645) (lf 93468420816916) (lf 876645) (lf 876645)) (lf 1711434936395595868)) (node (node (lf 90068884532267570048622626) (lf 94562295332908) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 114912455598217) (lf 76974940848136) (lf 114912455598217) (lf 114912455598217)) (node (lf 108807751488355205487820872) (lf 127554355527716) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3408183))) (node (node (node (lf 1122313) (lf 3441021) (lf 1122313) (lf 1122313)) (node (lf 7852236851) (lf 1144014369366474806) (lf 7852236851) (lf 7852236851)) (node (lf 44535523156041) (lf 6272631652368769122316) (lf 44535523156041) (lf 44535523156041)) (node (lf 9372026984762366017742) (lf 1062953977476120638) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 696341) (lf 1144021519950659638) (lf 696341) (lf 696341)) (node (lf 136351858475176) (lf 1117002666804510792) (lf 136351858475176) (lf 136351858475176)) (node (lf 2023575) (lf 91268994875406) (lf 2023575) (lf 2023575)) (node (lf 7986896951) (lf 129755123646526) (lf 7986896951) (lf 7986896951))) (node (node (lf 127005875298439) (lf 136352529055840) (lf 127005875298439) (lf 127005875298439)) (node (lf 1663171) (lf 116011094638652) (lf 1663171) (lf 1663171)) (node (lf 1925283) (lf 114359142055956) (lf 1925283) (lf 1925283)) (lf 140204511707326)) (node (node (lf 59927477723179) (lf 1080958476085624876) (lf 59927477723179) (lf 59927477723179)) (node (lf 13893214411) (lf 6936714436824497684488) (lf 13893214411) (lf 13893214411)) (node (lf 136905372803273) (lf 8560090982201348735014) (lf 136905372803273) (lf 136905372803273)) (lf 3293509)))) (node (node (node (node (lf 1204359) (lf 3490135) (lf 1204359) (lf 1204359)) (node (lf 130304007577741) (lf 1116992771199516718) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886871749) (lf 936845488643768328) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846250155) (lf 1071953479746830378) (lf 16846250155) (lf 16846250155))) (node (node (lf 9597722763) (lf 918826693899681832) (lf 9597722763) (lf 9597722763)) (node (lf 93694038668630720082395158) (lf 918836585008037946) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 132505178595529) (lf 828759097855115276) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507191877809) (lf 9002839868166017318962) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3959644171) (lf 112163272884288) (lf 3959644171) (lf 3959644171)) (node (lf 138001260109995) (lf 1144030862041153620) (lf 138001260109995) (lf 138001260109995)) (node (lf 1007691) (lf 9002839848374808018958) (lf 1007691) (lf 1007691)) (lf 13872496543862660726840)) (node (node (lf 128104447402149) (lf 92365419561000) (lf 128104447402149) (lf 128104447402149)) (node (lf 8412670172895966150788) (lf 1062965523153518652) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443613413) (lf 1044931881579905060) (lf 16443613413) (lf 16443613413)) (lf 3490065))) (node (node (node (lf 2483200005) (lf 3211625) (lf 2483200005) (lf 2483200005)) (node (lf 34637770711055) (lf 136347495432238) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707854109071898132620) (lf 8560136001704948105224) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057627309) (lf 8707746001783609655338) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 13758734477) (lf 1080971124496269356) (lf 13758734477) (lf 13758734477)) (node (lf 135801968418983) (lf 927853678659469376) (lf 135801968418983) (lf 135801968418983)) (node (lf 102762974726248130400632852) (lf 7674692288364302270476) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16846348531) (lf 104465953177656) (lf 16846348531) (lf 16846348531))) (node (node (lf 12751913102) (lf 954873085252239432) (lf 12751913102) (lf 12751913102)) (node (lf 12685107373) (lf 950360685840629772) (lf 12685107373) (lf 12685107373)) (node (lf 761933) (lf 130851414065166) (lf 761933) (lf 761933)) (lf 1040507)) (node (node (lf 128105521160329) (lf 7527172394363048755240) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729796874249) (lf 15839420524) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911015) (lf 9002857874867945439268) (lf 16040911015) (lf 16040911015)) (lf 3227943))) (node (node (node (lf 2617319431) (lf 3252619) (lf 2617319431) (lf 2617319431)) (node (lf 133603213598867) (lf 1144050653250650158) (lf 133603213598867) (lf 133603213598867)) (node (lf 114912858267791) (lf 792711609138135052) (lf 114912858267791) (lf 114912858267791)) (node (lf 69826438324271) (lf 11946819634) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 149538950184968) (lf 837769597188259894) (lf 149538950184968) (lf 149538950184968)) (node (lf 3825655849) (lf 136347495694400) (lf 3825655849) (lf 3825655849)) (node (lf 581655) (lf 81373390077966) (lf 581655) (lf 581655)) (node (lf 1117027414004498644) (lf 9002947960054632546364) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 8412490009117514285188) (lf 1144027568137027662) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17114325175) (lf 1062965520469164052) (lf 17114325175) (lf 17114325175)) (node (lf 106994141370981130044981282) (lf 1044931880506163220) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 1711431637323710524)) (node (node (lf 129205167038635) (lf 819749694476828716) (lf 129205167038635) (lf 129205167038635)) (node (lf 128107668971721) (lf 792711608869699592) (lf 128107668971721) (lf 128107668971721)) (node (lf 108807751488355205487591464) (lf 134151425392676) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3440955))) (node (node (node (lf 598025) (lf 3359103) (lf 598025) (lf 598025)) (node (lf 4094107685) (lf 9371864823832450269238) (lf 4094107685) (lf 4094107685)) (node (lf 5436465225) (lf 8707601870102859120652) (lf 5436465225) (lf 5436465225)) (node (lf 1144046262788341966) (lf 1062957276011003972) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 1237015) (lf 107214866481210) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 9371873843126332932172) (lf 1531963) (lf 1531963)) (node (lf 5973385289) (lf 8560054940210190172174) (lf 5973385289) (lf 5973385289)) (node (lf 16712130803) (lf 129755526299716) (lf 16712130803) (lf 16712130803))) (node (node (lf 8486322021408760414342) (lf 1144046259834699888) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 97926681079912863791333380) (lf 129756533489772) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8929278100447367282850) (lf 134150351650836) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3195139)) (node (node (lf 59926403915789) (lf 7822320301741961707564) (lf 59926403915789) (lf 59926403915789)) (node (lf 13893197963) (lf 9002749773083725561864) (lf 13893197963) (lf 13893197963)) (node (lf 9150666052579048063176) (lf 104464745218086) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3457353)))) (node (node (node (node (lf 1335435) (lf 3408225) (lf 1335435) (lf 1335435)) (node (lf 6936768500368374268044) (lf 927843783054671918) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306155323589) (lf 11812274184) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315742797) (lf 97867943788586) (lf 7315742797) (lf 7315742797))) (node (node (lf 13624270987) (lf 107213926809644) (lf 13624270987) (lf 13624270987)) (node (lf 105015777091763) (lf 954865382027067450) (lf 105015777091763) (lf 105015777091763)) (node (lf 131955422773448) (lf 936845488912203788) (lf 131955422773448) (lf 131955422773448)) (node (lf 132506789224625) (lf 104465550524466) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1810581) (lf 10939531328) (lf 1810581) (lf 1810581)) (node (lf 1126003273486450858) (lf 1144050653250650208) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1810635) (lf 103363622961166) (lf 1810635) (lf 1810635)) (lf 136905775456441)) (node (node (lf 101716168335497) (lf 837761893963087912) (lf 101716168335497) (lf 101716168335497)) (node (lf 13893181639) (lf 14161510460) (lf 13893181639) (lf 13893181639)) (node (lf 16443547813) (lf 6789203550022498926628) (lf 16443547813) (lf 16443547813)) (lf 3424537))) (node (node (node (lf 10000343173) (lf 3178861) (lf 10000343173) (lf 10000343173)) (node (lf 132503030833321) (lf 927853678659469358) (lf 132503030833321) (lf 132503030833321)) (node (lf 61028331806791) (lf 104462731952136) (lf 61028331806791) (lf 61028331806791)) (node (lf 8855504637150434525356) (lf 114360618450986) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 9961593105863866925062) (lf 102265520603182) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 9076653869361651925158) (lf 1117004865827602496) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134705007206549) (lf 104463000387596) (lf 134705007206549) (lf 134705007206549)) (node (lf 2007157) (lf 127555697705016) (lf 2007157) (lf 2007157))) (node (node (lf 352291) (lf 1117002671837872200) (lf 352291) (lf 352291)) (node (lf 35738356244527) (lf 1044951121422778380) (lf 35738356244527) (lf 35738356244527)) (node (lf 794719) (lf 6936714443421567451156) (lf 794719) (lf 794719)) (lf 17114816755)) (node (node (lf 8560118005452542083208) (lf 918826689403387944) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 114912455614661) (lf 6051162634893771505672) (lf 114912455614661) (lf 114912455614661)) (node (lf 1908841) (lf 8560172045895129923620) (lf 1908841) (lf 1908841)) (lf 3244331))) (node (node (node (lf 11208302727) (lf 3449251) (lf 11208302727) (lf 11208302727)) (node (lf 1089973376418857106) (lf 9371783759039157452854) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 131405532717199) (lf 8559928838321111941132) (lf 131405532717199) (lf 131405532717199)) (node (lf 110620845065368920025317422) (lf 1062950678941237304) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10134659219) (lf 107214598045750) (lf 10134659219) (lf 10134659219)) (node (lf 8120705081) (lf 1144050653250650176) (lf 8120705081) (lf 8120705081)) (node (lf 1777863) (lf 8560027918612425900046) (lf 1777863) (lf 1777863)) (node (lf 134706416615636) (lf 127555966140476) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 30239724216359) (lf 1117009268907638868) (lf 30239724216359) (lf 30239724216359)) (node (lf 1441187619047702584) (lf 1062965521542905892) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876163) (lf 97866467393556) (lf 1876163) (lf 1876163)) (lf 14093884496544365527102)) (node (node (lf 1053936882281627786) (lf 837764092986343468) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8560262142083443769540) (lf 8781289765007005958152) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132506789404841) (lf 8707628905994274553894) (lf 132506789404841) (lf 132506789404841)) (lf 3440961))) (node (node (node (lf 110512261111941) (lf 3473791) (lf 110512261111941) (lf 110512261111941)) (node (lf 7852204069) (lf 1080963973644025910) (lf 7852204069) (lf 7852204069)) (node (lf 53331750395977) (lf 7674593209172499939340) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856946257) (lf 1071971072335528016) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1237127) (lf 954870335869190202) (lf 1237127) (lf 1237127)) (node (lf 33539064422427) (lf 1080976068271931468) (lf 33539064422427) (lf 33539064422427)) (node (lf 8120967257) (lf 828759097989333006) (lf 8120967257) (lf 8120967257)) (node (lf 17114783987) (lf 129756331606096) (lf 17114783987) (lf 17114783987))) (node (node (lf 22542605918217) (lf 6862963506918730334248) (lf 22542605918217) (lf 22542605918217)) (node (lf 125907840344261) (lf 950367285460631602) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047258181) (lf 91270471270436) (lf 7047258181) (lf 7047258181)) (lf 3326211)) (node (node (lf 97318390292621) (lf 7822347323339725979692) (lf 97318390292621) (lf 97318390292621)) (node (lf 59928820162629) (lf 91268592222216) (lf 59928820162629) (lf 59928820162629)) (node (lf 9150666052579047833768) (lf 8707908129171172032550) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3490125))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3391829) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130304812884139) (lf 9371900847131911159852) (lf 130304812884139) (lf 130304812884139)) (node (lf 100344237589254090412032012) (lf 8707628889501600137224) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040960235) (lf 801737502104109098) (lf 16040960235) (lf 16040960235))) (node (node (lf 109962438189190) (lf 878296496611885096) (lf 109962438189190) (lf 109962438189190)) (node (lf 7852040213) (lf 927843783054721082) (lf 7852040213) (lf 7852040213)) (node (lf 7583965261) (lf 6936741460621285212172) (lf 7583965261) (lf 7583965261)) (node (lf 1657386792662138960) (lf 15570698344) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1261038683465875464) (lf 1144016570873266234) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 105016045559987) (lf 8855392031758801862734) (lf 105016045559987) (lf 105016045559987)) (node (lf 14564368585) (lf 1062946278613024782) (lf 14564368585) (lf 14564368585)) (node (lf 9372063017957968363702) (lf 134155988795496) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 31338833158153) (lf 774711501327269928) (lf 31338833158153) (lf 31338833158153)) (node (lf 125908377247941) (lf 950367285863284792) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852564549) (lf 8707628904894762926116) (lf 7852564549) (lf 7852564549)) (lf 3244301))) (node (node (node (lf 1089541) (lf 3539297) (lf 1089541) (lf 1089541)) (node (lf 8707709976289488437388) (lf 1144016568389681198) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306960629957) (lf 9002812823478508863496) (lf 130306960629957) (lf 130306960629957)) (node (lf 7315497005) (lf 8560136020396645777450) (lf 7315497005) (lf 7315497005))) (node (node (lf 5167489029) (lf 107213926957100) (lf 5167489029) (lf 5167489029)) (node (lf 105015777091735) (lf 918844280247222336) (lf 105015777091735) (lf 105015777091735)) (node (lf 1728707) (lf 11812306956) (lf 1728707) (lf 1728707)) (node (lf 1085498367650955440) (lf 130853829984306) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 14832279693) (lf 136352529055808) (lf 14832279693) (lf 14832279693)) (node (lf 4362575931) (lf 1098994316682887176) (lf 4362575931) (lf 4362575931)) (node (lf 137453719142602) (lf 8781587005880947834894) (lf 137453719142602) (lf 137453719142602)) (lf 1121531563521933528)) (node (node (lf 128104984289445) (lf 918826688061112360) (lf 128104984289445) (lf 128104984289445)) (node (lf 15503777927) (lf 14161576004) (lf 15503777927) (lf 15503777927)) (node (lf 7449927719) (lf 9002839860469435924516) (lf 7449927719) (lf 7449927719)) (lf 3178789))) (node (node (node (lf 13221601413) (lf 3244399) (lf 13221601413) (lf 13221601413)) (node (lf 131953275011240) (lf 116554675683374) (lf 131953275011240) (lf 131953275011240)) (node (lf 100949364644900102929465358) (lf 127552476479496) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69826572574827) (lf 129753781469226) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 5435940877) (lf 113262784528430) (lf 5435940877) (lf 5435940877)) (node (lf 1515577) (lf 1117005965339246656) (lf 1515577) (lf 1515577)) (node (lf 9002984002601856041108) (lf 114358605185036) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 991349) (lf 104466221613116) (lf 991349) (lf 991349))) (node (node (lf 1466531) (lf 1080976073842098252) (lf 1466531) (lf 1466531)) (node (lf 34638576148527) (lf 14161133582) (lf 34638576148527) (lf 34638576148527)) (node (lf 1585320401457348696) (lf 91269397528596) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 1144052310303654074)) (node (node (lf 58827026571307) (lf 954855486422417448) (lf 58827026571307) (lf 58827026571307)) (node (lf 128106595147913) (lf 8559919828922833928200) (lf 128106595147913) (lf 128106595147913)) (node (lf 66528037642281) (lf 114360215797796) (lf 66528037642281) (lf 66528037642281)) (lf 3424565))) (node (node (node (lf 11208417415) (lf 3375485) (lf 11208417415) (lf 11208417415)) (node (lf 7852204083) (lf 100062001102902) (lf 7852204083) (lf 7852204083)) (node (lf 1071971074416623758) (lf 792714907673067532) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 140203907735759) (lf 1062952877964492860) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 172051) (lf 100066497658934) (lf 172051) (lf 172051)) (node (lf 8120639529) (lf 927851480844189768) (lf 8120639529) (lf 8120639529)) (node (lf 1728663) (lf 7674593210272011567118) (lf 1728663) (lf 1728663)) (node (lf 8121147495) (lf 107764890763326) (lf 8121147495) (lf 8121147495))) (node (node (lf 100616656707719) (lf 131948912312387) (lf 100616656707719) (lf 100616656707719)) (node (lf 565315) (lf 14161330214) (lf 565315) (lf 565315)) (node (lf 1892515) (lf 103364025614356) (lf 1892515) (lf 1892515)) (lf 140204310388927)) (node (node (lf 24741897609229) (lf 927836086473326636) (lf 24741897609229) (lf 24741897609229)) (node (lf 8560262142083443753096) (lf 792723703497785352) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132506789388457) (lf 1062946280223637542) (lf 132506789388457) (lf 132506789388457)) (lf 3178821)))) (node (node (node (node (lf 1335429) (lf 3539285) (lf 1335429) (lf 1335429)) (node (lf 130304007577765) (lf 100059853537326) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939109294114897932) (lf 846773496096194568) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16846282987) (lf 936845490925469738) (lf 16846282987) (lf 16846282987))) (node (node (lf 1812045835) (lf 92369916002344) (lf 1812045835) (lf 1812045835)) (node (lf 1499191) (lf 1116994970222854202) (lf 1499191) (lf 1499191)) (node (lf 7584096337) (lf 8707628891700623392780) (lf 7584096337) (lf 7584096337)) (node (lf 132507192107185) (lf 15973351534) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1261056277933637640) (lf 112155286831139) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 105015911276715) (lf 1144027563506270286) (lf 105015911276715) (lf 105015911276715)) (node (lf 761931) (lf 97866064740366) (lf 761931) (lf 761931)) (lf 13872496543863466164312)) (node (node (lf 97318121824421) (lf 92363272077352) (lf 97318121824421) (lf 97318121824421)) (node (lf 7822338331541218279556) (lf 950367286131720252) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443580645) (lf 828759099465728036) (lf 16443580645) (lf 16443580645)) (lf 3408145))) (node (node (node (lf 1409392645) (lf 3309923) (lf 1409392645) (lf 1409392645)) (node (lf 34637770743823) (lf 116553870213166) (lf 34637770743823) (lf 34637770743823)) (node (lf 8707854109071898132676) (lf 7010609499510527197192) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130307900154029) (lf 104465013653546) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 13758472331) (lf 954870334929666092) (lf 13758472331) (lf 13758472331)) (node (lf 105015642841255) (lf 1080973869248479296) (lf 105015642841255) (lf 105015642841255)) (node (lf 64327135043605) (lf 8707691942095406694412) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577896691) (lf 8781496956978144444472) (lf 16577896691) (lf 16577896691))) (node (node (lf 1237135) (lf 139651063988288) (lf 1237135) (lf 1237135)) (node (lf 532541) (lf 950350790235832332) (lf 532541) (lf 532541)) (node (lf 794717) (lf 127552879132686) (lf 794717) (lf 794717)) (lf 1121531562716496056)) (node (node (lf 101716705222793) (lf 1080956277062369320) (lf 101716705222793) (lf 101716705222793)) (node (lf 57729796874309) (lf 1099005866588143720) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257831) (lf 8560136017098110894116) (lf 15638257831) (lf 15638257831)) (lf 3326245))) (node (node (node (lf 7231862348606289805445) (lf 3482023) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 102816619585683) (lf 131948912312366) (lf 102816619585683) (lf 102816619585683)) (node (lf 131405666967755) (lf 134149546344456) (lf 131405666967755) (lf 131405666967755)) (node (lf 69826572574799) (lf 1044932981896839218) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1225023080049508360) (lf 131954482479150) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 35737953558569) (lf 1117009263874179136) (lf 35737953558569) (lf 35737953558569)) (node (lf 729111) (lf 130851279847436) (lf 729111) (lf 729111)) (node (lf 7852564565) (lf 8560226102284798001212) (lf 7852564565) (lf 7852564565))) (node (node (lf 125905692598437) (lf 954876383787122766) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819325111) (lf 950362885400789012) (lf 12819325111) (lf 12819325111)) (node (lf 876647) (lf 801737500627714068) (lf 876647) (lf 876647)) (lf 1711434936395595836)) (node (node (lf 90068884478223274941366282) (lf 918828887084220460) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128107668906181) (lf 6051171642093026263048) (lf 128107668906181) (lf 128107668906181)) (node (lf 108807751488355205487820840) (lf 8781713118765142343716) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3424567))) (node (node (node (lf 73735) (lf 3473789) (lf 73735) (lf 73735)) (node (lf 3422855189) (lf 7527172402059630149686) (lf 3422855189) (lf 3422855189)) (node (lf 53331750412365) (lf 792723703766220812) (lf 53331750412365) (lf 53331750412365)) (node (lf 1144046262788374758) (lf 12752126014) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 14295408787) (lf 102258876825635) (lf 14295408787) (lf 14295408787)) (node (lf 16644513974) (lf 1144024264971386952) (lf 16644513974) (lf 16644513974)) (node (lf 1108004269683425430) (lf 792727002435371022) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 8523800679) (lf 130854635290686) (lf 8523800679) (lf 8523800679))) (node (node (lf 819747502366670982) (lf 139648916504672) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1613893) (lf 116011631509572) (lf 1613893) (lf 1613893)) (node (lf 1990851) (lf 127553281785876) (lf 1990851) (lf 1990851)) (lf 140204243271870)) (node (node (lf 59926403964941) (lf 1116987273641459756) (lf 59926403964941) (lf 59926403964941)) (node (lf 15772262603) (lf 7231862342004387381256) (lf 15772262603) (lf 15772262603)) (node (lf 136905372803241) (lf 97867675353126) (lf 136905372803241) (lf 136905372803241)) (lf 3342661)))) (node (node (node (node (lf 1335431) (lf 3359067) (lf 1335431) (lf 1335431)) (node (lf 103915460010125) (lf 1144014369366392878) (lf 103915460010125) (lf 103915460010125)) (node (lf 112713566560397) (lf 1044931879700856840) (lf 112713566560397) (lf 112713566560397)) (node (lf 15772246187) (lf 1098975077511102506) (lf 15772246187) (lf 15772246187))) (node (node (lf 11476770955) (lf 92369916264488) (lf 11476770955) (lf 11476770955)) (node (lf 93696104730989123407855654) (lf 9371864826031473524794) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 132505178579145) (lf 846773496364630028) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507057856721) (lf 101167015591986) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1270046982567772170) (lf 113262784528448) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 855787295844221098) (lf 9372026969911710318676) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1007643) (lf 101164599672846) (lf 1007643) (lf 1007643)) (lf 13872496542763149099064)) (node (node (lf 101716705222823) (lf 819747495453573160) (lf 101716705222823) (lf 101716705222823)) (node (lf 1630279) (lf 1071972722408276028) (lf 1630279) (lf 1630279)) (node (lf 15906676933) (lf 1062946280089419812) (lf 15906676933) (lf 15906676933)) (lf 3522833))) (node (node (node (lf 4630683653) (lf 3228009) (lf 4630683653) (lf 4630683653)) (node (lf 61027123585063) (lf 139646432968750) (lf 61027123585063) (lf 61027123585063)) (node (lf 8707854107422429315212) (lf 8781496930589865377800) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 130307497500845) (lf 107763548586026) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 918828891447050372) (lf 1116999921515298860) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 105015642742935) (lf 954875276826345536) (lf 105015642742935) (lf 105015642742935)) (node (lf 134704738771141) (lf 8707709956493916209164) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577880243) (lf 107764488110136) (lf 16577880243) (lf 16577880243))) (node (node (lf 1335331) (lf 109962102308936) (lf 1335331) (lf 1335331)) (node (lf 12685099180) (lf 950362884863918092) (lf 12685099180) (lf 12685099180)) (node (lf 14832804045) (lf 134149948997646) (lf 14832804045) (lf 14832804045)) (lf 1007731)) (node (node (lf 6789194545579406164104) (lf 7822320299542938452008) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 99135164195684672269221896) (lf 15973638254) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577781927) (lf 103365099356196) (lf 16577781927) (lf 16577781927)) (lf 3326247))) (node (node (node (lf 2617368583) (lf 3375481) (lf 2617368583) (lf 2617368583)) (node (lf 837769598262853778) (lf 837769590544482358) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 131405666967695) (lf 6789041407241773760524) (lf 131405666967695) (lf 131405666967695)) (node (lf 69826438094895) (lf 846777896827060280) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1204243) (lf 878304194132918326) (lf 1204243) (lf 1204243)) (node (lf 8120639543) (lf 139646433230912) (lf 8120639543) (lf 8120639543)) (node (lf 974871) (lf 6272631653468280750094) (lf 974871) (lf 974871)) (node (lf 136355885498596) (lf 114361826410556) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 1026913085091496068) (lf 116559172075604) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 139650796044470) (lf 14161182740) (lf 139650796044470) (lf 139650796044470)) (node (lf 1892581) (lf 1062946279015677972) (lf 1892581) (lf 1892581)) (lf 2089087)) (node (node (lf 129204227498123) (lf 7822239236948668891180) (lf 129204227498123) (lf 129204227498123)) (node (lf 119311039013001) (lf 6936615357632695353352) (lf 119311039013001) (lf 119311039013001)) (node (lf 108807751488355205353373736) (lf 792727004045983782) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3350935))) (node (node (node (lf 4899282953) (lf 3383707) (lf 4899282953) (lf 4899282953)) (node (lf 4094107669) (lf 7822347328837284118582) (lf 4094107669) (lf 4094107669)) (node (lf 62128917192783) (lf 8781388846397831544844) (lf 62128917192783) (lf 62128917192783)) (node (lf 1144045712696983758) (lf 13154779204) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 450583) (lf 900827140340645946) (lf 450583) (lf 450583)) (node (lf 34638710399027) (lf 954875277631717452) (lf 34638710399027) (lf 34638710399027)) (node (lf 8120901717) (lf 8707628892800135020558) (lf 8120901717) (lf 8120901717)) (node (lf 17114800375) (lf 130855037943876) (lf 17114800375) (lf 17114800375))) (node (node (lf 1035927981061849222) (lf 1144050657881211000) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 97926681115941660810297348) (lf 134154580000884) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876069) (lf 6272640672762163413028) (lf 1876069) (lf 1876069)) (lf 3227907)) (node (node (lf 59927477723149) (lf 900814489917128748) (lf 59927477723149) (lf 59927477723149)) (node (lf 8634004080183119200394) (lf 90169080578056) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9150666052579048063144) (lf 107763280150566) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3490121)))) (node (node (node (node (lf 1597579) (lf 3440993) (lf 1597579) (lf 1597579)) (node (lf 8707709976289488486564) (lf 954865381221548078) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724033677) (lf 6789203534629336137736) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584194637) (lf 6936804527508742930474) (lf 7584194637) (lf 7584194637))) (node (node (lf 13624500363) (lf 878301994438541356) (lf 13624500363) (lf 13624500363)) (node (lf 101717107957927) (lf 1080966172667281466) (lf 101717107957927) (lf 101717107957927)) (node (lf 131955422757064) (lf 1044931879969292300) (lf 131955422757064) (lf 131955422757064)) (node (lf 1085498367919587536) (lf 107764085456946) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1548429) (lf 13087014976) (lf 1548429) (lf 1548429)) (node (lf 1126004372998078634) (lf 950336496316022792) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 2056413) (lf 104463134605326) (lf 2056413) (lf 2056413)) (lf 136905641238745)) (node (node (lf 128105521160359) (lf 7379535391378320605224) (lf 128105521160359) (lf 128105521160359)) (node (lf 15503794375) (lf 12617244732) (lf 15503794375) (lf 15503794375)) (node (lf 15369543845) (lf 6936777502612443775012) (lf 15369543845) (lf 15369543845)) (lf 3490073))) (node (node (node (lf 11074084997) (lf 3244397) (lf 11074084997) (lf 11074084997)) (node (lf 11879678120) (lf 112156629106734) (lf 11879678120) (lf 11879678120)) (node (lf 61028331806735) (lf 107761266884616) (lf 61028331806735) (lf 61028331806735)) (node (lf 1080994218401956012) (lf 8707908131370195288106) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 13892706443) (lf 107214866432046) (lf 13892706443) (lf 13892706443)) (node (lf 9076653869361651925142) (lf 1144026463994478656) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134704470204565) (lf 107761535320076) (lf 134704470204565) (lf 134704470204565)) (node (lf 8121131123) (lf 8781713129760258621496) (lf 8121131123) (lf 8121131123))) (node (node (lf 417827) (lf 1144024269602144328) (lf 417827) (lf 417827)) (node (lf 69823350956091) (lf 1062965519932293132) (lf 69823350956091) (lf 69823350956091)) (node (lf 778319) (lf 7231862348601457147924) (lf 778319) (lf 778319)) (lf 17114816747)) (node (node (lf 8560118009301034123400) (lf 8855355982071061905448) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128106595147973) (lf 6272523563778688778248) (lf 128106595147973) (lf 128106595147973)) (node (lf 66528037642343) (lf 107763145932836) (lf 66528037642343) (lf 66528037642343)) (lf 3309867))) (node (node (node (lf 13355786375) (lf 3506553) (lf 13355786375) (lf 13355786375)) (node (lf 8929061901273685835922) (lf 900819985864589366) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 131405532684431) (lf 8707502790911056789516) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203907735787) (lf 1071957878195994680) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12013707411) (lf 900827140072210486) (lf 12013707411) (lf 12013707411)) (node (lf 466985) (lf 7600977402648716738632) (lf 466985) (lf 466985)) (node (lf 2023641) (lf 8707601871202370748430) (lf 2023641) (lf 2023641)) (node (lf 136355885383892) (lf 8781713131959281877052) (lf 136355885383892) (lf 136355885383892))) (node (node (lf 88858040197222780681601030) (lf 1144030864524427348) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1441187619047702584) (lf 14161313828) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876131) (lf 6936804515414115024916) (lf 1876131) (lf 1876131)) (lf 14093884494345342271550)) (node (node (lf 8633913990596238000266) (lf 7822257251347178405932) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7969930299079227113608) (lf 78074452492296) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136904835915945) (lf 93469628776486) (lf 136904835915945) (lf 136904835915945)) (lf 3473729))) (node (node (node (lf 92368171745412) (lf 3506559) (lf 92368171745412) (lf 92368171745412)) (node (lf 7852204053) (lf 1116992771199860790) (lf 7852204053) (lf 7852204053)) (node (lf 62127843418185) (lf 8560036924712169029644) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856913489) (lf 1098992670099800144) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1499287) (lf 102265520914490) (lf 1499287) (lf 1499287)) (node (lf 34638576115755) (lf 1117004865827766348) (lf 34638576115755) (lf 34638576115755)) (node (lf 794713) (lf 846773496498847758) (lf 794713) (lf 794713)) (node (lf 16577880247) (lf 130855843250256) (lf 16577880247) (lf 16577880247))) (node (node (lf 57727112241189) (lf 774711499179786280) (lf 57727112241189) (lf 57727112241189)) (node (lf 112713432342661) (lf 1062965522482430002) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047258149) (lf 792727003911766052) (lf 7047258149) (lf 7047258149)) (lf 3350935)) (node (node (lf 130304007577771) (lf 927836087681400876) (lf 130304007577771) (lf 130304007577771)) (node (lf 44535388872717) (lf 792727002032717832) (lf 44535388872717) (lf 44535388872717)) (node (lf 9150666052578913616040) (lf 127554489745446) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3359055))))))
set_option maxRecDepth 524288 in
private def p35741 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1af483d876b20f20d4c4be507b8e661d043a8832712f941e639c83270ea141de32f86630ae941d61658298a0bf0ca43a84885910a25f435e832912fe0cfc4c3854120bd411e27c84a1208d41ce78f835f20e3208c41287e0a0df0cbc81c506d8a1617b439750679036261643b8874910b261c44289850d7a413282dc5410de20d0c3ad48858a722212443c10f04ee0422442c9870a5e1b4c3688509094a150483386bd110a221c4bf832f2072416c434897b10d61bec1a780ff103a13bc2a384fb13020e7c1f385750a4e185c18d506b86be25e61a28978a0cf419c4c350698a261d42833c4ff0a5e14f419086bd0a8e2074411886b104a21a43f087510e661cd44c686f712fe0b6c1af83390ed5419627f8546a0c71d6c830c87510ee1f641af505f8a5e40e48248869099a21ac40e8546a0bb0d1c74e505b8de20d0c8245059873a0f9282bcf490ea141564358868a09b13e4250852b01da4132829c24b05154146406882510e21d423f8c86b0fe1202642e8808a09f1284279904d896a412e2eb8f1ea093150439a90390eb621a44358878a08f12d40858807900e21ac3cd50458ea2151c7a4cf4910d1410e37b85d90aea1cfc32f8768a083129436986110ae940fe03680d2a07b208c412885ea07721dc3ec50398e6a1d4281bc5090e55052e01c814aa06b141c29c84c2a06714dc1bd84c2a0630b94282810e8b73025c7ba45b78b7216dc277502f8c2619ba816c741200f1c0c3b54fd1828616e47e84f4f82863d3c15684ef0b72401a7a7c14302e20bb437c8f4ea05715b42b0805d02e540a642f879f904a1e7a813c58d0bed401614885a7200940962ca8640a04716a40de50218a1613ba80fc6091fe9407630681daa03715a431d50198d3216342d7819b0bed405e0a382af0b5e066c0b84843828e210a80ac6050466024c0e750138b5e066c7db501180c213ba807c5a90cdd4036049822b039d402e0a382af02e1402637d850b0be61cb2803c06902e5401609c817b046e0582801c09b03b940061b3840306f13ffe3dc87a69ffb051c359825a9ff7051c35c825a8fdb20643f64ff98f621e9a7fbc1470ab6096a7fac419085a149a7f9c39f07c93fc610985950dae1b7439185390986149c3d0860b0c813fbe0d88fdc9fdb07f404b81d89fd707f40ef4fe9874200927f3c09101553f961b384af06ed3f8e0a385610ad205dc00a825e9e2718147894fe1828e004c00d81770ac6097a7efc6790c713f7639082f29fb719e42fb4fd98a0e13ba7ebcf5d0bf13f5634585f89fa70a7c1754fd180d205d27a7c5b909dd1cc60258f4e8e531ca426f8730906f215441b4fcf8c0e18ea7e6c7bd0ef23dc23b9c773000d1dd63ba80069f97166431d4fc98c2a149a7e3c855107d0e561b4842b07293f161b38587095e0de278ac1411e291e8621384150a4d1e0e3c187a09f87149421a41578282164c0ab4fc18b323efe0a081569f7b0da41ca4fbb80d213ba7dcc5a90bf105460a08045042e05427b9c603027a02442018f729f6f018c0b94fb58b3a054e0a081529ee73dcc0e74fb3806602442018fb19f1a18a2421c0df1f051dfe3bf88428f63218c3d84faf8122100c7b981d08f6b0504026859f02ad1de63bc87b4906315543bf88309f5b11742934fab86d6019422f85b30751073630181cc9f5318e47d3c6090c16149a094c1290a4d3e962ba802502da15d4012870502020b0a7d1c01b03a609727d0c6b30dad3e7e3d987bb90ca1eea7c9c18f02823e7c0aa85570ab23e4a7cfc009001605cc2b081dc9f3b18340ee4159828205627cdc7b90f093e661b4804d0b3e0e427cbc369009a167c1c94f958282164c0a947b990c61ee27c9c1730026077221cc4e1058510ce21c851d08653e461b48395004a14ec1f884349f1f00540794f8d815621043c4c8190f113e2e2838f898a7213127c3c7871f0b21543f54f838d6609727c0c09103de02aa7bfc14102a13df60a0804d0b3e05527bdc83f0f5721543d54f798c2e027c0ef482d8ef220b42aa4f7781363dd630981dc9ee718a4321c7b910c620f231fc63f0ab2190a7b8c13d00ae08ac0b14f6f9d723db676b83591dd13da67b48f069ed701542d281629ed33c2c33d8f0c9ecf17d40d3858d04493d9604f85269ec702742934f61813618340f04f5f86c61fd642d885d0fb917fe42787f48bfb17fc2ab85fc9aef04ec09c813d1aed3d761e783bf09dd3d6e309867096732ce42774f598ece19ca7abc61503b93d5672d86811cb93d4e308866c9ea30c741f3c7450e8615d21f0c3e709ba0f827a7c369097e166c1ca4f4d8282167c0ac46118c22183c2934f4b87e6149c30784688baf20742eac86b100d152e2eb854b0ba93d26435881c9e8f0fac2034f4587ea11a27a1c141028606f2401c4ef0ec6149a3c0c78110053d061ce83ed0922118a79fc39d08cd3cf63a0876c9e770fb42174f398e821ae412e46758c260782339c6750ac219ca79bc1dd0c2a3cd630b85269e67168c302865c9e6303e409a4f2f8b1e17d2796c2dd1e570c8c1af4f2984960a62793c0f701da0432792c5051e470b5c3894f218cfe19f476c4f1f8a7a13cc29585469e3b0b6c1658a6a9e3714f424784ff0a913c66296853d090a3c5e27f8542813302642934f1580920562789c13d04620be40e64f1181be096a787c1390295) (ReplayFast.packedGroup 6 0x1f5c41d47ef8fae1fba08bc819022d1e3640c878c8aab218c2aa477390c61dca40ac86310891ab642986ac8aab20a42aa4813905e15523d2c82b0aa9146640b851889b3204c26c47a3902a136208bc7a5022d1df63d18116800f1df400347778eee001a865c5a502cb04ec0b245438a7a150a81ac4ff0a8b14f42a250158d660384150825a8983141c29b84c08ebf15043af4f258dd23c924c1c1471305404e25290349f8b00dc7e25009827a4052801c14520053ede17490089f3b050c7db45b9828a16e27b0c1451ec13e0e0a38f829f2716d47ad4f57828a3d5a79cc1471e7119d60a28674871b0da41c6439386d20e4a35dc4a90d75038e25580e282ab05040aa4175828605d20bbc14302ed07660a281d882e7050c0b94171828605c20b7c14302dd132625284c88987129426144c7894a131a1fbc36d07ed0e3e1b4838e87230da41c843a986d60ea20f0c14503c1076e0a281da83bf05140ef41dd828a077212ec14704b9097e0a3825e84b7051c12d4257828e095a12cc14704b13c460a38f109ef30d3c4be4c0d8286404a5b5c1451ef1151e0fc8f9285cf4434397407980f20b9c04482df0a8d1e7630d836f0146100c86589e48a8f022403989eb09fe14f43ce8c2d010e142c2f6872f0df6275407b8547021d1e76044807309fe27b41238f1b091e207c7ce8e59181a2dac42e850b078a1e7408780f501ee13bc886c6fb13a9151e3ce885d103e14bc2a34fc79f8e042a885c39f09dd40ce1b883b68fe7277419b83291dad01e64f582e7221a14bc16384ff0a7a02242a3881f10ba1fcc3ce82eb0df6442c4f484a50a7240cc4f18079020e043c07284d509860dbc24583b6a06712944f584ff0a5e14f42a3881f10ba1e7488682c7011201cc083810f01ca03d4819903513ca0e0c841848509de01fc1de8c42a233120c30f8efca22f0fac2025115807a3e3c042511393aa444607b8f1789fe14f4087909b1e2d443e1f68434a21b14244f48089058e442e78f80ed103e21743ce910980e6041a883d0b70e25208e01d807e85cf27bc4f5852f0d8e022417384ff0a7a151c411881f104a217442f879d0e26135c86a50dd81da4372882c5ab0bf5440e1ce84eea20309fc1438da4a1ff1cd44f850fd869e03fc15f50fb87d2028c21a50f9895e2dda7e3c0f713a91fae7e387ea8ffb20943fe50f78d7a1ca23f8c3991e8e0edc3f887f8a1eb164c2fc50f382ba37ca878c53d0a8d43be1e28086a1db426408750eba0760d8a874c0e50989439e42e87f2a1cb426c08350e38f3a21743ee835e90eb21dc2a088750eb5435e2a090d70eb9438639d854106921bc43ad500786aa401a259c4a10965437e8648364a1bb1b2482342cf859e0d8a86dc72f0b5a13ba86cc6f70e55435e32889cc8ef7001c40c877a9eeb05147ba50d580e6043a869c18d17ed42ae2358479090a279c85589e4a1a30e74847480d904a20323f2c0d50f2f1f943cb47ff90ee1ffa7cec089010e01cc6064111828a3e72083c111099e041a867c9851095422e393908b208543363e587d8a197125c21950c98216431684c87dc8537133c266829a898312942605063894a40ca822c827205b1f8c1b2484d909e21327bbc6f90bb21c9a6f4c4ef0e4e17b41d44ce59bae33941198de893171c0c4c5908890d3125479f42bd8e260af44344f2d9e5a43044c6d0550fb5262e3a083511eee25f24c3d0450e2525fe2a0906292fb03fc09a497987da149a044c0891316261c4bf897912fa25ee19387390d8e3e2a4bcc97b12f243148164979931a261c4bf89790112262c863c6e509fa429a862c97b218a0d544c650c5930e02244c584fd0672430e37290a78a7a14bc39a90a6857b21ac42c42bb857613b415e50c18e721b1c82f50bf8a3e0c6285ec351205942ee81d8360a08b175442c4f8b8a7a13f429790448fa712947c547cd85320c143e6886b0fa51f2e43b87caa173216438950b7930a215a408c87710221362850c6fd0e0215d24bdc97b0112262c4bf82d305e2428285ad07106c53e262528f888fc71f943f150b38d921c4a858c87d1003213c40050af80ea043a856c6c70e2542ae333839d21530fb42304f298dd20b3479450a78eb6419c2a34f779eee0c6a852c27f0211150e27d84890a8542562548526930316bc2fc4885895612940794089930e25fc84a897b110a022437d872b0a162604043807505b630b2851c0750211428611f8e60a13f0a0c6d147cf90ba1f3a84ec10b2137207c84cc85d0f39425e30f8f0aa0d71be437a8574811325fc163898701122634297832f20ca208c41287e120d54256044898d0e6a424e297905b20ce4192848c34320c2416a81dd03b10e90226044897ea11f199c230508d8e7e1cf42ba508b89521cf435d50898e820d4c3b850878d9a4132262c4a5098913061bd84c0a0cb14f483250858b1a18ea840c4a50981262641288229307037c12b4089847e260c37b888521021c9c2f6808893071bdc4428989048e2de48408727210a13bc4c18088a10b04c407f876b1cde25ec3a0833b12f9260e1e1839d1d0211ec4c1508381fa0e8427750818a1602264c08075183a021e0438009011141fe2458f16a087178c821507d85a20d8a7eac5a90b1a3f52442c9870a5e13fc29e8547103a21ac4348884a0f7128407684b4910b25fc442898d0dee)) (q (ReplayFast.packedGroup 6 0x403627f807d08d6151440e85d500f244b42f98729201a0f8a8bfc041007610ca8bec807020d45ee28a8758a2f3026405b51778aea45d61f9866108c145ce4008446a2e31cd48b7c6e50eb145ae18a8526a2d3158c36a5159815e45628b2c09b1ee9457e88890291e49455e26a870d021d455626a83b6a2a700ec05b80130101453e27f85c507760ee426a84d3021212bc38751138c361a12874c0ff026a3de419c835513ba27c4861c73b20f71b942a048a7873a455c453501d8d7a43a222ec61108ba0fda7dbc39d08c5228e32980bb1a4d1fce85589d480fb27ac27f852f22be01f44f284850a8a207440f882720aa206487390990f2e1fcc4f7904f1146278c03a911113aa430c09a80b9019e028c7db89e9188614e402c8081007a010409684c309920c8426f86bd0ea21d543998735080627c41db87710732199c4f34fb786e2453a451c9eb0a5e13fc2428545103e20644f7904f104e1e5c40d87ff00f217c445189e90a0e1b1c79289d5218604d405c88a7207e0f92451c52f09fe12142a288270f2e207c40c881d20aa228c3629123229e27541b790c307c204d403680b9019e100c3aa874d06421cd439c89f1131627723f9c9eb0a5e13fc03e89e5090a151440f909922be01e40bc8fb713d2129429c85090fe601e42f7852f09fe12142a2881f213220743fc881b0ffe40747c8916320f604d405c90ab13aa1bec8b550ab81ee0b2c087507b86721cbc3cec6e10dee1e7280ec07900da40741f2836f072e0e744f383eb1e8e03142224fb793ca121483d48a7872e0e748b4479da14e27c203ed15f13d614bc27f80791146229c3ce848b08f2278c4f385f100fa42ac1f6839d13d227c423087350c8a43c440d881d130a17543ac86e50de227bc4ea850b22aa3eda806c6bd22a51e7629d915f13d614bc27f80791146229c2a2881d103e209c82a88190f2e1e744f4900d13de413c88980b900fa278c03a8c43019e01640518081007a010409684c908660c8435e917080fb14ec2f8837b0a0e01f41f0515987e210c2889c9ef13d614bc27f8545103e42648ac89e300ea04d486189d5222303dc16b810ea09f03fc3639110a01b457c3ce89e913d614bc27f8545103e426429d807902f2228c453900d0fe7278c03a8c4322ca04cc3f94f9180f20b1c17491128fe71c242978545103e439c40d89850cf21fcc4f887351f220ee41db857d22dd1fce1a987f2a01b142429d837b209e01f6831807d00f60464806479d93d614bc27f8545104e1e5c40f8819103a415429d907b13de1b148919137229e2754072836f01fe1e744f18075218604d405c80cf014604b4219832122e3186c3aa50c386720d5486189f08f3b27ac27f907b13de453c1b7913701ca14bc2a286c5104e1e5c40e90550a7601e42f883e100da456405c80cf01461e7409683210ea941ee89680790bde14bc27f8545103a175483d8728a2df1cd445288a10672429c3ae89cd0dde1bac32a916d8b9e1e963d28834a2d713bc881839722d344ec4f3516780820e3a8b2c9e300ea14248b1813500b23dcc040516381ea03fc0879161859627528afc9eb13da123c1218e80a2bb02e4069515b8b2a18ea8accf411a52455e4f380bb1399455635e83dd22a70dbc258507b8d7a41ea8a8c3ef0a4d3c9e0808f26a29f14ac3628f1f229b175c25844b38966175440e90f09e531f2c794514b889242c43ae51498966175440e85448f031e04428514781f200928a2c6e522871cd42a051418c3e1a1289fc4ff0a9144f62cd83908dbf02e41cc84488db31b7c2ad86d8a17313e43628533096a411c2ea84d7217144ee1f58444a27315fc78751378a561b1489ac5450bae12d2899c0f901c544c62da8176a25f1844338512d89fe14ac076854521363f1a895c339026944a63bd8812a24f16441c85125900e0422891c6c51e494486890810e9e9b01347a65121a132448288ec539094a430438989dd0dc2134c372911d13e1448640f8548a23f206c2a4511d8e820d44293877107d21914333844313cd446e1f58442a2233c944ea510d8b7a07027e3c079058e0ba47e351018a2a1d4a868c04b072141fe328834d0ebd413e1bd901ca083104c293501d8be60f82806c43101de0fc401250018eee1e1a7f5c6fb0e593ebe1ce83dc9f470b548884f91872e134c1cc875913ce19142334f73807a01042614f6b82023d9e02f84ee9e6f0e1c8404f2781f6009243bc04b1f2121ae368904090cb3d9c2fe48638b063eba42ec1451e6d216e295904e90ab07bc7b94853808a3d32427c4f91e4d21261429100908b1254868483b8a7a41fa0a5c58b029520be0a2901c905705147f5482982764032412c5832001007600e8fa28eb706147b541cd827a07320afc13b02bd152629e854882c704ec0b14161827605820e7c13d039d072e09e81ca83a304f40e8437586ce0dd21bbc36706ed0de61b38378888b14fc22244b5894212d2258c4a1096115062a0875a8ebb15043ae47598a821d62225c53f0895112629f8448888714fc22144478a7e111a3d1c8250f451e5641287948fef20943fb477790aa1dda3d2c8650f491dd643287748fd321943f447a990ca1ea23c9c84f0f251ab642e86ac89b3217426c481990ba216a3e3c85d0f8d1fe643587f88f8b21ac3e2451990ee14623e8c8770fa11f5e3eb8848902f) (q (ReplayFast.packedGroup 6 0x12490ec59d02b1486e005801b01e548660258fbca42f419c2a252158a6212d2909c3d5078613ba908c5ad0b5613ba907c4ff162548362488430a3f3079470c509fa3f2483484f8e9aa41b09b41388db6a3f337548fc8ee4a3d747ac2a2520b8b32086c0ac5209a13a3c62903c0f70215481606f80f2930f1b242988986a20f1b1c39a91070a81480e389903d0a891c56282881921321c5426b810aa36714148d952018d6e3c428ffc6b31e2147f618c8f57062d47ee00581dca3cb14cc8f24209841204428fcc2691d5147de0ea8574a3eb13dc8f9c6c50a66261a3e4c80d0f91414e1949052857b0af486051f1873a12541f251ef891e40d28d9c52f0d8e46cc87851ed870603c480951eb90ea206a8f4c50b0bda0f728f2c0f70d9a47928f3c6510ebd01be04d8024800f20c403780069f9718347e551e58596411a8f1c73b069615028f0c0ed23bf0b2c08551dd812e07728edc05d104527ce242848b13e547660208fbca3af0db429349eb8d8e27aa8ead123207a3c7a8e9c07701a547461b78430a39f209c3cb80d2a39b14ac2a251cb8d9a417a8e4c5a92119471e2768134a38b0d2c8a7479d8f3a3c6a8e1d08d0ed1470630b809f03b946fe0228158a37b1b9438951bb8ab207728dcc5e10bd615d28dbc595236b181c2ba51b3a07a3c9282fc73920bd46c640987ed06e946be3a083188e1f1cd4372874d0e1e19ec3ac51ad8be61cba8d5c53b0a4d46a61f7853b203f10c480f842e9f4701cc7d151a78fde1eba8d2ce77095e356a8d1c5ef0e51468633586690ae9467e2cb839090bf016406147a38f46217a8cec5630dad466e2cd838ca3330fc421b5197931243c28cac6b10dad464e3a08770a32327a4096518f873a11828c1c51508151fce30f87f3080945ce43889892069458e1f58518a2c314ac279847d06e245228abc3930b2e10d2892c06302ed3cee2498f3aa23b1bdc39750ff8dee1da2874c2510d75413e37891429f8f17a42ba4fb787da11a27c8c59f1f7927c6400882093df0e7424d49eb85c21c4a4c3c987096927a6023839093cf1ae478849e5a2e621f24f1cf730381275624a8fb6939b449425a48a781da44941cd48a5a1ce0eda450c40b0fe714543a6479d903a17541cdc53322c5039e07f870306aa0afa03cc07913d501f61b780e5098501e61cd89e901ce278c28180750f3a01f4235852f0a8a207c84c807913de1fcc07282e1020d1fce281852f0a8a207c84c911113aa439c40c881d20aa206c3ff853907760b8488e43bb8a061af4264836f0776455c1db42e789aa043a03cc0e713c6140c03e846b0a8a207c84c80750f3a01e42f7850905cd0e6e3f9839b13dd1fce4f5879d00f217bc29980e713c6140c03e846b0a8a43fc40f477d8a4a10da29ec1690e0a16ea073c79d00fa27ac27f846b092e27942968545103e206440d89850ffe12544f383eb01ce147c29c89e90efa27bc89189d521d2401c05c89f10a7a111a3bec79d00fa039c29c918f13d1039e3ce807d13d613fc235849713ca14b42a2881f1032206c4c287ff092a279c1f580e713de413c1cd89e9094a141c3638f2513aa43a445380b909de111c38189f10a7b195c4e6439b80fa1fcc4f540e78f3a01f44f584ff08d6125c4f2852d0a8a207c84c881d0ff2206c29e849513ce01e42f888a51142142c8c889e90efa01b40738fc723061ca439787310df645846b140e780e20fac07280e720260dbc7a3840501460294312861d025a0e6c17a83368efb142c3ce807d13d613fc235849713ca14b42a2881f213201e42f882e7a1563e4417344d18df61cba1cdc7ff00de03143bb8007088a1df4268839b0a321cdc41851918f3a01f48c7c9eb09fe11ac24b89e50a5a151440f80790be243fe07690fea31b0104040518b8a0e1b4c1c09080a2c703b436684b4a25b1c0c1aa8770a25717cc2f48390a1ff13e484c88091f8e43dc25a500d80b202024f6c35313bb1d043b547f388d613fc806479d93d613fc4f6807d08d614bc2a2881b103e209c4c290990f2e1fcc24d89e50c7e127c30f89dd22ba312c1ec83d70f3a27bc88890e913a91e764f5852f09fe01f42358f910e5e13b4895879c93bb27ac27f807d08d62774285850713de27a4806c0ed226d27764f5861f176a0e7427f807d08d614bc2a2881f1032207482a89dd13de413c3638f2522061d344ea870321fd2776036861f13d613fc03e846b0a5e1514410884d103a41543fc80790be6277480683e313e227a439a838107061d343a9815921af0a0c6e849dd8dee01e42f9850b0c3e01b41f1836f080a145434287530c8a422419489dc8fe701f44f6853b0fe612741f6807d08d627ac27f852f0a8a209c3cb89e300ea457440f90991036261489689e9094a149c39990ab22c6275409a833906aa435c4f8514f8ca21d72896c9e300ea27ac27f807d08d614bc2a2881f2132439c40c881d0baa453c4f78f9101da12d408486bd09aa44b439451898e6a1d62896c5bd07711fce4f584ff00fa11ac2978545103e426440c8079225a27a4283906309820dec07286bd230e27bc2f98fc723061cbc03686fb0fe5461e170810b230b135c389518380f217cc7e3918107c544b64f584ff00fa11ac2978545103a175403c80ed226e12d44f786bd225a17cc394500d80fa11ac03c912d0be640348c0c4e90e5d) (ReplayFast.packedGroup 6 0x129c2775369803612ac9195367994a12bc6334e0d9cea07bc706536587ea02829b1c14702860b029b0c3e507be16447de535f80b200ec04150b39c7a3a8417d8ed68e2f13dc85947118e22133438b535d8ebe4d6e8589238a487156492153598e061bf412d49878a0a03b44c352bd83ea4af27aacf551cb1411e3669046a46b14d491a48a789f2229a8afc50522bd117628e845ca643183499052c1807a01fa83fc6f120fd44d62959134a41f1834960429784fe0a5a888c505241d1ab628291108947128c356484f8596213a181c59b06054d5e39a905aa3b706648ed50278b52409a954c3f525514a2601f9288a6ab026c0ec51598a7645621cdc4f90735052e09c814a9fdb05147f6535383fe20ba412c03310494d4635b85690ac619c435c8770a29313cc2959148a69f1cec19f907aa4c3119c23283a524c1150e2a18489269b20844268688a6971c0437e908d20ee1db27ecc4a51fb14d262528539268f149c22ec09d08b94cee1b4856f0aba14e499d52b587d64ad29a2c32724694d0e9a088c1068e23729a0c33d067622ea99fc4ff09f22562828c6cd20a1202629584f30d9a202425a48b58a1249c2454c8a90c3e189c45a48a9928e1884454533d8d8a3c1a455c8ab1172193c45a533b8dae420299cc7470a4d4cde3378468a66b06940aa529ba53625a2999c0731e2d4cc60a48c7103e631d2997d29d043d4cb61b6836b211d47a61b4836b23d14cae0d39312a6531424993c53909854c9628484c2a64703fc161532183fe18f298fc94d127e0dc44b0482b812e20aa7e3c2e524dd3ebe24391408a2f12547d74303897e0e4a180c3030a2e0c023aac5df1f8d1d3e3a785110ea94c763108684a26f13f489b4395808e165c1ca531b95721204556531783b2076c0059316a633051c0a2831c8413025c104475b82761d6a81dc36320761d7a94cc04525314c5e2ac8154a62b025c0ec53138b2601140aa5311a08a3c7a987c5af02e14c362d782a502e14c2e7fc815ea613164c0d6803f02a94c060d09300a60f205441953058d32091a43ec3eb0e6a21f2981c3d9010521562c18854a60316bc02e8174a5ff024497ec603039d4bee3219008a5f316d40b852f780c605ba97ac6010c514bce21f8f32a5e301740b752ef80ba4bb62d78172a5d7015496c52e98ab20782973c19900ba16d40b952e5845e024c0e752e380aa0592970c7a70f62058296fc5a30ba14b7602b823925b14b6e02e8024a5b3169c0b152d78cf24ac296ac62f0ae94b4e7b88f9f20114b3630992cca5a3026c33a51cd89e64732967c4790a914b362da8676a5971744964c8170f6d4b1e33c8672a58b16d47ce429784ee09ec6da4295852e135c14a40858a160212961c02b1e1d4b062cc82050c814afe30681ff20054af62c292bb1ef73dec314524b8b4615fc92592bb80623c3a95cc3cd1f314ade32b875ca56b0e642398444a5670384158825aa563181c31c52af9ada4ab66e3827b1d714aae33283a308c14aa605f80a0a54f0f4c2c8804107254a962c685950e4d4a8e27d84730a894a8627d8548a38b1cec8e249f18a7602d4096487d88ee193c4008759099a134c2a289f10885200643e887f1002262422184cb0a894a7e64b8d9103ea399a94ec1db03c2025c1135293808216441e983909bdb21344104db1875617d26c0ce6b1b3607c46534cb79cca36540f28e109847199c24c86a897f7308c0c5817f17f5308e6f6817d1845323e6478d8b192207c47164c8f990e07ac0f28c78990f4a4c6db4c71991e32dc64381e918e132de0f78d80991f32dc6d881e71c5131d663a81eb03e2361a63acc8f03ca31d2813c68b204d4a6e4b685c512714a662cc815498d300d401c803118d14a5e17d8e2ea26b13cc89a52958f2e209a949ccbb03ce38b26c0c1f51b014a4672a8e6104ce09941318e911ab6487c6cd528f828205146c5528d84e235d2945c61303b54a260d28f7ea50f166478a52858b32054a892c5b522494a0e3b6876f0e0242328f8c5f123e14a062968544a4ff14b42418544a4fb030405f8024a13713fc24580750a92426c888527b8d52115c35047a58f4a174293cc049099149de024804d098549d62b2856b0ce149ce2ac8670a4e314e4840501d9032426480e526f8a0a042a80ec5051e4a4074085526d8d6649ae2ca86d6a4d31b5c2cd84c2a4cf147c18d52658b6e05da931cf31026a13ac07e846324c30fd4012525f88ce49762758134a0c7141c831525b8c160fda92cc0e30049495e0ee86130c1a1a9292ac043008e130a4f3c31b13ce0c5a929d0a10edd482e022920aa4a31ce43a8524f812a030a926c74d0152460a925c5d12493205c3d752478e7647aa922c525085d490e2b486daa48309ac14c523f80ea310a853c6f1214d48f68d38374a477115c24d523987d6111a823c0ed208d451e07e914696132c243298a4ca46f187c3a952358c3e1ce43a947a387321e8a8f2c0ed23c948ce1fb8526a46314d415e522f8d8e1ce41948f8aa08f14cc8235051a0a212d23e4c73f0ee10a2e25a87c9051548b665281e71c2d48ae3d58786a45313e429986cd07362026404886d20bd489e3138752a44b13e425a4f61843a3d8411342bd8d8e0af2911d223244a382c0f88c82a44b07940f38c96a447364463781eb1afd48860f281e91ccd3e3e0048f8ea43f)))) (q (q (ReplayFast.packedGroup 6 0x538e2cd8436a8c3047c05a9460a9c3123c2a454df8656188439c94dd8a5e51c4a6dcf490ea5536629584b0a9af090c748548d8e721884a464325864a0d82856c2dd2159535637284fd28e2207c40c89ea87130e2426154d38c8a0e5c7db5121891601d489044c1a0c6210c26054d19dae1d2c77e54cf89d201aaa66c5d106ea532e3f48834a2270fb424894c3086a191488954c98c421a22a63c52f2181531603b83b8a9870fb4248918ea9830fb43359094a97f01d406954bda5564252a55c525086a125c29294ab025945d624983ed25560e748ba90950c620df479d50958aea0f9c84a54bb903640d2a5cc3ed0926423a951c3ed108937e612780e2914b11cc45292a2988331046e0817d1bf152de2e28542a96b195c51954b3874613ba400c52d10014d2e9a5876aa96314ac07686c9272152be2cb8fbca95b3dfc3da80f1099152ae21b830380960c0aa54c16700d5529e3f08989254112262448548a94b1f5c3db54a3898644f42625197a32e1f82a50c0491efd527e22c8526a93b051c0a182c4a937051c0a28316a93301249da5497873211b41db54958b2e165484054938b2e18ea8e8c5610c7520364c4880d0a8a12c423591d0a92315b431d548f992a07bc704547f866651faa46c32b0ea551062999440a023019480847f38a6a1fca8abd1570861522e29994898d8a41e2a43c48b01a91c560728714a90b0cc41b05483a18a0d92a40c09907ed51fe310874e809f0e0c7b9925524ee013aa3ec4fd28e151ee3da8432a8f3138c29354778a6641e2838d07128e12296452881ea8e71b64292851f232a0e1ca3954758c6a02d421a54738b2a10baa38c52f21e1480e27e9202a05b149c30883f690c340b443050b981da42e28c2c4cf2309460e31380a92306489aa2ac4cf28a944ee237913aa8df199ca3144f786e213daa27c3eb289d4dbe197936e89ef13dc29884b0a70f4e1c293546d949e199c521546b994e30740628d0aa8d31c1488554678dfe13ba9ddc2032775519619a812ca8c71c0c1a89192a8c316e418d4fe99fd20f8aa2fc0630375489e29a8331244d517629a9078a8b73a746b4826f1b713d7e7af8712a70f1d049c394598636515e30b83f69e8f11c47a3545590324612a29c2dd0e255146197874ea07f02e481f544f88e21112a26c2a109dd446e269911a9fd30dac7f4544b89020352450c7f920aa2282a24c11b1f11511e3ee8362a88b02b4793544380ea28a2a20c0ed20a150fe39a8739152150f67b2885ca8771ba41698712a72b14d49ca54398a3e04b2a1bc6c50ea150d63ff844a85331ba428287d90fba1f2c40c909905323c94139810aa867501429354318abe15c436b542f9baa35d41378ea8a85b00540b381011f060b12a15c6330b3a0882a14c045276946762ab919ca84f15742b786d6a84b1484234542382ee0e8c2da8468a84316d40df53f18aae4fc299cc56f0ad60db499c541f8aba15942fa53378aca0dac2b5836d266d507600480b6a83707fc31f5419841a4a22a0bc2c305761bfc12e4f91809a3e42a0ac68d0ed1504e0248fbea82315642ad8746a81f037c12e51918a7213243e993c92321503635786d70aae1c1aa05c16f02e2019c2db5409879a3dcc1c8540784d236a2a02c09f03c1500e1d08fd8a80318340ef53ff8282051410e4da784d2369a207c147049e3e92204c4090a1e103a9fed20b02594fee26f84e10581449e1e59126a7f31d0418d53f78b2e182c31c53f58072162c1bb87ed0f5a0ccc0a553f38c1a18e29f8c5610c714fbe02480f2a7db1d2c78153eb89be138415f53e98d621d1a9f3c3a100f60f8a9f2c5590ad21b5a9f1d3c724d54f8635887470ab246529efc05900fd4f763e88304a7b7083c31f53d99d620a046d353d78ac605ca9c1c1b9270607029eac1fd27754f4e2cd80471f794ec69e393b0a7a30acc15884eea79f1c0c3b753cd842a18fa9e5c6b327114f262ca859709914f1e2ad85690c714f1627b850115d120061f5846f0cae20043af53c38cae02ec91c53c1867247aa9dfc46f25014ef62cc8158a777025c05b53b98c4e0ccc3a753b782d206fa9dac59d1f7d441e3729106a46314143749230a76714e49bfc7d326fd4ec62ca86d4a75f0e9423453ad8a72149a9d5d2891b6d4ea61ce8fd8a74f14e4934d2691f114e960648d1c9e471ba427e8f22a74714e426453a18502371a9cfcf4920bd4e7640c91bca73719dc3535399869647aa9cac73927294e5e31685749847308c35053958656489a9c9c06d1e2d102e31380a90815482607b9208a72313f4878881f103242648c349ef87c627bc1f0440787d2101a9c7cad31e32207c40c881d20aa13f429691b314d21b1c17090c10e262a3437290bd15b54e362cb9218a7171ba479147e5904e12143f2514d88fa0dc48a68544a713167436b446588ca11a41ce849ea70f1d047b2831aa70b0dbc264498785c2261a9c1c05d02ed493682a87f90a6a189c9265381a32a1b5c1288318a6ff3e64264537d890a4a029bdc84d0fbd4de682a9377865e1b1c3a850eb868a43768759144930f261c26b90dca0770d1481d4781890e194c9bb87811f5d4dde3299238a6eb0d8c8668298a6e70cb41b251838a22460a86ec53121b94dc607780f100494dbe363936d8c3e1d3a68dcd972442384a66fcd1b19be079467b536b86d6) (ReplayFast.packedGroup 6 0x3102aeec1632592173a718cc4d1e0a0ecc77b4c039c620ecc6014dbb876636ea9a6c58d0c7147be8f7848f2699576ead6869eabb33b8c716822d1be552ae19395aaa8ab02d4a555187867a0c92872d0e521e13e6e36391869e530cf44e947d58c0602440558f9b039d1f36254825c899f1ce4363832f05ba092c37487cd0a264ddc15e8867099e3ca23e6c6e9060a1f34a2a87d495f31b3457c55cf8d8e573aaebc09d0185575629a840a9f0f3e1c0555481a902149aae9c1ef1afd47462ab91d0aba31b1c3668aceab9f1b344ae54ed89de1844a7655cd8c22113c1fb53ed8dca1c5a910c313287940862ea839a9e4342f40ed928b0ed13b6e2fc85f70df64082769ced31e423b3c33d8ed09da73b4c76d86811dbd36466c892211c154f667598db702f637ca749c6932b5934ee9f68f06909334ec42493d89b3b0a0c6ce4da584da36826cfcda504ce09f46cf4da59b4a09c474955cb834e3e52ae4c6912b59571e01592e31ff23c3aae2c30d2879565e0d19596ab87082c94455c1807a06bc9ef4f4f9e9e502aadfc30904b956f62c281f52575279632b80bb13ca1d62addc6270c3e280aa87d50f10e156e637a8f10ab6f13ec23e93951e933d2494055b59742502c6fa514f8e6a453aad9c52f2a8b13fc87888270fc65512225c4d3089556c6193833d06bd45468a88574ab5f01a40b955ada0861cf487f558d8a5e13fc8cb958cab570cf41b054f78dca53daad4cee11b6e07a471655a781ba03caad2d1c70ee1568e3188574914b13ec1cc88a4ab431634394516388de4a048b1881aa3630d9c8d84fcd9f9a20a2acfc6f70edd56762d78f9caa3b01cca8e559b8b220e4a972c60325c956661fe83b106e905d627082ab02e93d3e1558f4eab2f082c0a94fd18122074630181d082eb3f440ba806709dd4c16109930498eb004c005808298e3004c005807e98db31c463a81f703da31b2acac67d25e9564e39283d50bf956463db87c12b1f058c00281ceab1b0b44795520785a2481aac5c6672142470a857c503215d45f6076917d0735562614e8256ab0f561c13d826f1d2d561e6b182631ab95616abd958393de127aac0d58104d7560c6a1826b1b45560e14082691ab956066db8d6704de3a6aabfcc3b07663b32abec59b13d155ee285849eaaf3163c38c86d6aaef0fcc2345575802a006c061557388064af2ab8c7b51f7e164c1f15295890a02a478c9193a52a03420e5c74112f20fb4272843508ae464a0b0c1cb1f3e0582ab7cfc104463dfaab6c87113124732ab5ce870cfe3a02ab4c6b304b151d629d83ed092651d2ab3c5790b4a0ed434085d0aacb15f43ad956386ea1fa43d9555b835e01faaa7c58b0fd2553a9c3c09b03c14a7e00580c29d634a7caad4e9986a61d049c34e95a68e471a6dac4cf09aa0ee2081c50309aa040c1dc404f8a0e013a6d3c61503bd36866d38da11d3209d474a4da79b4e36d41318eb09b4f09846d35561aaba419c9a7555f89ae21d2aaec4fd0a9145ee3ff898522f5514e16d9046a2371414a294d3f930a1ffc32b911b0eb131ce36e93250dad31a601f815698cb31a469f8c65006e31ca69fc02f006634fa94fd55d194207c494f555d83e607d464b555b9b2e31bc0fb929e83b718540ed51138d62504436e44cb9e8202e48894443909621443ff8989206a152428784cb0885458e29f852d22c555666ba8ec504f63752aabc4a509521b728f3c34523cd52fe24594beaaab0d041b1517b8892111c269917aaaa742f438181e10c2a1da281dc65720755546390858f233a17eaaa7c0ed06ed55361b387b30fd21dd40528374aa9700a42bc84032a930ecc1ba4d61861e19d26afc205277934ee6af8d61050634eaaa3c34321764d5a795c33b1e55414682291eea09314cc3669051099a4122aa2c2db06bd550e3069002a16f42dc9ab54d9815e02d48fe4f378da6142479b540589e65362874c6ff21d14f1627e93c4a7ef10549fb4fe38c2e50127f0c2af061e3f847f181e09bd33ddc6f4501d85ae4072aa0c47b0d0d461e2829186939b13e44e647f188da1fc2431c13d10c54d1629a9344887310e43975493a92610c2a9fc2df266554f61d18468aa771a9c20e86a0aa730fbc30c539f8a5e4e7ca3855378be60f8aa9ac6b30db9267e039899ea59f13fc967518189ba4602889c0d10146444aa99c19b048954c631a8436aa5f122c950552d866a27c289ac0ed226921d643a87d8aa57167436e55298e6a549e197909185924242a92c2e90e59548e2e48542aa43037c9f7551fa13a3c6aa8ec075136d542625f9508aa37165436e5519818a32ea4ddc0751375545e1b68369086d103e128840eaa2b1cd43a950a5a14a043aa89c4ab0952096a9d0d3a11dad54463a091d7086a10c42cb9094a1b31bdc86c87270bde0baaa87c98928e1543639a875ca75f0fb49d7547980e651e2a85c5ed07c154268ad8436a8f30b5408746618e8a1984a3c550789fe51c2a3cc3ed092651e4854511b88de446aa82c2611d41540e75b83b31d79540602293baa9ff031461e54fd87e20282a7dc635086a10cc1f79405044a088c11e87b4a3af129c8eb54f983d63862a7bc2dd12fd53d61978ed6a9e70394a3254f188f22aa2a77c48b091e2abaa76c5b30ce153ae21b843307da1272a74cd8b1ba207bc63c54e78a5e40e2a72c4790889)) (q (ReplayFast.packedGroup 6 0x247c29788c708f21b7c493836906d640d4356881f00da01d440c890d0be20f8c283891b279f448c9e746ad918e11e436f8927206a207c84c86ad279f1f0c46e507186aa25f236fc8c70dbe41c423c852f206a209c3cb93cf118202ec069807527da142c4865441a06a207c84c84ff21554fb61b4836b00da01d4a9b890ca79f231c23c9035104e1e5c448936b80e623049a0c0bb01a54cc669f88c0a29b13cc8a65073918e15ac2b286790c9e19b424d8efea0e31b7c48f4c6da66231b26cecda120e236746cf50719b4209e46cf412986da129c09448a58d7a417a36fc56f0dbe0bd42b58747064e231c8eb85290a7214ec838897112c22534ac688ed2d06142c9a0893f263e41cc8b08105114941c636f9071119a231c32b9650a0e30cfc2b782f50ad61d1c8eb8539267e41c29a0c33d11a542760628c3aa0d30cf446650538f86227a4aac36906da254e29d842e90db4d043e1c355003e006407f96848dbf231c36f8739129d1b7e3e18959267e1bdcac6947111ca206c07f968106aa1ffc28593cf126a04d432284730dbd1f1ead588c88f871bdc284936b01ea5a044a980e506d20db425388b50a72149c35e87330f8623a427f82db213a51c23e1c32705a20cec829824b0f861f1c3e8886d20d20c124a9c369264d133e19d84ce92a302d4a8b494f89f2245e197944091f70b949f648e38a121bec9b548c7918e255448b895109fe51c440d898526ae238c40e90550baa1cd4297839b26ee253c4a985092d05231e48b968712a60b944a884ff28e2209c3f1968b118e23eab45c74123ae14e4a58894e918f56c446356898e961012b43c9512d0e57e447d5687922e007c00c958d11c603fc1aa9685818604d2a3bd05528ed31a60d68c68a14f0d3485356838df65a0607f936aacff148c277567d94a60cf4551567b9592194c51b5679a4ee055ab3bc20b1f694e5e3199396aceb163c76d40378af60ecc01b56738b3a54d2b38c1f9266959be0d493b4aadb14bcab691caacdb03948efc0f723bd59ae10795caacd34ed4393529f80124a7aa0ec095283a493a4c8c07300ea2642b33c989227d5996a3884cd2285598e09d85a710614a3e0a081471b4605046db82fb251d59869a8825a90030d3440050e1a1c221ec3e783490de241d2b2fc0f72cbd4dee9bd868482c316940b050c586c64314857565f80ea140c1689447a88e043a7b5cf6b1ee601fab2ec17b1cb5596e37d85ef05d21cba4f7c06d13dd41d607b824b20e9596603690aaa3e3142c8f856578a123e22b2ac2db06c9594e14c8362aca31cd4193833f2c99593e378875eac9b42ec3ae4ff99ff24b0a851c5032145592e1aa93ceac9349dc90e51d98b3647628bbc4e90dea45dab23c3d9093d3cd679a831eac8b0fbc21b44b58a6612d2b21c6f90bb21cba8dbc6f90dea46da6f1ce591b2605ec6f151b78d5246dc35356418a121342aa4c02d2a9158fe284872ea2fb0b6c8be44b589ea12d28e4c6f72b3e47243b547f186e21fc2b1ec03d01e558ee025838eac7303dc857547989fe03dca3c5637892a463ab1ac4851f45201e403810ca95b3ed4a56563381ca481ab18c30704b158be303868f22b518f6303868f0c7958b620f9126ac5716444f44f718b4a3dc2964c5a30ba220cc3d8822d0eb53dc62e892c91ee11dce09e809300a61dca311c1850c454b2e00a825c8c4716941d9802d0b0655943ad8623259558a60228fe583c63dfa01bc0371fc9589e0f18f4cac4b01542d2818502c9588e0f1803f1efd58860f19288ac3f016c03f498183362602b0ec30b066d586e02383910fa63ef2aa7d54f106957762d295dcac3306bc1795335807e4cd2b0bc041233d58562b485950dba14e47d3561389d21c9ab08c7270df61bd412d530583624c12b07c5690db958362ce81e30a12056429c9276ac174f94320560983461ca2b03d4cb0a9558162b486409f8f3c5490e86dd18e612dc93b4afb8756020257ac30b14eb1ae412e494b9b6a42ba14cc0f70531143e580947d103e42648738819157e141417294b115f6143c29c8ae500ea122c85783bb2309143e40f909910322afc282850f01ca3f1c26b90ac8a1f207c40c8abf05ca1f4c80986bd0b363c9488d8a750dc2134c29c8507094a209c3f1881d20aa206c3ff894d129603fcb029469220604d457a80b908f2111428783e90a4e0f9c83c8a96ac0b0ce41b1560389f2510280ec0f7203946b628586fb05d246b28d3c58b06ee469c0a5400780e2001a93cc04d24f158068a384ee881302a4313840888930e6423a8448a297195c8a555ff8e761d72205c3eb0815112e28a844aa1171bdc84554a785a6529c1b15071864e41c41b04f2b85a63caa411c0591045479e37291e6abfb0b9475955fba18a041aafcc6f713d90eee1dd80e5020e04243868102abef19143ae55f589ae450aaf9d193206957c628d84eea92f0dc4a4b55ef868a2002a43c075290d29f640c871694d329f453495ed85b60cbc8229506a88f4264a2355eb8f2a1f82af4c5570b521b743935021a0422072af3c50b2205579628583e4abc7115c33952678b3a504c18b92670d661ed463955e1828e050c15d55498afa5522aefc74106a60c6aac7c5a70c0a08b4ac7454f8f621ee47b8854f105135ee26e84eb09c648440d983c70bf13106aef8d7b030a3102aefc1490316) (q (ReplayFast.packedGroup 6 0xeea436c89b0a72475c39984a10e124cec28384e110da13f4463801f003211e406185491ef204d440d8339130a41ec49f909b11d9226e44d889d113e128437291d70e6613f4463852f114623241a2847923d5228e8eb87331145227e250889d0ade1c242ae86d510da246c362889f1181228e25086c50a5e1b9427e90f1218e3e2c40f835914f9227644d84a110da24bc4b0847723ae1ccc25088c7113a143c23c91371f160394198952d1171227629591d70e66128427e88c7113a4efa44fc8c70ad6159432b86771e191d7e32b83450ebd226e436853b113624bc4a688c7094213f49df881f1032007c00c84772876224c476489b8a76128427e88c7113624549df87352662206a44dc4a10dca231c44d84a10a5213f4878881f103223ea44dc9412bde2322436c86d09da27b2436c353003e0064b4247c7886202d431d44a191361284192890110da231cafc89710e6a227c47486f105a21f1a44fd68301fe238c278891712b1226e250891e90fb45eca5d466d8dee4222250c86d094219b23a8c57d22d919b6192836900220dac00c887d093619b445188f70a160f7c1ee85f300fd19b6336887d118e245449187512bf224ba336c56b10fa126c46384790aca4b3c40e87f920aa226c8c195f90cda3bfc455833529e9226eafc894720e6253243ec8c7064a21f4afc852f08f240d440d889b122a24bc39a93309137231c192887d0a5e11e4afc90351036226440f9099130a0da41b5889f09fe279447680f705a258d4857810f113624fc03685ef1a7f142c1f149e588f214bc81a881b130a1cd469f93571175227e4a6935711c121f647c88f5259e207c41390e721321f8c43e88fd09e6227c46b96830a1623dc03a9496913f22fc446c34120f921f61b485090a725a0c99288d709fe58ca3a8c52d10f91286463847910da22341b48011003213fc4f280810a7623ac8eb873309421424840897b2d0603942a4881b0ea2261449f88df20b624323a8c07500463ff435e8733103a207c82a9099020e14bc3a88261185112864468019118e007c81d8893118e0e64446853f113e1284a97489f9e562232250c8270fc623ac27f93ed094223b444f88dd290a0d1445d44a1903e426440d80f7215e414c16884a11235414e07b82d110221bc4497503b88f224d481091cc93cb21b4446850b13ca5a0c795c4ff118e11e42b585650aba14ec47591d70cda1ccc2a4881b103e20844c29099109a3caca96863b2a2e047c829903b1e123b84455864f066224ba829ca6912ea416c491503ba0a640ec31088b8a0a7188444f4f2b8a760da41b680e5023210dc30d8f2b20a6193c342505394d2481c4914f2b91da481c497488d864a231c23c8f2b114623dc89f881f213213fc285836906d65a0c46b9479111a17ccb2c83e2a077193c37887589147231c23c83ab093a0c9448188c7003e006445f80c324ea228a795c325118e279447b92cf104e1e5ca5f80bb117d279624b91e892f714dc99248eb8e8222de1b684a7235521b6463886d003e0064061896d118e11e419289050a5e40d440d87ff130a22dc3229239129214ec8eb874122f625da45bcf7911d6249c9ab89770e820d4cad24899803e0064449c0c31ef1224636289588dbf1b9427e873b2731172e36f85c50b96226236fc93b0b8e224a23bc6c512c1110e362895a864b231c22184770dbe0c9427e84790a92558440e90550f860bd425393390a5e522429c8960864b110c83483250dbe22442838959088611dc17283270a660d7c4c694889123110c23b82e5118e22444b887032d01224637287c7a076233236fc477064a110c36f88e905ca141437483691e561f7440c943b0e2e1af435689588dbf11dc4bd84428d5b141c93844778dbe110c4b688c7064a1ab44ae8f1f1036261423b89770e760cfc95b88d088ef1b7c221896d2b1a1f0c47543258dbe0c9422188c7112222dc3e3896d12ba11dcab647c78ade157436f8443064a224436a941f0f8e4a6c99e89588f8f231c36f8443064a224445b8477278a0c9c2978545103a209c82a87e320f21b143e348b7927625cc4b4895b08e6473436294771039224636f88c7112224ec4b9896908e61ce429792a1113b4de440e48918dbe231c1b4836d112225b449e847725421ce4193852f103a41549a287531292186c29b849d085d224636f8739064e507c36394271e0e3e2c94d487f9ba233340f38e46864b110c19289390dbe25ec49e432590fe0c9446386df09f64efc40d87ff256a207482a94c710db02ec468432590fe1b7c192952f103a41542978890864b21fc463847309f6110c9f6889d0dbe152441387e3230e2344ab0832510da234a44ec8c708e61b7c45b889d13ca0cf4a53905293cb22dcab088b8912343044a4487f8dbe231c221847512da0b9403a88cd067a02ec06995eb06c5110e36f8927123e13f44638479088622442978545104e1e5c9b546ad8a0e4cea221c6ad12461b7c43f88c70886194c4604443918e249c491847b123e110c48d91cd103e20649e74443924e247c23d844313ca4cec283890c90ff231c491847b0dbe249c497873b0c9e45bc43f89892aba247a4f2c5c52a811ab636f88c70d5a249c49786e5123e11e4497873b2a6224541f589e4aa630bd42b5856f0a761d1c8eb49e593ca23029f6c53b06d20db405a95308d5b) (ReplayFast.packedGroup 6 0x4b3e3da859d18e54ad60248156a563524c31f52998fa21f623e6c4ab0f994186830904ea51b2d9c5af817d1651459e1e69166a4eb2d545d984af17452ebe3a58bae9fff3ffc97e523d8d1a4ac22a9c553039d48e60c088c096471d2c591523789521294a955217a9961742904c1ab02ad47d61658164a3e715fc0bf85a50ba147be1d58086a35716a48d551e980ba556a83dc3b320f5472e25484a50b1e1c8436d51b58a3604b28d5c4a9094e16348da51a78d1e46963038670a30f06649775183895212ac183825ca2df1484252851b22ae0e3a8a7cb4f020a2c8a8a6c4db0a4d448629b84349ccf169c96e94a50cb9382e7338e0b190607b464b4e0b83ee07bc7054e679942384c0f58e66a1d3523c72e50b78b2a555a833c5570ab219ba818c48b091e2b8a7cfc4a5275937867028f07030a313a6d2c2a7055259fa6d0c487091e2b826cfc1230a4d3676274876708c135063628f0096072c0c65f8ef308023bd222dc4e308b6149a69eceb91dae09e47804b0396063bf41ff8ccc96070ff42018cc691d7143c58148e39c463adc76088631965234629d84349093046414bc84911a20a5c69e827d1ac9234e4698d9f1b41234e6d28d9c91a3212414b827504f23502467c095025923362d395c691930eac8cf48c5880623b20e6c15f1f3e0732460c605045a2302461c605045a0244460d2eb1f3e073a45fc3130a4d22ee1d788ec8e2f4d9c64d44cb85b64312244c8c1064a122438b84951186124c46288bb11a2233427e846b0a5e151440e85d50996232440f909921ce206445f853907760b948c29030917f12241928717092a01d446148bb89120c9446688cf11a6199c336959f117e0d5445d958d1181233e46088cd09120c9438b8495118613ec2358493118a4a0440d898506d2004400c93571176020403a80ff11c623241b88c3e8e2f233424488cf0e2e23448f4848b11851c5e46684fd09123784469832506d60db423086450e2d233e2448de111a62334460832506d60db423086450e6a222c46891e911864a8440d898526ae22ec07f88e3129e2322445c52f09fa485c8b84717a8e213de833917089971b1427b4489919a233c247888b117e1224468955d104e20843cb884d0a5e42dc38b88c313da137c2654717919e2334247848911a25574410884d111622fc192836d06d6171434386450e2e1182244c8cf119a43a44618489104e1e5c44588bf226e0c941b6836b08c63e94475849ea1d32334467850b21d2232478f852b104e20843cb884d0997233424783252242231429d84caa243123c192836906da0dac30f8faf23de19142de8469207e0f8a874c8cd1182233c24783250a5e44fc40e8827104241543cb884d0a72132c8eb88c5065e1ccc91b488b919a233c24790e911a2448478d850b11820da41b588270fc61e5c8a680b901a65a0c03688bb26860f8c16785f31115453640e9055119e0c947a093451189448646688cf1186122441387e30f2e448289bc0b9297d448646688c1064e0d8419c934301fe52fc05c8134a1d32334467848f064a0da41b6836b2aba209c4108797109a43a4231846101721914069868700da16f42e283e1118543a646088cd08d6557441387e306460b941b2471788d6233446088d12aba207c40c90b70e8242f445d86e905a61c5c8eb8539119142de466852f1182557440e905511a61cd49bb50b18d324f3283ec695247505d62768174a0f700b4ab250738a064482476c03911d941a61009316881714d4205505b8072469a790c7031e41414e2c19598a07714b48a6486383de218a1bcc58b06f13f2e1028fca9ffb0a74b18419f833e4c327ddc6af2af13e9699b832488bb148422e4f8b807e59ba79bc20d26553cae10d92989bd3027ca2b4de58a6e3cda6f0d32d064936561928de88cd319a4a60480d89e620326bcd5e11f492e2e309943285330b3414c4af989fe48223c0c0bb0f0127ae28289ea90c7180c4314a7d8a66472a244c4fb09110de601c8378889342c422449e582ee019c7dd49418aae158c37c85df125f58fc36e49178e8643a2484cd4903ce319a47dc53b0a723ef247ac0911f0d23b62c5923d0295000e002800326163c3a46bc5851e1d231e13782731ba90e2629b83889173469474848ab8cfa3b0a451c8ab1146363c0c18d94915735e46f081891bc9228e0bf965c913f30b40be8da8913b1564b07489ba51a350a44cc6c715f121b66b8826f1d4920462c292c28f87139c293440b88e2102a3d1cc7b194608e462a47159bce3a2411c8d068d5b0eac1d4453f8afe07940c58f131ffe4b0a263c345229d128629b950887333bec77e867b1dfd0c9619284a107322402250c39909421414463891f05ca226447486e9098e14fc4ac80ed23e514fe1b485390992475c35e8741287642dc4b844c791d203dc374891f05ca1c24282853f06d215bc2ae80e50dae47d44ac86ad05de1b1c49c90ad17161e8a239c6e901ee20421ccc4a109fa0c94463836906d621b447a82e5073211cc036852f21e2207c3e186bd113623f428383e3098e16f438a489b90da0c9447a84a10d8a1f0e25084fd064a14bc878881f103250ec88d88d70dca1f0c48444738a5e0b9427e836921ca039480994b111f90e6647a82e511ee11cc950881f2132439c40c839909fa01d489083b7020e461425788fd0a72))))) (q (q (q (ReplayFast.packedGroup 6 0x559aa19c7412d394fb601593eca0a7100ca19402d805a414ab16c0472c591406331865f0cce0c942ba43bb8a020eeaaa6c0292a993fc685b8ff0ad5f02b431f480d8a562032aa7c0352a9d4b260c292c8a2ef1be48bb55db9afe576aa2ac51f28a9571619a95c4ab9b1474ae644738a0a11cab3ed6af2cf93f1e2ce8fc6ac171654b0552f384664bca620c06d188150d69cb8224a1771d047bc934728c51d7e05d8657068a42ec3af964d0fb2134c28a9434a9671c14a5956cf88aa13ba93bd25524ee08828b6c5a322d95a061b5836d2d015b364bc912ead4f2c64b538b1c9ed712947b556cbaaea3cc2a52c34529495b2634a8ed6a2a3199c87f4b098df62c22866c3e722a10afe37d8509094a433415f56c78df60ba481b50c992fe0d7c26b84cd21915b1625294951f51433616282e91e9d0a6e866829aad87118c19256978c3e5a5ab60d2110e4d5ab67d3863aad4f1cecb53565988f2596252ec6f90dea4e5a50bd6ad14ba0cf450b56bf868a0d0c50956ad86825ab2b5ec343067e2962b5dc34106c142ee1a283608ebf42ec3af56b99502272c0ae8a52ad6f138427687268a2f17b42858516ad6b0ba48d156af868a5aba225c3450cae1d7c22592b6ad6708e467256b18ca23a3a584cb091ef12bde1688af6ab5f13bc2db95aead5f0cfc51056ad8676289ab55d20109dd5aa62c885f8ad4f19441a2964ca5ab199c4344a5b8c6e4b5250aca1514b60d04512548393da5a9cb50520785a2520c9035555847a5552b53c7011eb55a96798825aa64706c40cd9322942b0cf419d8a14a6471c0c1aa9322ad471db439f9386ad430d4c79e51c7a38e1dbab4fc9ed06a6471ab4ec353063d594610f9651044550a610f94290445415e82b9470ad33158cb4c4a238676288ab4dc5b71f39288e1a08a22a5330b2494c56998ad219c2b4bc4830d09438e16890e3240d555631985e70d513d7e28282e5068203dc374836326ea3d7c3ee909904e6481a9adc07508ea034a87dd35b22e12c5e1699554888f194c23d80bb0d0a111c068861b21f52c26aeb84ee960f0fcc30c4a49873e19da520cb0914922c1c3288a4096132c2458b4a498cae193c52445678ace15b4338510985be4422400c6f110015a562928318ad2717bc35344498cae02ec22456918b521cba9a5c67f1cc941de83b934aad1f076c87f53178a5e1ce41949316a5330cec191824b06ba4a64182568d88ae04d24b0c51f0a4a10c24afc96112be00926cbc35520ee401a451cd971145568e31595a2ad1740f4a1d56878b26167439656859b0208246c8568188d20c92b33d66710e159be37b8770accb49742345197883e089a57bc34309fe0d7c57b90909a7b34f476b8eb904ea09dc6e394991ad92bde2889196956f2bdc55b4e958e820d4c4f68e951e792bde1978af709fe5976a389655904e1f8cb2a50ed85c601cc1b0897f0fba135c26690ecacb302ec22249e3a4ee278aaebc06509c6149c22d95d6aca301140ab5649987636dc0c58edcac7f32ec77081ef1c5958d616d82cb132d439627f90e49e3b0b8478e56339c1e364c0f28e628e0f1abc383548fa91e3a5c6d1827d1d51394e1438e52a91f523c6d482711d8958c60f78e5104e63a2ab09c4dd09be16eaa7cce6b29f2329a980ce11193e07ac7324d979b36365c9808e6102f637aa8fccd9b1b2f30740c38e609b2339ac8fc8d9a9aff0dac1b684610649346e6c88d1b1b2e07b46bf4d1b9b2207cc68d531383564c4a36dc5630bb21b6ab07c6130ced077e04b81deabdf1374b0955eba3f605522fdc7210bf5382600593b49b1f395c70481e51b1d574e35285a90d511aee2c9859924f515c62b886ff004a094c35d55a589fa1512accc3ed2555561e63381ef1aad55e6b249080aac355846cd500f8c0e1a2c80754a7a94e55e40fa95d2aaf331bc0f48c829fff02447ff95bca663561c9988d42aacb1bec16155619c32079c653555d9d1a07d46535559aab25506aa0827d04fe350aaa0cd63050e36a2a9bc59d237d45a62ab9168a39f123c8e78f1aa327123c8c98f1aaa63123c34455098a5e52daa7ac05918e2030aa6dc65129813fee05f8f4482c30c5c7fd831a800708a40018160937f123c24289bea98f1bdc3b554c1a19e3ebaa5dc5250eca11a2a58c5370a1242028a5c0bb229545ce2979345090645caa53cd971c26079c65054a586c21f643f08985131259929bac34126e9525e85d9144a92732a46d181e71c39523e13182671ba9266e171899a93b70b9416889da9d2b139474a5489a68e04d2a42c6b31ff951de272861120d50b9e28190e721320b9c1db51af86a646baa2bc05908ae507a97ac67b25e950ce2c1803306e9507e04d80c29337266c4cb82d71361266e16882e513354fb62bf818b1e1d4f3e302822d039d4f16048817d03ce23029dfd5570e4d4eb62848392a73314dc4bc53798a1213ba9bbc537221d0a9e15384eea6d7164c0d385f8a6cf166410c8f14a22313e4888423b847652fa9a1cdb904c63a7299ec5a51f994ce614b940f11a54cde76393371d35494e3408ec0a0ef1cf439f907724a54cde17f8e2ca66336a41328da29e93120c7a49234a59f5264967532d82d20b0a995c50926161b4c3935317a9b6151282ec24b20b94c367ce82c4a61716442c79080a4df0b8493749e58b6e2792932c06324c9) (ReplayFast.packedGroup 6 0xd3c76390bd01fe0a3c50481e31cd62c3c7598ffb0df646b4161849f2a66066476b8edd18760ed423f8aea9ff73fec1a282e514a13fee16e8b1c961f06bc0d181b1032e30ec6db8edd1be615fc586c5a52b8d294e0e18a0903c62754586870914a639ac5878fed85b63aca587c179035e068c0d88197187636dc76e8df327da15fc2d287af102e174c1d583b52df52c365298a7985b65c22529cad31572299c51889871dae294c56b8651298241fa529d6a124765a7a4eac2451cd5266e95f8d1c932b5c3c580465b88ae3d6a30acab915960dc4556447383c602da22fc087187608d6039970a838739ac11a81c308be11ccb3e854088e711cc56b8a8b069615060998ec688bf08d40e1847308be03fc09a86151a3a150432d823d132a3b5c34a8ee3046608e47168df31fda066484e8cba932b031c0648cbb22a630ea32dd70d010e3b5c61d8695018a3b8c65d82332e39150668e80bb06720d843ec89850a822c3c54d934f0e76478c586964d0dc241b411c97108c2b347455c80bb15861504556971500ea08f461d971700f1150668e89d5092a3f8c76b8e2d018e03241158cbb1876132e8ed8df288e7117c5108a5314620cfc39d8a3106c253dc3ec87dd14a2261484c86fb0a82135c266847320da46b416390d5132911ce2658a3a838708d433c81c306aa41c4b258ec70cce11cc30a8ed720fa39aa30ac615067a2a542388a9a8c2b28fc238946c88e72ae456184712d9239aa0e1c2351ff6070c0998ec705335a74b6a8a12838739ac7fd81c31a3a0a64b6a80bb08e629e4b2f8ae688e734743338ee3046608e47168df31fc611a41d294228533288451d86151425070e68e8ffb25aa0eac3ab867908e65b5405d8ec7153629e409882d11d66196c11e8197053237cc0e182391c5a4a2c771465b94f22e744cd89c50dee142c0ae89e51be511ce33c8b9b173e288451f8a1314860cec23883611dae1f6434d86950d3a3b847718edd0c0215e422085a308e6196c848d3070b993fee5188a8b14ce0d1c76381331a3a02ec561866725aa3b8c5569715047201d47358df3033230ea79fca3f14760dc4523487994ce28c497b90f313592186abf8edc8c2b0cecb2f450f9d9a218465d43f38c2a4e1a11ad6f9046a0fcc5698afd0a1e39ac122824303c63cfc76b848110f22baa79fc3f315a608d42878e6b0486078c122849f075621e68d682992bfa2c62287ca9f16361cec569909114d10fce2878ed708fe3fec1ce8987046a59f47358ec7048a46b41b081330fb2347479f8463130a0fcc7f188790cde38b42da970688ff11fcb7b4ffb846a117a23fc47f1b41261e2438ab88ca75af4551833b1501143e24f8235173a117c07f850f0df655ec881450f88be127c1ce86532cfa0d8476387d9130a21e47fd91e705ca3acc1548fd9162a261c2874ffbad4e2a8243cca5314424d3c528465395722a2c5188ad7238a21e482a923488bf0d5c763967d2e325b6c5184235846a2b4c57e8a9f149e0cf47358ec7048a090c1aa81e314d20b24759829907561204b7d429982f206c40d781a3032e3b7461d8db71be615fc961924923e508d65ce82990dee08d476b865301fe0d54b25813508be13bc243850b2ded194e5ce8653157228fcb7b96d50a163b1c09891028ca7121c76b423585321bdc5ce849f2af6440c07f8131025e08d214cc2991dae194c1aa8ec7090e2ae454a833d147d194e2438ab90ca62bfa14cd1411ff62ae454a8aff14e628fcad5833b0531450607f964b06aa5a327fdc49f1ff63b1c11a80c124761dbc3b687010e7e05dc9c395d914625a7450942359d8e04d48e38d1d1e6213b407e866b0ed605dc39e8df304be08d4b738e9a9ff70e740998d1d2e365c7c8a08ee31ff655dc11981e11c59450619c83610fbe2134235864522815c7e5338ad505ae5c22b8ecfed1c595c6e5188a510ca70b94b84464f8ca619443274653961e194c52956f989363b5cb7c8afd08e22c2ab7cc49b1dae121cb7c571995462a041a38a52ae2f02a48a98cbaae2b021cb708c3a9337266c1788eb2ae270bcc7595711854a37cab87cb1506e22bbab86c087019230eab85c07513715c261778eb2ae0f08ac6f957059a3a031c65d570381da13e490a570183ce32eab7fd2e71be55bf67f18526a6f719149bd4a098c7e282477056fb893e3b5ab7cc49b15e211ec76b56f7893e2b842468ed6adeb14d4a8a56f39fc63f229ecceb31b6e4f640c392e718755bb691d8ee294135bb4504861f13f1406e2ad901aade318543a3515580ea140c873909922a95bbe0f18242addb18843138afcadd75254b5656e98e6a580ab73c2931425193e3278a42ac0b156cb02504f869a413ab72c6210c4e2aeab71c62719995b8603a8073134952d6a5a96df8ca2193c51654b5a96a2b12b6ec34b141d446e1f3911aadb70d2c1a68a58a2ab4554851544f8176513ab6cc6ff04a243f29aec65708e202ec9ae56d798d230eab6ad69d067a2962511ca2314d14cb6382932ca4df0b941af87f50fba135c84c926eada739541378d9aada3303c0628cfead3b0cec1a08a2090c3100c77042d38dd20b4c389c8610e25446e8fb831a8feb0d7c3fa911aa8ab18d4a2a55c782fa571aae6c5212b9949866bf92608db7155c36d52f58af24bd27ffc1e91ffd4bce33f92f282eb139c0ba5567830a)) (q (ReplayFast.packedGroup 6 0x20b4735408f856e3b341fd8597197636dc04781e303ce38b43068640811f0adc76684d925263b7404783cd1dae0fec02081651cd615fc65d80311336276c3c387ab1e1e06240bf8eb323d237ca4edc4850155136673582b71d9a13641fd820f1e9913661fd8e6b1b6e32ec61d89db0196136476b49db9b6e30ec0f38e2d257e261e0628d1c87f70adc766808f075632ec77083fb079a0104949898713b639ac0d287b493f702443018d670c5200bc7c649db9dba3b8476b8681197636dc0fa89d51be6276c11386a913f5276e0638d1d03324f7a4eac17f23e64924ade43fb9dc239ac15b8ecd1976023c1fd859f009a23ec61d83ab173a146476b83cb1dba15e4a8c8d1d20fa3b8c33d89cf1c5a4b246f9818f0f69273e0fc89318136217228cca5319750fee7358db703ea30ec1d58a531dae0f2c76e9649018a347483e8ee30cf6492a15bce6b056e0fec28c8ee110b71664416c20f2669146615b83fb011e0eac65d89870a323b5c1ec8edd2c42414c3f688410b06173497a808d1dc641f468e45198a32078c0f793351c5a156480180c71a39146682987ed1082160c2e69595012202347718e2d1a3a0ffe0fc9164856f39ac65d808f07f614647708db7056e079c71692bf1a3a031c76b869b28350ade65d808f07f61464770899b1b6e162c1d581650b9a0ffc76b869b078a0f641eb849b1dba506c71687d71dc6168c4168b9d00b20adc0bc818902fe3acc6f98f9d02de0aac2db42b78c0a2e740a587a70f621ee4ac781cf1be608c40cc8f9d25ee3b1c15b85b6905b3b8c302858b027232ec01983671a3a11a4804851d0f7a04b47c2882d01ca0ddc361885a8faf41f49738d1d1be605fc2a786bf8f4e052a2e6c0331f0e0dd228ccdb70b1600cc1d5898720a607d447687ed0fde21043c580ab012202347168d1d0b9a3b5c28c8e6a8b9b0f64a2b8edd25ea3b8a28cc1791b6e07d44c395951dc64b9c9ec8df305e609140bf85ed1db90fee735808f07f614642e6869b27b5173610785cc8a330fec61d8cbb0066023c1d58ee10b06100c82987ed0fde20e43c5851903c607bc71685471be6173435f8edd030a169406285d11a3a19ec8b28ee28d7f1a740d382408b9b0dbcae583e08a3303140558d1d0196024476b8e2d20fa04cc2a381f91dc63b1c6f98237139d0fee61d8cbb011e0eac6db83fb1dc2032c76b869b0c7e13664cd84d91dba4fb43d387b9018a347483e92bf1dc638b409986051d8e08c40e744d98d3616349908e2d018a126c68e8457181a1f5a1fdcdb71876100c0fa88ed2c9205f46f983ad818a303468e408f811e39aa0c6c1e32779059e1d78374822f16a40d690f481b7180c716408f811e045cb0b8ecd011e32ec06d81170d363b5c4ea86991dba266c01983af0afa031c1ba8d1d0fde4afc1d6878b1c5a36dc0f380aa822f036c33c808f19763b8408b8ed70d2a12647718601075a36dc0fa818d1d9a010489e8087201a463411e81af02ce01e475991a313b50eb60d28086831b32ecab98179010d045e4ea846b02ca045c34f80c7091611e468e8adf0266199c51c8ec715ca0d1455341178366021a06dc08f1976059424f8ed713aa40c2047ccbb1876284c0478ee10d36117a047c6791876032c76b869d0d2a3b8c047843b0931023e3008edd0b4615e461d816517362e7c0c68ecd1f3236dcb2481f510224af492587a70f5a1ebc29683fb254213ec1d68815102e206c40f86590cba173c37287350dbe136428c80db011e045a0c6c6010b4615e401484030766552c49887e70fda46c440a88390cb217442e686e50a5e063435f92028c7f078c31f499b812202344cd8e2c94a7032c61d4a13987632ec24f845e93d3165c4f44a09876a0ec476e962b1d99275620083ff1dc2585c76649878802100c76b8981879a3b323ebcee3278a37ca30acc3b1b6e59240be858d130237ca23fc3ab036606641e68edd1be63b5c34091f288bf032c76b42518232359a0e1c0951a39059e1478b0f1d6605e400480510202059c1d28df300d606cc0d28edd1b6e432c3d987a902963b3413e913d1dc9059623f81c302ca42f47bc861508be094456b89ad00e630ec9ef873523da580c56542518c2a117c1a7949b1ef203fc5ce8e6b047e1f5c37d85ed0a1656bc39390832d06440ca3482c5283e493c128926728691f5e16d97128c2b0d3c4c387d72cb65ad48d685090c2a466c76647d7869e261c763828f15aa39ac17087d71d65265643d881913d5261e76390bd130e596cb5a91ad0a12466c7668f3f068a26524c3cec7217a0a3c73587d71ff63aca3ebc1790cf206c40cb81af03463b746f98c3b1b6e169497187b7102e1f5c8f983ab076a3b5c34d869509323b84771843b046e180432e4879875612620b2c47f038605945338a31130e21e44d68d1d02ba02ec22f8df315864be4434498794625c7cafc8ad71572299c1a686f126ba2b0c7358987035e0b2c7594987987601d48f88aac82cb11fc0e18a792bf205945ce845f0a16502c6f996b92d7e3b1c0998d1d2a8e284c11c87352c9905967f685ef1dba1c2433c89871cd605e45ce8197035e068c6f98c3b1b6e169402a857f0b9e577441987b102ca0d0476381331a3a08ac716830f24420474ac04987847a39aa23fc1c314a63de485e847f15a628c456b89870ca25bb476b447f93aa) (q (ReplayFast.packedGroup 6 0x18f6735802d07f2063c2a38f7d1c5a083465d8091005202aa26ccee3005a0fe497a88410f1220fc3d5883d0f721ec47358db727da30ec26c8e2d2012347430b8cbb0a8237cc0bf958e8c2f00c47f345418332016492794c326bd136601683f925ea20fc3d58db727da30ec4208789106e20f43d8867b0c0213646f9817f23e64b740a583ab1a3a3b3402c918c89b336dc9f68c3b1cd600b41fc819920564bc42658cbb00624af40558189011a3acc68e829f2b825602265c1fd23b9058e77081632dae39ac79b8cbb1dc600b41fc80290a82069c0fc8f9482c73b847718e6b005a0fe46db81631876132c65d803109b21506716809101561e143dc900925fa347460695d889b300b47358ee31dc2058c61d84cb197606cc26c8d1d018e150226cc1b300b2507ca618086899706cc6db858507f2132c71684d91a3a40243e0877f2b2a150676b83d9010d13662c2805926be13641d583d31dae3b34aca80390fd60dd227dc6432b29132e5ce81fd075b025c0ecc53b10b9058e6db85851dc6058c65d83ad03b237ca1d6c17d25861e9c3d892eb25ba08dc156c5411a3907661d68e6a82c716147718e6b005a076471682ad1be6576402a817d0b4e3fe40b142ad805616141fc8c0d0336347480487bd0f821eac7c2877f102256540c38ed71d66107c766837906ea1b341d595511dc907662c28e6b005a0fe45ce81fd03b237cc0be92c301121e9c3d781b10f621dfc75992dd2b2a401468e8ed71d8e47049aa8423117d076604b8e6b03fa00b40cd808903b24c3c0c38eb3054a0a7ca6c41c391763b32047c3d9011d05967a08670822f22fc9aa40b7aafe5524a658772811f1a4408b402d82ca023c01682ad1cd602dc6db81a51e5502de7358215055a00ec05b84cb1dba02549ea8e2d038613ec34793cc89f715fc76b8d1d1dc619fc21f860504663ccc423883709f605e463844fb8b46399c2e88df30756066463a44cb8d325aba15bc57f0b4a47cc41988350f621ea40b180011e1d0ab67358215055a01147958f370b3205e40c78edd0c7a3b8c15b8ed70cfe3b8c6f98045277602dc71695d9012a181468e843f1ccd0ade10a869b2d5e02da156cdb7055a3b742bf964903863b5c61d8e6b042a2e7415b83e1008e165c47d91790c12190215bc3b504a227a46d0868f1d9a3b8c2d185d1106a1fa42429548855b42c473541c39cd61a6c9e640e99bda49fa06dc2a51d8d00b60478165005a39aca0c8ee11b6e03a40e18db7055a3b5c0bc803b27aa38b40f4858525263b3401c83fd056e0eac1ba87ed1082036a15bd2931d9a0ff401d93d51c5a180c128935f0cf21a4c68e862925f63b8a156c4fb03873b740bf84ca82eb0ab427740e99dc200ec9ea8e2d03d216140e18ed702ea3b7434080e907560adc4df869f25ce37cc7b8847fa7be347215bc1c31dae00ec9ea8e2d03d20eac15b8ecd035e066423f8eb31be620cc41a85a50f621ea446b800123e903a676e8ed71dc200ec9ea8e2d0c0627cc128823d0d3e4d7c97380e91a39070e01d93d51c5a07a42c2860309f63b740e183ab079a3b343eb814b1dc61ebc40b8772838713ec76e803b27aa38b424f86951dc6168c0e1935f0106347402e8fcd1be5070e01d93d51c5a066411e8df3016e3f340e144fb8d3a591a26cc03b26050ade1fe88ec84a312148184175a5263b341fe848b11d900b6047802d008a39ac1068175033f05e47bf417598763b8479b8edd041a01149ea80b71c5a02543018d1d02ea067c6f9822b0c46214c766419f841a011405b8013031e05542ab817282eb02240c780e9a67a37ca016c08f02ca39ac6db8c3b1dc22e7401681e303d238b404b80e902f259240be81871be63acc2d7819f262a21740b8829f217d03a67708db7005a07a4716809703c63dd47718585187603a41d581751dae4f5402180471ace3b341288edd2a9e1dca128c69d048505d60f48e2d03c611ac9d280971eea400c30b918f283903a6770858501d23b5c9ea849f0086011c34e8d671d9a3b7415b83b32a9d03a604b8f7501d23b3402391bb072103a65048ee31dc219f423583fd136a2b8c34f93d509b2010c6b3402d9b6e161461d8b9d005a3b5c0ba881101d21e9c3d7962d008e1ee440a88171dba4f54716825107560ef43b98ee30d2a41f424d8d1d089e153c9728df31d8e16d40908f4b0a4e0feea5d866e84a3180c76b913d093e126477286790d2a10ec771852f0e92168c3b98f330b9e196427d82310e1647aa0bacdb718762e740bc964902fa061c34e8df31d66126c24f85af2b2605d41ce83fb09dd03a676683671dae161461d802b02961e9c3d78817056e127c1d5905b04a2002c05880430112359c26c8edd0ee63b8c83e8f751a3a03a471647738cf64b7a26cc1b1020a3aca128cecd1dae30ec2c2814b0f5e205c15b849f0756416c3d3836700564f5471691cd104e1e5c05180d101d31dcc0748250856f19e434e86951dba3b8c1d992de805b36dc61d8b9d08d600b47668047056e05e4b24817d030e58ac1e783bf1be63acc9b085af02ea3f641fdc2ad28150ade0238585187620443d7877f01b7121424793d501b618a2016cdb70b0a30ec5ce83b107fa00b447687ed02f259240be8187108237cc75995950b5e3b8c0ba8693261e05cc14f80692cea427a047c2b71d9a0fec2cb84d9011e) (ReplayFast.packedGroup 6 0xfe409c8c3b25ce069401f8df30b4a070c76b84330d02167c7be967103c638b43018fcd0c52347441f8059106e020c1d585d083874b9c6f981a50d2a058c68e81671c5a067e30181ef1f99059e0fc824082c7115ca7a4139805a39ac05b8ee100ae3b740008cbb08be015c76e81391be600b473580b71dc2000465d89871cd602dc34a802d1dc2015c76e8001197600a400283f9173a578c1ff8e2d1f021e1c3bc8f850eb655241148ecd1d8e104420d87650a4d04e60168e6b016e3b8402b8edd000232ec002818f258a261a002c0571dba02dc7358db7000a59240bf96fe800b00b473580b71dc2015c76e8001197600c40fa83f92b7a1e9c3d687b10f12185c0558e2d0116001404686751a3a036c76b80cb18764b9c02c917f026637ccaad8ec721960a4475940db8d2a196caf185b113d900060008db7041a036c9448c3a81b700046db820d07f2036c6f981391dae559c41a87e92a923d3476641398d2a090a06dc18f258a347406496c9048100060758e2d0c060fe40f480db18764b9c6f9817f25ce37cc2d280eb1c5a07a430185791f9a347402c924f08ae3b5c3408629107a20fc3d887ab106e235c2e78001006a432c6b382cd2b823aca06dc57907f24fb43d687af0fda1dfcaa486291d9a1a0420f8ed680af015c73580b702f2023e349824480af00b473580b701b637cc02b8cbb0b521a4c77081391b6e164c0d3936b02ce38b40b18c3b011e0f4c2194163805a0fe401481630f0e3e020b3c1f90c2657aa0b1c3ab1f0a414c0658ecd07963b5a09cc02d1cd602dc06d8df300ae32ec2d486931dc20fe40fa80312b7a1eb43c48617015638b40468f5b1a3a115c9bb8ed70866032c9538c3a80af16a43498ee107f23cdc6db80eb1c5a180c0f4813902f205f461d88231a3a015c04988290f7a059c0b18ecc82cf00e40cf41399e6e36dc0758e2d03d216142d48693027234742a787a71022052c61d8ecd0366058e1e996a8827303ac7168f371b6e1a4c0b18eb3027230ec0d9882282734b0c3d387b10271058e0d88244827301540998ec704520a440af40eb8c26132a06dc0b70b5239ac349802d173a066c97c8173002601a40338edb0b26419c85e8675048202d411240b79cd600b41fc8ee3016e036c42d8c3b01d63b7409c8df3030a058c65d80c51a3a4afcaec907b1d9a107422f41638b4630ec1fc842508563b5c766957f0cfe15f490b9548827339ac05b80db10b630ec107818f1e5632ec06583ad1dad03ae73580b72cd6036e05b8ee31cd600b46db80db03863b740b18df301d6347495f8e2d03ce32ec212842b02ce3b5c76687ed0cfe0ebc41c91f281d736dc0e18edd02c637cc0bf8139016e3b8c735802d07f2015c96e87b30fd2059c65d899b006242740638ed7083a3b341b3837901d61dd20b3c57f07f210942158ed71d9a00e40b341639dc6070c76e85a31b6e15fc06d80b71cd600b41fc81631c5a079c65d842508563b5c766867f00720ebc1ba87e70fda205441c92f30ba234742a0964882c736dc0b180b71cd64afc68e8209197642740cc83ad018e3b5a1d6c69b0481070e06d8db702c602dc7718e6b005a0fe434c81c31be610a471695d903ce32ec212842b1dae3b341d68c3b036609021d6c58b007205f402a83b12ac64b620e1cc0d1a3a070c71681e71976109476b80c923b630ea0e1c6990759036e6db80b7005a0fe423f8edd0afe136471680db1be605fc0e18cbb0c7b185c91592ba83870fe4212842b03863b5a06dc0b70c7a30ec771860502c639ac01683f9033202240c48eb30c8632ec4cd86170f0a1ee480481cf1a3a08c406d92f68c87017401d955a8c7b00b41fc93ed0f5a1e243f686172a9218f226ccdb708fe058c26c80b68c7b3b342158cba89b336dc76e857f1cd600b41fc8209022232ec009800b011600c405587870f563c3cb2481892ab63aca23fcdb702c602dc735802d0d3210a423f8179048111fe7168ee3011206cc0cd8c3b1be657649e292eb19761ecc21587a902963b32214ce6b016e1a646db8163075b1834842419f9f0a04e41b383790eee03ae25680d701d658f46b34163816e3b8c735802d07f2078c10a81ff0c6a32ec716899b0c0a185c3c387850f561ee40e790092bb234746068edd0afe4aec08bc179048902de735802d1dc2045c0f180b702c638b40f493aa82c7078c94481e31dc22e746db81f5075a32ea05bc11703c63b8c7708e6b005a0fe461d842902c638b40f78cbb008a3cdc76e85790cf611fc0cf80b688ff3cdc76e8f7d083e063c76b8df3076a4b220b1cc3b1dc239ac01683f90a8e37cc23f8edd0af2061405b8163197618f426c89868c7b106c22f44d99cd62e744e74163973a058a23fd5cb1cd510a66db8ee1022e07a471681f51976078c0168b9d02c64704214895282c7025c0b14429812e108c42e40b7987602dc76642378a7625e20b1c42910b9045e7718ee10c0239ac01683f902c63b742d1867b25ea20f441f87b9102a3e1426c8117187608dc6f9847f1c5a576480493cf0cba3474048843b00b2493c65d447f834a59c40fc859d0b3e3b947668fc52942359a11bc03f034a151c716900908fd045e26c8ee3005a0fe497a88410f1220fc7c28837107a1ec47358b9d2a923b3431e8df3030a559c3ad92dd1dae576411b8d1d0822106c0fc81171d8d)))) (q (q (ReplayFast.packedGroup 6 0x47b612d88d2a31b1bec8c6517f885e08242184edba2fe3b6a8f4c4ff20ad479e3289188a3bb01dc9a0487d817621f28edc48b29e1471e33d8e7ca2171be488551c389be1bf49344f319e6209728ddc073239d46dea4d80f9228e05860e98160a2ab122c8aa51a3894a4e628cdd6cb2cc121f623c865710f9463682c82c2a2ff120cb3351798c664cba8b3c0e527090a4675c82911dd13d1e33c8f46a1730b8485c4da185ca36822e7c17f0b9d0ade0bf82b68c2b177c30a513d89ca44f28a9d40922cd453e66d92628a9f05f42a747738af21dca080c101295133c637a8cf08c871bd43214b0981fe2c228a0c1e32521000e0bf80028e331c648db4f358e8a3cd289ec4db277d436e37c90da91eb07bc47a50f5a16e58522b8c56f0ae123360be88cc928325048ce50f38b7a36d2220c2e7103d10f6220843d01a5435623c8ab4a13b55746cd41f5992207d46c550839aae39d42578e8a91e3051c0a2943311e141fe0a2806f0269415e2979056a05314bc8145059894a1424ad74837a51620da818c5090e4d40ae29d96cca053543c928502789161214553422f845e3862806ccd51a1e09bc6715005835e1cba801c07522f91b263648ec49fcf329c7f38e8c8fe33de4b5244f589ea1fc27fdcba7176a100c5a14ff9987e2f342018c4a9fdb02a4b714fe7880639da7ecc17f17f93f5603a944a9f9b0dbc8aa4ec99d924dca7e1c6e513d53ee603a848d1885399e2998e669f334d8c96d83789f1b03dc282810d20524e2a7bdcb3103ce2d6a764cec90fb50b5653082d5134d3dc61708abc9ecf0b2c5364f47a96a59ea79fd0e114c93cce25296ea995b03146564f2f85b658e24c6d373131a51fa76dc61f2de93b6626b90c49dab15842b187469da3078c19b42a785520a9a765c5311e8d252e17285c500ea12344a547f18a621fc2764d055244d399e29a8ab69c57032c62a49958dca26548a24e278122216a64bc533286d2fe6119823917f1322e6458d2701963182645c0c9018a3312629cc97191603246294c97818a032c6794847908e325a6f9c0ad02324962155c5571be505d615581749c4b166410d864088db11b455c4df38ac21902236c46d08fa11bc5544db389ba13a49524daf88e212145614da185ae299a6cec0e104ad325e7678c3307663b2263acc75192d35ee01f8fbe99e31424368872699b70dac1b696c298eb33fc0638e6298e34afcb40860d028a42848449352986b11446f44c318a7604b2607c073181d2e7e2308d9d0746470a236caad08da2b0a5cdc5952b41090601e8240969f12144d34b01890e2c02587c1f519752b960ca859300d301a498749db8d5e4e22348c691181d0d2e1a58ad680d316bc976806913b502de0c580b695c7078c0ee454f83d2153a56fc4ed299d29e63b4953921411a463488e6294a70eccb03954881b7036c9684a498756127a2a7c54f0f4e2042509c05b1ecd28260a98f7f0ab247ea4fdc5090a163e5a4f9c51f1f851df628f877c93d3142caf290591491276e0338eda937f142c043499b8b263ee24c3d14f1709183e307866e930309f476a4953891a3682497c59f009a3efc11e815891af36cc0f48e2a917701d44da485b9f1a4bd2423c8471d960ed4618485381221732423c3af076230d2420c481090a26e2416c82d1db11fae3f58ed08b9f16942bf85cf24924aea41ccf3d2d4520de336968e905b36bc0f48e269053336c0f48cf0902b12949bc47ef873e0e8c24c47ed947a11e451f47eb9c4a07a46d647d7891611d457847c18c2211fa3ded5bb156d1e2e92191690ced1e2604685cc8eef100c2e6471da0263cbc264470bada2325a348c0c919fd19662d4902e8c871b4481b46178ac616c4af4461592821ca22fdca6723ca2b2a2a0d147026913662d8867688ff0484a40445f837216d49c14429862a1ae412f43ff87960e4a1d6c2e909a10de679382c086eb1bec17542cd89ca148c3b442419f1e01fa0e1c4dd08d1059e39490ff0dee1cf4497414b97322e3c2578b4e827316147bd8810816f0ecc476403987560e42016c1210a4d00162c785fa800339ac05b8001000a083c34785991f9d001605b8e6b00021a3c01683f9173a36dc002817927b204e461d92e71be605fc76e858d1af63f5481383ab07b60f641e9871d1dae3b3427781c30072162c1ba8e2d0fde1e2c0a58cbb02cb079c30b414b8076587a09ccdb70c0e1a3c036817d2c9218546f985a9181a0592002cdb7000202dc735802d07f2001461d81671dae070c7168139197600c40f386170f0e1eac787814b0afe3b3476e81b307a63f520e1c0011cd64afc104970482cf000405b8e6b005a0fe45ce841d084a10847668cbb02c638b40f386172456052a0b1c6070d1e07fc417943d0e82419c31d4005816e39ac00080051dae04e40658cba82731a3c02bc215048500160368db7000200b41fc841d084a3b3465d858b000a38b40f3861724564b0a002c001005a109465d8e6b257e427468e4001816e39ac01683f91dc2015c76e8579000232ec00281c302f204e461d81631dae10cc340859f1efa59c4a0981e313f638b20b1c0b71cd604e461d92e71be600140e18179005a3b8402b8edd000232ec1fc869502c6059c68e8e2d011a08ac0f792fd0f7e1e247c080331302021a0e1c005005a39ac05b8ee100ae3b740008cbb0af2) (ReplayFast.packedGroup 6 0x25a4491913f104e0b6c3af4337866e13e43ce812906d227bc45b8951094e2514438886f090e1e5442686890d0a16f43228d7f2d0240fcac248b78aba15ac31c894f116d129e4f7891f094e04a44a88945090e4d14480968311d227e4a94897093f31bdc244908926f622324a7c91f066e1ccc4a749ef8252186c4a8861f1289254605a84a0866f04a41b48337123e256445a85390d7a0b6c19783650fb641543a7936d0c3625444a24337825213fca70881d20aa27bc05a84a1126a186c19b89d38a5e274a4f7c9ef122a27de29782db065e41424f7c53509fe5384410884d104e1e5c40e9055091e129c1b4861f13a654c434285bd0c8a5a0405c80d313de0cda4e9c36906da22d435e874d0e663e7a49ac32506d20db429d80b52419129e2858509094e247c48d89351219129e28584a7127614244ad8969126b14ac810883a894f142c2848337094e421c49c44a78a12142c8018337864a0db41b5893512b201d42468f1b239e209c41080b90f2e21342348cdb290e191424f80a30d0a186c250412982520cdc48d9087123d0cde19b83210252129c1b589d312b24cfc07682db240e0d9486f88e90fba03d437d909909de041c28580751271274e0948337064227dc4e9895a93ef0cdc19089f5acaa3c6a4e9c52b09f222a616d904521e10cde2b5855d0c760cda250c53b2a2d0cde2b5801f03bb077403c8243131504a61b480110ad6157431d9329116a0564094811913a504a62b5855d0c7601e41b68337024a04a4250830d115221fa4f0c1f31b35277e34d868f1afd276619794a493af545c21884930c75274e2b5801f03ba0892111ce0b044601e24e8cd8d1b3209cc69c498b9cd638640f68e8c91671b3481d48b1a44e40d2439c3251f4a124c66d4225844a31b403c451187de407a1afc33b04960d7c3ec87e10fa2262428890f08feb0394b2b408989fa5a2ca3e407980f20b6c04488270ebf1f8c299c32f06c90226a838088889714e44358f8886c303dc8f042d385962be2123c32f1d6502260448079048e3ca44f0408980f2091c4f0832301120b6c4ec835f01ee092c3ec87dd0f96426483a90af099a27dc87180e501da0d843e983372ad23a6a123c2d3048e282a169c2d32bf22832169c0790112275a123c08913b214143638079065e0b4a044c24706c242e4044424788961d7c7bc89e08113282c1238f790ebe02241b04247941601e412389e0811303b403c82db09f20cbc299917d0d9a5ba4039828b141a022412482e901cd1d7e03c80ff116222cc25285390896278443987f514161bec284881500ca1d7c4ff80bf2966116c9b883e70da63e22439c44b13c214e425290bb0e8225e43af89fe889701e44398a0b05ba112c3fa487380f2091e16d82468ebf01e43af89e1066e0c9c4f080b900f2274c19e82ac8ebf14e425280b900f222c44e982db065e1d7c1b28a0d0fbe262c85d87930236418c9ad89f68feb283416e90eb13a5112e1238a0b0e720c9c3fa8361192e112c43947f5864e091c50586c713a2141c4fb89d3067a3b643fa49d1848e282c29c82f5066e0d547a68f290d8e0c9c39c8f2d06be49bc6d585130fb209bc9ee4247864e1ce417a8337048e283419f897f06be135c3ed87dd20aa426453e83610a1243240728f890d7a517485789d113f1091e37d8327116222cc91483610a72091c9958d96848f142429c86fb13be0ba404482471ed6303a4efc2431cad275ea9489d893a3418c4fb48af897e4cc2456cd370e9634ca288c5130a220c12294c47909fe45ec88f444180ea54bc245844088971f8cad889d286c32804456836100f213fc4ef89d70896281c4c583212cb9112e1b089df13ae3de405c84ff00f222bc45689d1068a0b6c1b187d90fbe1f843ff89850f26262422594bf21e23c6c4fe89f50a52489c8ba8a0293bf13fc03c82d113be281c502c3432126144485a90f093bf0d8403c95f9140a3d7c4e8436193be01e41b0833d13a10d8627f83610fb21f844c289891e323c6ca97854921e22adc50189f508f214444fe92a3298657dc503436186460d8296ed5a925ba37440f68d8aa5bb07940f98e46a3ef05148fb51db988e05f46ff51c78cf619f477d4e89aad63a3a742ce891cf23a0c33e8e849d13471c340867f1d11471e8e38e7a98833104621446da3b611b296dc56129660fda66bc1ed19ad4b661f78434a5ab07dc74652c983de38627a6cf4d2af14b0627482c2800715fc00151f98c42548a451c8a325e247e295ec5df276d307e37c96908eef160c3bb4beb983e09a45f5495386d20c9422b842e84a309444a98aeb09022bf295dc53901620464a515297816251128e2d4db23894a4e0728f9ba13220647cd5289869a4d723a8c6512d2d0ede1dc8751076d49a66f88bfd030e35f2933d1e51625498e36386cd16254976b7981e09ccb1a04732525991a6260c14b525197722e9c2578b5684ab09dc6ba416182c20f9c012831904aa446a927d25d1e8a1502885c50b2215013e04393df2582013a924c17b17ed490e6e68ebd030e311a8e9c48d23a548ae72a82fb1c31489e296852b156d488607690e4a2f315640a79178a42f187c98b52038d7a1fca704d42903c2382494e51fba52e3a728cbc41d232d277685089dc82c3006c0b051f580e6033a8f8cccd0e96334281ed471207a3f0a87dc65721f5)) (q (ReplayFast.packedGroup 6 0x3a0a1aece231d8207bc659426ba45a366209bc35d026e13fc2978477124a05040a384a128e2122440e80ed20aa24642848f890d7a4e7c478892b04d640e2250c35d026e11dc49280e5091313fca38881b103e261484c848923be236a244c143028e1bec1fe80ff12560b04a4e82c7067257d408544778e1204dca1886c70a5e4e440728141028e50ba221c5cf1bdd0d76af68136864b38041168f08852b4114a704289920e0ff446a4137828e0514192891d286623fc1fe88e7099e25ac19d824b0e720cbc16d8883026e4a641ae85130fb21f6c3ee87cb0fa21f1482a9099052a0c0453e90790ea6255c35e86c10d96180c29c8509098a436407280f720ea259414484cd0de65234086883102fa1ebc96143fd8e06050c0a3835501fe0b121fdc74126310db634d8224864b24744b78325068a232a192c91d065e25bc16d835b0fb21f6c4c290550e6a525c8a1896b09ae580c864895701ca0c9435e906f0a6a250c83190c5126d0dae463889a86d3046c08c821e864b580cb2b8956843f05140a093ff244601e20eec21f1a3601e2094c6f1251102262ab927280df147c922402380220514037401fa50a3dfc022822280330cd403c40118022022401181290ade15cc2ae933b0a0e1224221891f0d8e24e4172807521d6457c4b888e90a02592a008c01f004604a499d802302520da400885650aba00642788507010209442fa849f1df63bcc6218d7f25360ecc322893301d224ea00fc08907fa0c946bf801f0942186c0ee836b123e5424491436b87fa04a4011933b09be0dac09983250ede122428383fa83bb0ff409480232676137c1b58133064a1dbc244850707f6243200fc56b003e02d4212811f03b90c961b583fd004614dc192836906da15ac2ae84570f8e254a1fdc08907f651f44b882e521d50fee044881b103e261487390990b8a24fc4a5897486d7008c29b83250252475c1fe933b09c20db42b5836b0aca11a41fd813487fb0c94011853706d251d41fe856f0aba046463984c88887008c094853901120da4221881f284e4a4c2644443a8fa02221fec023064a0da41b6856b0aba14dc4eb4215865640a2044c129124e008c29c83690252509c26480e512da14bc99d8507127a0b6c03a90e4804704a4192836d042a12d4011892712362454362903b121a022442296370c8a110a044c0230252249c48d86c5096a24542b7855d0daa15ac31c90971245008e24483fd0a2e12d410a8023156e1b1427e832528e2022440d881d11c2261482a85c529162534a3788f880470ff410a851709fa14bc094832506da131c6bf963708d6151440d89850b8a008cae782150a5e13f46bf846b0a8a207c40c881d20aa5174a1d8477207623f4a3188e488ef23dca3188de804708540088023003e00644af8477207624fa2e2c3452289131e1fe8517042a0c943228667088611dc242888a888712d410a81290ade157436a832506d23be42218f011116125498f4443890a08521fec56b0aca131c33786450252157425a8639042a145c27e852f0ade1b5419283690b8a256c22189471df23c2c1fe85451e02207422b90552d3e522c48140e981d25a5a2e2c4fd28e2209c41087e3109a52ac58b969711f242f447044c782520854297851709fa35fc2358545103a41542ae84b50ad618e42b786d5098e256c9b78ab6898f13f46bf846b0a8a207482a881b130a0da4362948b1df23c2c2e2894711f2131cb50894c8b8b5a0405c8d7f08d6100caf94517896a0854094895d129213cc28b897324fe206c40e8821130a415442684c7268a5a5c4bb89050c8a5a8228bc2150252257427984b512920c941b694711036261428b9637127a573c81d451782520c94322866712ee1cd41a2875c896b0c9425a849312aa04a4ae7879c896b15ac2ae875f0c76186c1fc8215025200441b6853b016a24d48ab846b0a2e12d44ae8927101a21c4a2844b58ade04a42ae86d50aca17d47838cd1042a14bc27e85cb0a8a05e440e85d520aa1714491895b1276522c25a94f3120517161b48ef90afa078c2e285cd11da02446ea8e9103f2392a3afc1292b9e04a42b7855d0daa2544a6b4215825215bc2ae86d512da22443af879512d208544a88f0b0c4201e210ac1290f2a25b4448856f0aba1b54748875f0ad6159431d821503fe084c49a886525363c1a3cac75f0a7604a44b68891064a0da43ce8f3a8ebf04a44ac896d112215bc2ae86d5128a1d7c3ce8795064a0da477c83fd06e23c0424a89388f3b04a42b7855d0daa277c7484795825215bc2ae86d51e151d7e4a2812912da22442b7855d0daa15ac4b48639212d145e09495ce888704a42218972866f3f9c45c8ab682530c94008836b003204a419b80810ebe24e448f80750a2e52e4249887312aa25c46bf84890d1e1e5228bc75f025215bc2b9855d128a1e7428b89708f3b1d7c48f8129066e24e403a8011003202041b48735187e0dc44ac85092d06549c4744795868a04cc608475f8ebe13fca38881d0baa1e5424490a711ba5a0c284839b12351e563af89d909111d7e3af8129066e24fc24592a1104e1e5c40e905500ea004400c8081064a0da461f8c4309264c7c4a689d308063f523afc1290ade15cc2ae85178a025a04253c1332b3d0cde19283690a2d04a6094833712d2129c242848b128e24d449d44a7866e) (q (ReplayFast.packedGroup 6 0x7a3dec1e30f792bae0f18fce90df078cb02457383c621ba03cc57300f112860f184a09263078c4984ad383c652b249dc93b00f12a7e7048078927324e403c4a7da57601e253cc1e31e9929768bc807894b73d8403c4a4fa32e01e2155c1e3055520de0f18836941b078c8e84a0b83c63cca492c92500f128260f1901a83b3078c0ec4915922a01e2503d27700f1241e4838078920b241403c4a0383c65ab2088c1e3022128060f195ba93ff594403c49fdaaaa01e24fcc1e3262527c60f1953693df078c84249df83c64c524eec1e3256127660f1940091e323c403c49d783c652824e9c1e31f2926060f1954292ef078c7e3497583c658724b9c1e32c1525c60f1902492df078c99a496d83c658ba4b5d45500f125a60f195ca92cf078c7da496583c646fa4b1c1e31e41257e0f18da683b7078c0ed495da8ea01e24adc1e3238125660f1921c92af078c8ad495583c647f24a9d4fb00f12546a968078929f519403c48a5a85601e242ec1e3287920be0f192868fb3078c41747d183c64c223e5c1e325151bce4f880788ddb078c8b246cb83c63dd2320c1e3250918ee0f192568c6f078c9aa463583c6487a319c1e31e2916e60f185b88c5f078c7be401d803a01e2316c1e316d5144e0f18f56898b18bc03c4219843201e210dc21b00f1083e1078078829b053403c415983c60562109c21300f1082e1058078842f085c03c4203840601e2106c20d00f108461088078816b02d403c40b1816201e2103c20700f1081610280788403080403c41f983f201e20ffc1ff00f107f60fe807883ab075403c41fb83f601e20ebc1d700f102b6056807882a7078c0a9415583c6055211fc1e3047d0d6e3168078847b08f403c43358c6a01e2182c1e30c81089e11380788443088403c43018c6e01e20a7c14f00f10afe3198078843b087403c424383c618ea0e9c1e310b907260e98078822b22e47c4411381ee4dd2003cad3000e0cbc000400795a6044c03c8335000d044e5698331022a078c527824303920afc58d83451cde0c1c1a7929114d20b1c08942bf95a6045452790bd14d20d041a98e6e83932b4c1988000822b001c5694113963641845694007953e0c8c16d8a4f067a0d6c3ed85d507362c4429c84a50fb226144b2896312ce001c53480ff022613c426685030a0a450c5758b19163651a48c586fb102a0d5444195d70269044e4b38963149e2a7c0038a6901fe0c8c16d833d06b61f6c2ea839b162214e439c87dd2132206482a87d9130a1ffc3e88113215a450c58c8b1b0df6142440a8355026a0afcaeb82490d720c14a078513114a1312089c6e109ae134c862810b15d603949d490631616513c57e40078e720c8c16d833d06b61f7484c87db20aa1f643e887cb049641d494c8301099a1bcc3768513022604540e490ab20be1b2c003494d9cfe354c1438d9292971cd41979048929311c49ae84d32295251e47e872c928b2da45b681e516b524fe74181ed1c21007e504801e927b184c0fa444b8df622dc16140118022112a49dc011252d24e600891f6926f00449274935802249f2499c01113b924ae008907e924f00447cc4925802237ca491c011173d247e0088a7892370044941437980220de248cc0112c0115060088540922b004488d490d80224332483c01114b924160088a5a92070044ad149018022365a47ec01120d523e6008947691ef004483b471980221c62478c011272d23a6008917691cf00448e448e58022451a470c0112115237e0088e9291bb0044ad648db8022572246ac0112b1519a600886689197004484a48c7802252f2207c011081d22e60089370916f0044793475580221d5244fc0112371226e00891a090d7004443548918022410a445c0112141220e008908c90ff00446bc43e780220f9a2bac0111ea107d60088574804b004401241e990fe53a40f481f490e70ccca73486f8abe5242434c8691b92079471f486983e607b46c24189a48621a40c4818b185921a68698da890cb0a0c7624043852e0584021812f007a13b4270872b1e3a21266598d17018a30b20b0c84924b20a5c4698f110e86037c0798f9f02c204648e08224909300440b0925911a62124112830f236d211642289811b59211613a82791b8920c66218cad1a21203616f963482c3004409b9259052e234c06f8f110e8603cc29c880d1f3e138493885690ac6156c27584e70f42467c32093c71062212410e830f1bd20584434849500b61a2c1f2483183fe04c418d480d8022139c0308f6300491f1e99886d10a7204dc79983352ad23e0c37d80fb0e5e5b1400884a52422296a3cec01109de580409780a08f2b1654a9a475f85c20b6c4d8475d91da3be23a9cd9b1cc209f4748471796de43e45a546d582365562360ce4b1a9a12bc71b45f59baa079c66845cb999637340f38e408b8b16d48d34181a4d2227c0c092488ae70044b2193968adf15bc0f297008adf36dc0f58c788ad715ac6db8c7903ee37422b5c56b161e3b822b5c1f303e23332244c56b1c2e12242578d488ad707bc38b45658aca381c1328d488acb561c0f78265192515768748e5104ca145a2a2c56927ca4ca436e4517ab0e352a267c5092652528c1e08814896b131c25a847108f22bf2263c47b090e123c57844b59616121457944a1a1ea4092244ce0d191111de6f38e7520f6) (ReplayFast.packedGroup 6 0x529c1104e4f92ae01e24b8c97100f10876911821c9c9b0a8c9004de7828e1acc0fa4877826e21da16bc2d71f191f0609087c0924b02c4492471da6521c72491c92312352456a4d8914844f3ac41134dc99bd245aa5baca1901762a1a588cb110ced2db65b48b6d03da2dd26aac4d909dd354612782ee814302bc0504d0380d6009258cc7b52c522c62600c0b5066a10ca5f7c3af076a30040f28bee99fb1abc36b4ca5862a5bc25adcb5b16da07cc5ba4baf96c62d943a58b60849b148c290824d175e2e4a64acc3b189e1d2c6254c25992a33f40638e58981701640114be393b2310c6a78bd4969702c40a68226918f231c73d49d9994a340a463c1f31b25188e1f68631118d146628c8ed68acb2764102455d83660912250c09500c600920e2c63512b2259cb13803f0aca2d2c2ae952b038a1c240bc8d570c4621bc33c85ef07f22f8a0e2c63512ce589c2b28b4b0aba59cca9581c504ca128438481791ca23934311886f0cf217bc1fc8a531c9d1286250855dac1a2d2a250c55d0b3a555c2b28959007e59cca958c250d621284293455d96961c240e2896702f2256401f96270c6a167428e8dc912ee1574311886f0bde35441328c0b04ca0fe433c8e4f14a639326a8c96712b200fc5a586352c4e157431185ef0a3a25dc43783f90cf21c240bc8be39aaa2f8c5298d508abb14742ce86352c4e37242b281c5058e27c42ae4b73859629a22aec95b0ab92d2e0e28f1d2712071416396d91da115962b28b1f92b2002c79045658c3607144f886350aca18d43599627102525ee654826518d507164ac800b2c4e18d42ce854515c618d4b1388130d660712409d52b26524e2223bc0a908ed1d6e58f8526849b2eb429341c796e6149a0e2c97b13e207145a592c912f6589c4f881c51c1a0d9c09f89671e4e06ac0c88959007e009c31a85171c2630646f38e8301b202441d980550b4a15f473a877b2a9a09343ad81c710253c9e4ac800b13e225ec8748f21ac4e18d42ce854515c53c5635495cd0d4125ee09189770d62589c4bd859d0c6a37244ac800b02223c5418f8ed09e2b3b441a782ef228125ee85b812312ee1ac443789790ad2158c31a96270c46259c2f78ed108421a9cafc86768c47188c31f8a0912f6546a250c53b094139d64b3817912b200fcb1389f1038a306473a8de71d060154865857d0766553249ec5a91279188e9f28956838b256401f8bc10c6a319c013800b12ce589c64d83671942160c78a85690d561acc649813f04ca036464a81ab0322327c63d862300aa16945718c830c0607148944f1592ee14e4a954ed98352588a311cf8b2c4e2f043118c9a86bf0c8c1af475f85be1d7a754c95b08693a6e0ad95b49d274d0c75a4e5b91f21a82704c2291ffd1f1e30890fe845f19d4aa942139cb619ec72f4207845e342a03cc0791c12081c15f8137003239b409a812311ee38243e687c7040e0cd41ad821311aa4d1c293809d24b611443534e6d81fe3672715c1232bad235635c8746843336e47158eea80f3382403c8207060e56241ad8ffd0d7239b419a8137057e158c46a812326d101e61038e0900f2086436a4e6d843238241838357053a081c03c86d48f8f081c09b8e6d11e2382410c82130f8d39fe17585ef05dd1f1e359811b0f8d39b61038e09057e08642b185dd0bb21b5c00c940f05e65562729c0ff069e0b12715cdf50b9e32f23d5c137120e1eaa70bc72309761b62704c11b1c11382e63780c719b1110e2218c6b1ade173c6a3444384de32a42218ea29c13084c10c8dc49ab304bca354347868e0d345484d4f818e2f02652c0c91949340e7158d0293a352ec24c454d93a215346a782711ab115361378e52898304d427795d727d2220c2d9891a840f0864103811b04263712103c11b0432084c103926d0f8d081e1098219040e153408d80191c120ba4151829f053a1f340918e190f8e39bc6f585950f2a1c8c1148fa909823dac4c88c1c9c131f3412b82590d724f1c29d89792d3243fc1ab96ca9be737346b782871e0d37b66c58d4d050e392a3e3cd9b1ab60a1c74847538f9a2e0c5af8271177115362a6821902361f1c998454d843215343a947ab8d5e49aa3a9c21904261b643a9454d8a72046caac933127923e820b2c03102c9073e0198f871f89059604881650f0e1e143d587b91e1e15340e74421884241026e4c6b318e501e615f81372a6a1acc7d0850900f13716b698d5a82cf04dc445876902ce46526d6c11b06d5357638182c486d70dac6d18d5d1d511f1eaac8b9b2a6a14243e34dab9de236e41438d689b4f371c6b6826f1d4136666e38f01050e35b26aec2871ab9365e2428487000d363611486229b0b38741378d4c9aff38741388e4a91c30a744704d798db2498c7624d53807e5a1c0ac4d398a12512268dcfa70b2e0c12688c4ff0529336e333964a995b589c21b40e381c600921c4c0f10711329668180c51939325e2c9896912ca088a644c599048531b64828436982339b46f382291c25303e2cc8aea973f1a246f6854896d7385c74581ef19492d2e7038e5103de324a244c48921052c6e47e8814963319042194b178d321ca2588c5dd28412c3e2be83af0b465332585cca918d609cc6684afd9ab639541398e9095e738dc65f81e71b7d2bc6825940483c72aec9c78ad883bf078c0ef401f83c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9cc725499f8a722b4a4cdc0ed2211261e163880d0ebe03fcab2496f9ba639240f38cce8fe304d43f88e6c91eb20d43f480a92a91227e2ad93a6910b2a248f28a56827b068c09e482b836640123bbcc691f161cba3adce830c26181c0ee461980ea267a2a3c0b5086d0dce19796e084cf016401241838c261a820a5c267041a5884133811f02961294133820d1e6e011405181830eb604fc7cb81410a421394273851b09b604641b9861903da2da42a380972a02335c21780b9026611ac06882c30f261cbc41091110a922e346d08b128c33099c08c81830eb62e24592810516a90dce3ad898684cf04fc2528f970306052c25285210a3610dc7fd8ab683a32ed42018ba68307074428d818327f907463ad9367216e2e345ab827f1771052e0a581d1216e129409f8f9724a109365ab8b8d020a2ca20e8c14b030720bc107414b894a12ac9f78183049a129409f8f9704ce08340e88965029615640f684cb16d1099e8da8183849a060c3ad84a5027e3e5c25484ab09ca139c105811f2b7e460c12d8b69058607bc0c78b3b1656259c2578b40849b060c252813f1f2e2214b39927483a327c41064183976a129409f8f9710561d6c0c1818f0a8e2da41268b2306e652645d981d1171e2df41308b8683a3063ca4c854716d21d6c019840303a22e141338b7a86e7151c5b4818f236a093610589d72cee07bc5b641838c32046c0c1882b06e648dc5d981f9094a04fc7cb875b16d21ddc0488dc3175e23d40148cf503a2093491c8b84849b00a428d81f916d204fc1d983b103a209345c88b97034e1a744cd43738c321d6c415889f12de18d45d981f704cf099c5cc41838c32148428d84a5027e3e5c4158437034a275c3ad95c3034a26dca4c84a5027e3e5c0fc8b690eee0dcc1b8818303a22eca0c1d499094a04fc7cb8c69030507460488f810f0a1ee40e882fb0e962e024dbd499094a04fc7cb8cf48c33146c41586191056148428d84a5027e3e5c21b89b7041646d24dbc75b09ca139c1608969136e03b45a649b7859626dc07684a5027e3e5c5a88b531642100c1d98a6e936f03b4595496f966a07dc5c2489f96f607dc599482b8282148c022882b2832047c18e83190a8e025c0998cd6905704644158b69041a0114252813f1f2e227c4ac9274913f083408f81ed113d20ae10680450282151c04b882b0c6e15644b78cd6913f083402284a5027e3e5c4ac814a8eb71d6c10681a3047d1d6e0d184a5027e3e5c5938b37041659dcae189d713a62cfc44f8b610a46148425484ab09c61394273851b09b62cec5b6875b167a56fc183825b053e2da459c8d8d165d227e252813f1f2e12a42558ba3113e2c9493a8bad04b60a7c1d98b63030a26da5b0cb370346082c7f2800b2b2e15640f78ae316d12cfe4eb84a909560974834889f16da07bc5b44b37894a12ac9f791b4964f19041074b23967e2e540f78b36827f04fc591962704162de2591c13f2c4e04fc02684a51f2212ac07986f2938302d421a48f596462c9a3bbc8f5171e1ddc59b48f58e962e9447a8b408307139426d872d171e2e645c28b93166e2d84201870d0306270259fc1ed03d62cfa47ac033080623d48294dd9815a00926e1cbb3080633d65d2874b171d2ece59b874b16812dfe29184a909560c6c18e834f04b52db65958b4104e62cca44fcb55176609cc5bf413f827e2de2442c4a509564fba09fc4a509564fbc27184db027e0f8c1ef869d034e09123bbc0910eed04fe09f851b0c33570c096413f89c6136c09f8f37041a58841f1413fa416011409f81410a46148425484e309b622141f183df2ae217c42c9889f032a25941018619247602b466b4885827e136c63488850282011425584e5015a00949f3966905e61d7c5c64885aa02047c5b6413f828212ac26d813f110a0114b1489650b264f9c67a4885827e1484271851b09b610dc0c6803f07c625a45bc413f8a42146c05a843700f21bcc02488850de504f60d3872e827704ec09e813f1bb130165af852691a736a46ea870d1b990a5e14b80df11a52fc65f881e51809360e39284ef0542367267cc3111fe933d6057802499e733e467a867f19e532ae75681ef195532b64ad8d5f1959340e2ac896499bf284c03f495f92be149a66bc4e709c612ac681482999be20a40f98cd68fd71fac6e181ed03e6360a6e1ce3b03ca370a66bccd719bd390ea7e802482ab1664024815496bb390c76f81e51b9d277e5ca8b3f03e22d72434c56b13be4b72416c86910590db61b6821c9eeb18342cc8304995f07b46574f6383da33320edc95b03b6149a0a9cfe502a600347fb4f4d9e9a36426afc1110016357a7b0ce6b25aa329a7abc9d30c821a827a8c69d0d2e089a294c6570a5111be23791169e9b262c90594f88cc3062c5af4623a21e19843114f3385a242d2790c6fd1e223c825b6c94524162db26d9c53910d5248e8a885250cce576c2308db312453cb63398ef69e5357ec1b147d395261f4c54e47c78e7e1f1a587c67f161d05960f381649aa73b646a9463d83ce18f253ec0b514f9112eaf0844a928f04dc4a345458ab21512793c52125b5297611e8a5c88eb11d48ee4f218dee470a38ec5390e393ac6ab7821c9d074a740ee434786820d1a6a7c0c91a9d0d8627c836092030ff44804ca58d723292250c143094124f60a2893c9ceb) (ReplayFast.packedGroup 6 0x173c10581fb0422229444e911303a2185c22184ef0f9a046c2fc444389c611646cf41d1a2263b4403c867901fe1a7c0e884ef2b5e43bc2a38e2b0885074603c9557176a2ec45af8b4316d22edc2cd803103a2389a452ced1075205442e78211041601e433c872101fe1bec09b8709094a14e440a8f6b20b21ddc34f854708865b3c59f95d6888703fc09a811b053a110c63c80c519c5173e03c872101fe1bec09b86a10b9e14e440a87778b6621aa2e7c72100f21a8435486fb113a185c08f85cf28d619dc24a80868b9f03fc09992c525a20b14452953482a30ea439086fb0e12173c4bf96770eee2ecc2ce95570df603fc27781510246575ca354b579d1a19ec747497f823609146e2461981fe56ba2fccb8316be09bc5ab45cf858e03fc14786b3053a1f3428b829f1f0600349da800d27be047c190803700f2173c88195748b9f11dc2a396e11376186439d833f12fe36e46fa8eeb0dde15fcae34547979a31345fe8bf7188e312c33d85ce875303fc37d872702363b4403c8b61187204d408f8c550f9a360c90883a90a8e10cc63385f904a2164c6cc4c6780f210cc88184b51b32082c7404c5581fe04d437d959d058930e614e836b04162bf25b0ced102362d8414e86fb0e4e17b4099811f010e51ac105836a96c31bec7bb80ff026a4c3407f86fb0e4e17b409a8f771da201e408d8d39058e0c843e68d8308ee0ea403286a51b2a082c4ae8dab1b322d841a54c27853a0daa610c049241130466b88d730cf635ba603ce63269639a22b6c55f0ada18e45a84bfba88e557c1b141838306088a5fac01b03a52fb6306824297d33b141428d6297cf069cb044be19b76310a5e0cce31b8e03245fb4bb38a3e1ac496742199d3608620bfcb2117f62ecc137817f1add2ece5fd826f1a8a062c5f04baf82364cc25d6cdf316423784143818b17c92e966be82871c092e8e0628d2892bf531c28f86f72656239c818447788ee13ba316c62d12bd2e6604b81d8972f2d6c0ec4b9583ee2f025c9ce0f03da398a49fcb91127e07b43408e0e972339947314b8f98aa33bc0f58cfe82b32b8c2ac8158971b14ec8bf4b898da2595a5c3c0ed15552e1601f818c97031424a9247c983c219d43e44b7d80521f525bdc53b0c7d2d363e68b4c96db1ed4a4c93b5102600249eb4b6b84563ffa42dc03110b52d86242902726222ada59fc0ff2aea04cc53a82c4965703bcb2b4a019b5e2ae24e9cb3f152114a605d8528921b1e8468d4647826e3e9c32085990c8d23666618cc10cf63312367c4ff2a3d1b0e1cd8ab68c972a349148acc802314242d9801086bf13fc1af4647a65a07d222cc4590ced0d2eb3e8a3106962a2a085ca8d21c22b6a038c90d13a63c7c40f909910362614279848f209a2c9403a836101da1b0c367807114ae29b452f88d92292042c39d836f09ae1d641f095850c8e192c1fc91b093a72a2479f8ad0921b0c846884909931e08f451947bd82361ef238bc12b015a1c5a3ded5592662163c7d04717816a40b22c3c53b1219151e2c88fd6875301949098455075112261aa8488813302647b28220839f02440e742b18562367228bcf791e61122607f8d5c88ef3eac09a42738a76151a0e7c403039d09ae29c8b8a830b12948d190ba806f00dc13596ef02a7047c84e40379da25bbc135811f023607140919627099200dc1868153038a589c2648cad0f7a1c5c42e41539da25bbc135811f023607140919627099200dc1848e8b1aae09cc72840379da2589c0e2814916d628040a98517006e58c413f83071cba3b644848c191822253423b4153ac4e38340e28b6b091207bc4128d490fce09cc13f87b11c0e43a476c890917fe375c0c289d302a638441479624830b3b645ff96271c1a161c0bc81ab1c221b1c0c24a01838a2dacb1384891942320c6338c9b140209cc13f8c9321d20c1c76c890919322f0463d822920f6327c4a6c1ab13a5242614f819102a509aeb77826b024615366448b791f4d09ae31f96ef1da2047c08d812316562db41358b611406165c2a6830b084225e48ac894d121231bc70580cb10be2f9a484c28712112db6b778ed1023e048c595811b06121532595c63f16da165450149d7a1ea393a2e9c527180a0a1c5ab41858766169447a85d2806f39146c380371a9606144eb8e2916f609e459541859c8a00dc08d8d4a806f589c71a827f04e6388470d8ed9180e2dec4e981531c7e0a3c14f80371bba1f9c2d281850f624b8a5bdc1a31c252db62909557216e538a5b1d5830a8e53ac1f88fe896c33dec5b44b5d8c121d1a5aac1370da21b4c58d83a703e92d4e5a98bed17ea09b45f44b5396a6309c1418c2096a709a41388c3896a305040a281dc969f51642934b4d994a149a5a0c5f51c95231e4638e62967f0ca427f902928e21af440f9657213259b259ed64303e92cee79e876b0c0e222a4ddc0731375235e5ae88d703da07cc6c449b982423e9c7fa847e936b26e424289b49673332c63c817f19012cde6e381f1198d0bb61768b35852e47b2599cb9d16be07cc5da4b2f883e011c9ea4b2b96562cbc71081f719092cbe0f58cae965732ac70f465d8b4611e424590910cb9235e46b8b5c964f07c45a1497592ea3fc2592c52b24412c8e813931a964337346be818517ed2b4e28483758e4e0dd43944a6f969e26b24dbce1d1a9a)) (q (ReplayFast.packedGroup 6 0x1324b13836b061624340bdc11f03d1021608f8539094a039400c800503f600dc0428b89265225dc01981e90d362434185949304e2369c13780cb17ed021600c8539000a07ec042899f12ee29e40e293cb13b6063c0d186b109c20b0418f8f1d02662122042c019006e00140fd803303d249b4935869b29261ac4137831f02662f02041c5270ba62ee2040d69f224a5a8201ac00517ee2f941438c4e800b047c00280352b86329a01ac005006a32cc0fd8c7904fa09ec1318cd118d632a406f8f83010207a400c4081a1ea165404189d6806b047c01a4071807602541334035823600140388035007e31a476c83091f16156c58582f306ea00649658084806b001408d8c6b03f631e4138828719a21acc019803512ea07a201ac005023609c46358c79050e334401a807100661acc7fe8cbd18f207ec64882eb1fde0a3c14f8ccb19022ce42d2913904524b82019c1fb006501c60fd81af035200ceab08628800b07ec051803300f210e411082d9035e05ec0028219010201c41794219835e0864b0c42d988722ebc0bd803301031acc08d80191f0655a400a800d00fe02048d686d90a0e4e9a0bdc1fb014600cc03c8439044200140bd81af0b9e0bca0bdc4390da9023e0fd8b40810749b41d49534806710e40fd80a303d2558411f81af006643d42ca89411bce2eba019c0a3087207ecab0823f033206bc0f480330d1e25bc34d8679000a172c58b84c103ce17d43028d7d11a6371c2bd822d0cba2942019c43903f6028c0f49561047e06bc4eb86d4800b10e405181fb000a55840d9823e800b10e405181fb00f208840d9808f03f6028c03c8439044206cc27d8059000a01041e98082800b07ec051807908720884329869d0cf213ec02c8c0d03662c0c0198e471b1639246ef8e3d1c6e160c30095952ae620fc0bd8f851c46414c41295c1075612b46f686db000900ce03c80a3160610cc0fd8137064219940198993145628fc3f682d92622122c55b8a39255222e4809403380f21c5c19280910c0600ca38bcef7045a37da019c58300663ec2332cefd1dfe3bcc6fd822d10a9194e0fd80a300f210e42ae822089f707ec0518079087208840d982450d3a194c8c3866503f633ec6718d291a6a33b40488585080213ec9e7466583f6028c03c8439044206cc122869d018e046c6cc8fef255d194e03c8d33018e3bf2314c079044113060fd8d8b1afe392c6f680df04fa388cb1e96191c9a40c221cc4c1007e4ed463484390b9f26fc1ba44398982570c21c85478ebe3982260d5c303f63864ae180a3032605e401f861900f231a42e78e871bd63a342d28603098215e40cf85471a1618a43bf9591045204cc7374619831a0a622e7c6790326570c6f58c691d0e1694048817900f23a342218579033e1a046858e8108ae48ec24e83f907560f342e68e768a8f0fe420092b91d01130673b81ef0c06160c7d9445f9df209fc6b5443983520bca184c1a91af50a660fd8e8d2592329a0fdc299003207ea100c6fb087107ee14c820103f6046c0918dc50f9a0c2222ccc272ab1110e5ab8e86861b4d64ac4876a86133f8c5a6925d0a4e1cf400e42999da20a6458f895b1da20c341848f9f113a2b8c90d85f9024621721d4c1370c86142459e435f8f8604d21a4c53b19590a6608d829906122bf40a581232b890d1e35486a513fa24f214cc3091b590546309893280e3084413881fb26620dac38d87210e4617e400c815105d608f40d78197068e4cc417581af047a0dac39086bd058e0064190945b00e20744a63873323d22a2c518905d14cd074619083650fc226245118f1b053101c600c8099069601c40e843478246047c00c8357026204cc27783470b6644bc3b2949e868f1c2403c8547018a33ec6768d35278a338a0a8c2e90c3212240a84271995231e41378c6a84d713a447e859b1a7d086601e807f010e090402d94030dee0262085c2ef0a72042c37b932b0a121c9c00c8cf104b204dc252826b040208643e381f5023604c4099932922662d548858e43072109ae29c86f7265633c403c81371cea06ec135850111363e4a135c1bb0dee1424252876f0262279210cc20b035606a40a7810b026e006429c84a528d60bbc3e385090dee257c09784c082170bbc04cc01901320d5c00c85090215026600c85090132042e37d83ad02a21cba04cc0190a7214246788079026e09641358eed1dd63a7404c86790d023ba4737820b042236e4749945b04e20bac07780f11de206bc25f8b62813300641908099000e2dcc534810b15ee0d7c552409984d614243848099047a082c108821884d70064678825904d6074404c823d04160bac5d7426b864209ac4fa865284d709ac53696dd14ad09ae1a3826b07520d2450c43a993a62b5a135c3210ca60b2468841d194d2042c1a1833b1549026603c8cf101321a8400c8539094a09ac0e892cf1cea02d405686111e2a1d1c7cf41d180f21a8404c813719e21b4c2528539003209ac284965b0752085c3bb886b0c22307c58d81d11ab10ea629c850900f2281c25281371cea117c09280ad0e36004448c409980f21a8435480190a72142467884a5026e1c9c569861111f21d1c0a78de51f3e0264ae6426bade22e2a0e8c23d003214e403c84a5026e06a443586110cca1d1c38b826b1ce905460a883a90e4203fc37d87091da2) (q (ReplayFast.packedGroup 6 0x2db200cc3b31c8100460928079006a00bc00281fb006608440088e4b189e3754668836b1e16020c702854f02fa382469b81331b5500460198035002217e400c802b011e35f2015c019006600442fc80350056023e0cb8f4f0e460bca015cdef04de351a00cc12500660844008827100f2056c015808f28b604cc806809900322dac4364099800a03145fb408f80f200140fd808f1b162fdc6e88da30452015417f82930399023e00c8e0910d900ae0088035000a05e47ee817e803307ec6c24011824a00cc1088079006a006400281fb290a55a414f82a30056362c63c8bf71ba236e46be8029002208a42cd87d5080636fa015c035003255a4151829f290a0494019821100f200140fd802b18122f346258c3d17fa004401882290b363fe43ea402b83f600d400c9569053e35dc7c180d705460a3ca4281250066084403c802b1bbe380464085850022163c2cd8dff1bee062c201863c80231acc80a9485026e3e8436e872101322054008959e805700ac092821100f207ec02a817d011e391c6668eed012208a40af87b30f76154c3ba408f82fa01540158125042200d42c288112b8e1eb42a885a50ef63fbc0fd8e410122332a019c11f006500d600c8ed1023e01e401a800503f6023c01980e11a9a2f946a18d7118d6061c2c28fff0c7a032c06283f9255e335483e81331ae608c46b440e1806a023c002827b020a2fda047c0350416023c0178035024605ec7dd8593041600647d095352ad23e0c38f85392cf203840ca82c3000a04cca35417b84163a42091c20b1d220064091967327965904ab441238416023e6ad82651ca900d60178ec5024a00d41058e60806b047c65980791d82001461681fb1c4600649988da92ad23e0c2c2801b001a00cc06580c5255e345c0998eb5006a062431e8fff07f208c483e8ec2806b1ef4606844a805f0064768802f023655041058d5b04fe3982017c125006a082c35e811b011e00bc14f8afc805f023c08d8125006a082c10b80790d7a00140fd812318122f945e68bfd1896073c01787d507f23fe49d98f908247023c08d8125006a082c10b80790d7a07ec09181790f6a071470c8ca71d1a3f9c0e78b7c8247023c091811b024a00d410b86bd003207ec0bd92090356003493c804d038a07444db86c1053a2bd418689a11356272419f8e2e83a30154047828f0246046c09280350416085c03c86bd0032073c0af87b30f6e1eec3f481d116862c2c6358ccd197e0a8414e8af504ba160430183671f8a1aacb3183f92912333a0e8c09125fa3a320e7c22915fa0a7473741c580f207ec6ef8e011a8e32040e78df682f7082c10b8deb051e1af40e2817b053a2bf20e2c1fb1c3105ee03c812b0f661eec0a9cca71d1a39bc048822925f904aeb128e86811f046c09280350416085c35e800505d605340d5819102162bf41058019000a1f3412b82590d72307410581fb1c32082c10b8ca70236023c091820b00f200a40a9812b1d19054e105821700f21af47c8833682570fe44bc87d5045655d4685408f841637aa01ac6bd0236047c1b58033006a020e0cb8fd2806b1af40928079023e00cc08d836b03f637b401a80190ea60014047812b010636ac0a9828f05420a8c0bd8bad02fa31e46e880290faa0fe420184011b7e36647ae869d093d05ee02a815f0f661ea43dd817b0b124b0a0bdcc7925fe37420a9c2c700320bac12b8d9d04b208f435b96cb03a20bbcaf394428107047c019811b06d6048c00c875308b23ff415882eb0ac61adc35c823d01060d5c3b4969920560bbc22795e704a23662095c1fb0d7a046c6f68229045636ac0998cd5050e338a092c0191da1023e5d28d46810b0eac86840378f4252ba00cc11b006e00640fd8d4d010a350c0f38124810b021401b8019000a07ec08d8d4d17ca023c092c11f18d5023e0a581ef1ae2032c2cc8d6d0d362dec501408580320214047812526ce0a62047c0371ab5021601b8033024a356a01bc019026e021401b889d011e07140a980332a3616544b8812b0832158c465408f810a00dc36c870901ca00640fd823f02f2023c4f896272ce654ac4b481a302f607a4110867904c6294c1d983f90a9621bc41a835d0fd209944bd954b1d49098e0028c2d04ca30a2110d6ef003107a675b82651d3d05ee75e82651d45023e00c823f02f2021401b889d01ca07ec04787952a3642dc4b8895712da1ac41fc84210f421a647fa8da715e631942e58b0f12dd023e00c81fb02f500de1318221023e021400c8005064208fc0bc80372c4e25a40d18be7031e444478e8ec5185a32cc75b8d791d7a37c4ae895030afa23d42d282950ba100de1108019047e05e413181e9023e03940fd836b006a55646f6808f060e4c140cb82ef1b5637cc5d287090af6015411495dd0cf200da131c22103d2047c0728019122e0d3c07f8123006e08fc34d8263006a023c6cc80cb050e31e2131c14b0346191a110c1e9023e039400c81fb16f2558457e86190b320c2c004800b02463e9c1828979112607a400c80e5023e2bf418581fb16f255842cc8619001a048c7d38305084225e401b8137060e2cec320825b0ac64e6c00c81fb2ac225342f782199e3a39820f4c11f00320a640fd81e92c4e039417a80370cf208fc0d188e304fe117c7258f0b10c63342042c0e5003207ec2528539010a) (ReplayFast.packedGroup 6 0x121486a416780561bdc09b88df0e5e0bac253823c8067203417582668057059c19781df0066142401586cd04c61c8c16d826680570cbc52395f9153a0cf4128835500560ab20efc4dd03bd00ce26e803303bf454433385252b3e04cc234403383be531c19c95f902ce14243d98033065a2432019c50902ce57e40ef9007298e0ce41568725005700cc05d802a8f67489c197954483bf059c28484f103be489c19788a883bf1cfc399851f2bf2059c28484f109b6243419681df049608fca6e90570c361af45f3822883bf077c467862c8e4b14acaa24167abf2059c253c333000111b65c38aab15062024556416782ce11b429d80b50f6511b609b81671246142c236872482cf04dc46d850b0a121374483889d0e46059c48a86952b3e43fc30c84a713a1059e15f868d02cd241e09b88db0a161bdc4838915057e0cd4a0a88f711061494099811e922b142c3508c230eb627ec13980b51fc6088a483c50b0d3608f4b7080870fc11c962848725120e1c8c3ca826f2a0a3ae2483c50904de3c0436689068e4b142c48a8c230bde1c9436049158a1608f4b7080871885243626d853b016a0cd43d988cf24ba088c1128695125e1df487f490786522a220c1c35b030523d6483818311f9238e4cc95ed132d235e19795b2887f15443e1843f0fa90546b50835302a21812467d21b0259231e7ad8224900f201c91248a5838a224e10589e11d19132e08d85268847256c03c88130996108c7e4486f828a0742436c1eb1c2921ae6668d33018a312a434c0971a062b8a431c741167500160028c06908f0014423450f800a143a430c005127d21560028b90909300145cb436d800a0db2422c005172521060028b8e830700140c1456d800a15b2123c005048d20fe0029300906b00145a8482d800a2cd214bc005052d20a60028b528eb700143ad4825800a2d6a409c005166520460028c868fdb00145bf47eb800a2d3a28cc0050a310bb600282ec8fd300147a847e5800a2d2a3f0c00519291f5600288d68d23001434847c7800a20b23e1c0050fd51ef60028c968f77001443047b7800a231a3d9c00512a5007e002801e87f700141fd4161800a0582021c005008515be002856e8f5b0014422421f800a087a156c00505591ea60028a9e8f0f001499c4785800a4fe23bfc00514b91dee0028a5a8ef300145274775800a31d2385c0050e151da60028c308ea7001448a4717800a5a52379c00529f11b6e00289fe8dab00146c746c1800a34f2355c0051d61199600293368cbb00144674223800a088a329c005235d191e002928e8c530014b194619800a25aa302c0052bbd180e0028ed28beb0014ac045d3800a3a62113c005044d173e00289548b970014a1c4585800a4e822c0c00529a115ee002949a8aeb001498c456b800a4e022a9c0052321154600288288a9f00148594513800a32da27dc0051d05130600289e68933001484f421d800a087222fc005217d11660028f6c889700147b74439800a15d2201c0051d9910060028d18875300147344391800a30da1b3c00519710d760028ee2867f00147574225800a08920eec00503b90cde0028d64864b00146b34321800a2e72096c00502590c6e002831a8633001418c431f800a30ba18ec0051cc50c5e0028cb4861b00145e2430b800a30ca183c00518b10bfe002831c85b3001418b42c1800a376a158c0051c590a860028e1e853300145eb4295800a395a13fc0051d5509f60028cfe84e3001465d426f800a3b5a135c0051db9099e0028eb284cb001461d4263800a3b9212cc0051a3909460028ec6849700147a64229800a21a2110cf1901521f9210bcb951831084673d80051cc607dc64e4055800a0154b1f420b800a39aa0fdc6ff03e907ce327800683df0fc429341e9800a3b3c71c81e51b81079e002821d084a077208dc11b16d107460028c8e80cf0e9c27780670b75073ea9c81f4839b001437941c5800a5a120cfc0052d0a0cd20cace811cee0ec460e4001800a00020c8c0051b6d061e1a9854082ff1b3482d417d800a07540ad91ae82f71a54af1415f87560c0a0adc58f1bcd054e0028ee0827700146c0412b800a3642092c005095225140a2860d03e9048e09b81f4823f1a34a9e8498823700145af81e51739042e42089b5091626f2070c0051aa20a5a06cc00525ba16e42b540d7800a262a055c00500f2023c04b851312b62ccc0164099800a277c0f981f71659023e00292dc8107012cacd4079800a15aa02ac0551c8e07dc648405583d63d8a01ac0051ec100ce53b8b051582563454c402f8bb2237444888db1106197c33384a9180248ca015ca1f145e2844ac68a46805314240794011826e2274120826a800b046c09280790022082c7468033005600bc01a8125002205ec105821700f200a43da93b51026001401386b303f604ec70c8d5b1fce39dc6f58e5501223e041b3805501b24002014c17b0416085c03c81fb0356023c00280291c323f9c6f580831f0100160028c1c811f082c0028c1d029a05ec2ce88fb035605e4aab820b042e00140fd80291c323a1c6f580910b4a23040cf8e8f1a16020c05580cb07f23a041c88fbd08ba0f240858527075a4652041c1fb1c3201e43c387850ef21ee409581531fa2092ca428e5480670494008820b042e329a015c02f006a0494008817b0322)))) (q (q (ReplayFast.packedGroup 6 0xa5a213c127066a0c0c0e6895d016a012c113822511a245bc1c9823d07e23f8c25c88b901fa05442138829061e1504032891916361364882869e884f2644b7089bb068a1264197830f04a1108e2c08f008607049c21183030399108e093833508460dec4ae84270d3e27a43c544278bda1b62211c53b0846105c21383030259109e1bd82408847049c19a89c08483007c36c4201ac4e089a093d62708460804093865e8403108c213862b0b2e107431781272c4e08040e2868d0db621bc47e83e7025a012c1b9882b04811b6e3ec81d08d1b108c09385972c4e0714347868d18e20742346c423024e1074b1381d1194a51cc24c42018d320802336cd0b018e3a02211d627084518e63b288f68847049c112895b11a2049c1128423044d18be093862f0c72107411f82268c7318bc093863900f2197e20a8079084e1e846028b27064118e6317812703a2049c4f985970c5e051408887d900160f9c3a183150c7227cc2cb862f232a126231cc3731eee17d428cc4bf0db90dce28593ac84833ddc7f98302840307144f94127ac4e10ac055410b894a04fc7cb4083803e03940088127222a020c100810b066a1f82100d51d13762644b7083451295042eb1d808702161eec7fc8c4f057e0a0ca098bf682172adc3668c4e8107004409391152436176404192b50fd2300410086990a322c0c085824117ee0a0c627424180ee021a085c10b1176310a100c137044e08741ad88f103c2245c17588a302161b02093c50b0bda0dd2008cf8f0022546c2b18173066a4e342ca9499113a486c33c82410c7207841b6821d2a161a3c34c8087024e211c620832f164500467c7889d2436526411281e10c72155c0b9859b0b1e156c12080111e220c3c1008723023a089400f8ca50e1219e45848bb116524a347fd8a53174d00467c786390aae05cc2cd858f048252641b986fb0e360044019880d17d6540c04346398482526444e8f8f0dba54d42b18173026e23f41b9ce5305d600cc406906d06e62faa24fc7bd03b911fe1f0808686b30d640ef446da9061812232c6731dfd111e1f68389a31e021a1afc5c90b8618f210ac5990c71072e05180ad0162464c089c0b90a8103a6799913e8167187c0a940878226021c0598539210e2aaa059c08701d22acc27f9471103e426440c881d20aa17547e1839b15622aac28480b314be477c072812d2cae29f435e88728167021c0748ab309fe51c440f88191f862ac440e85d507362aac284890b039604b4b2b80b314fa1af410a8a828397021c0748ab309fe51c440e85d507362aac40f88191f862ac484c852f1216039407780f12212269451496c710fa1af423f939f126a3de454140e9810e197c55794ef227e2084426844701d2147429d8aa7093e3ebc322846508c204cc274876e81d3021c27f865f155e03a454194df088e072c0e680e50cda53bc89f881f2132242c23691df0a120e240778a5f126a41c20e5c08729de2abc27f9217154d03a633686f70cbe2abc223808729de44fc410884d09fe0d4c3a090890c8a03a43428aa70c360fb4a3081cb06bd19b62238ab10cda2a0c3a08e9513da13944bc466da45e021a223c0870cbe53bc89f8821109a209c3cb881b0ffe2abc23f849d14521e04553853b088d197e00f8ab1010e197c85e91b314bd197e043801f156248bc5414235acb2134c4f54113abda021a059cf7901fe1bec40a80650a72595c6fc865d265204b401280b32af9021e3368a93046a194c124808715da2ab41728a3b217a29c43748112846b021c576865f1559021e0438a71155a1a34a948aee810f2ab43468aef14760d143368a93069e0b6c197827f05d2021c11a831e8d1b1bdc00f8aad000e0cbc3368a930e820d4c84486530c8a0b6c1b287db0fbe1754426839b1f5e2ba457084a50a7214248d18b09233519b62808aac8cc702c46ec465f95de197c1a28a3a8cbf0b9486e4501864e000223fcae72bda2aa223ec34f063511de896934920e10d762e4848d2989059e34b8166864b05ac0b682f0859b1ae4358836a855b379c21c425584aa0c92017c02f00550956143826282fb09a47504127824e0cbc13587bb032209c4925835c82cf100c13283b104dd049e4d689a713562674236847d2ad9047e5f4827904a900be14182811ae900ae6ea8191050a350a00fd5f9005e199c32f866300561bdc00f85ef0e5e059c09b811f0efe23dc89e8883024e04cc0be80b508fd05f610e822303521a345f1412780561bdc00f85ef0e4e04dc017811f0efe140436883ad2ad2197c3978167270e078490d80ad0bea06a4a35411f82ce047a017c02b0dee007c2f7872702ce04dc336959f21fe0b3435086a70e7a1cfc95281f5005e047e41b824a805f149430c81330262442c08f401f82ce04dc01586f7003e0bac017872702fa049cacf90ff0d421a9c39e8da50c321fbc478412780561bdc09b801f05d600bc39390bd02ce197c09392a5003e2404175417d92c6092a093c75b12ce1ea2017c7210bc62384473401f826e00ac88e88dd0dee1cac44886b30da21a2c2f1906d02ce007c998822703ba486c18181270b7200ba00fc1370056447446e88910ad21a2c37b872b2c86059c00f86db02fa1ea20b3c167005604dc46f965b0dee1c9c07f8355200e592c66d890120e2148c23b86950b3653d41f041df9402) (ReplayFast.packedGroup 6 0x46749f2942d113e21ca123c2b315160b8c0bc82f3048d0ace1b186f715160b8c03982b314b203fc00f9071000e02e422d87dd0fbe11c484c87931536041c8e980cd073a039428580a3099b57c4096445b95160b8c29942b395160574510429b8fba1f7c84c8793020e116c06a415d85c60d04446815d05360aca1b1c7b313462a2c1718aa30e6a01cc1a5836288e31f743ef90990f26041c06980cd01ca11c4051876915290d8e5fd8363099a21d2490c495073a0f7245ec23d000d1ece3d98aa115460d2c4ca47b395160b6c551832f2a5229641748266816703a43d98aa1152a2884b4e888d2cbe1f74285909901651ece0748361ad3a0b44b2940b381660d8454e40b3800e14e4b62832f01651b3e29c812c88cf0e74233433b8a0e4072074c32d000e123c074833b06820ce436788bd03951b3e003848f01d20cec16880f70d9e03940e6828f09fe281450b83410672172c09685391e362084426881f1032286c50f8faf22461914b378a248c97142c272c39d010d001e3c080068913063c24442b385a203dc039944683c70acc35b825a800f1394566800709fe14e40f18a8d28e248bc9cf881f15b21af484c85092cae4204072836f2212477c8aa89af14d217cc49944e5895a078c325445b81461eca0f1c00703c62b6c22d94d515b1116e272800709fe03fc49086fb28e2207440f85d507362b3425285090a722054995845b07ce0e7c86d807509160b1c03e445b89ca03fc37d800709fe51c440e85d507362b3440a83970a72206c3ff8f7901723e7c22d83e929ca2b12272c1e315b629a400389630a76259c27280f709fe2dcca389073103e0dec84c84f3acda130a272c007159a13cc272496789e213924b1cabb03c6001c78c881b130a29a456d904f146513968538a3283c71d044f695f92d4213942d8902b03c5257e1ce8462914314d4450440f861e103a075c0eb10a90d1e11e83469093044442446238926188a430c61b10c106163a0818492af1c0c7904955a456082a4a9d1f104e1252e0a589ce88bf117c79a4657869a195a117d0bd045d12ce27984b283df14ec0f7494589562fd2499c6fb1701218e2bd886288df14b423748e18af624ca1f0c51b07c11e1602388e08bfb02bca7e4081a17a020224ec757287d0eae1d5849c8a1b0eac286438d87560e321c9c3ab07250e3e1d5838e87cb0eac2fe408787ca021a1eec3dd010d0f7e1ef808687070e0c04344918922021a24ac495010d0f2e1e58086879b0f34043437b86f6021a1bfc37f010d0f3e1e78086878b0f1404343c18782021a1dfc3bf010d0ef61de80868be317c404345ed8bda021a2f0c5e1010d176e2ed808687030e04043437d86fa021a1c2c385010d17962f280868bd717ac04343c7878e021a1edc3db010d0f561ea808687870f0c04343d387a6021a1ecc3d9010d0f261e4808687af0f5c04343d187a2021a283c507010d0e861d08086873f0e7c043450b8a16021a027c059009d0d463c282ff06a23c42473cdd50e963742341c8e718851936590818ba3b6062c7ec40fb81f637e22dfc5bf0c9a1a0a49fc4e3284917ce2f980868caf195cb27492588e24f0a463d1a5118d248e65e94ff1a3d215642a8152922b19f472f4213842639723e3c70109dd0ebe151944c838f36a41408d6282c3523c0b096aa827f1f4409f80870a462dbc5b883af038d0f86290810b085d0ec61f08087076224543e38c14922b0ebc1da8c1287630f840438e79182e0ec47394217842e0002486c41d295d242e59b826e920f049c4ad8b8c83d300040f483e1010e300c0f28be091cf3bec1d98ef291c3107c7de48df9e06312c1d98ef491b3031446c409982960262422c001108a237c1d88dbd03ca38ca46fcbf1000121165f78000865b0cb40004253908a39ea01fc6ff007e006c129830906f101f684c82e700fa041a46ec8a51eea00d246dc63f00f1200655b8ad1159629945608801145d22ee56b8a8b21c2299a014c0df00521cb47f595b884ab00ac01782549153357c10248a3a8d626041028d9b1caa09a4105489d93e200d244dd6a12d3e194c4f686672aea4d62448c5090a7233c439788f11cb521ce6f38924824b0774304860b0ac215640928526854b0c3c1b5417182e20a94157948e900f13e4403486f81fe5adc178452b9a7e021a259c52b0965211e5ef8d21076634ba41bc2f30ebe540c61647c79ce20ecc73c440184da3a8218bc20901550b0611c823305810c1e06480cb060d0c2e1858317080103ae0a9860301d61f0c34087c6862f0324062831687c70f8c0434497892e021a0acc09b00120562414c7b5044d2096aba80f2901326b44d58a6f226918de11385950f790ea644d846882ab18dc111815504390c7618e867d0751059e0b387ba8fdf0f8442380868fb30774412885c8f930d54838912d126a12aca4447bd844e4fcc10e407b80f6021a3d9c0e502591ea610784328f1712ac48c4781865e0002392c35501be09743e68f3926a23eb48964707824e2572374c0ff069e463236dd0b5227d0e761ce808683af18dc3e481d7270d1a3609383348cbf3d04043440f83aa0724207462f83e64524520462b8286002400980630a810386070836a8b031c1cb0d4571835a069435444278db215c2181c1270606109c1bd837f066a073405a8227047a0a5e079808305e6)) (q (ReplayFast.packedGroup 6 0xc365e580c717b90a6618680c705310c5e5df80c717a50b3611e91a50b8a408a155ca490936142c1ce891883d32824505951a807700ec57d801308e5046e0908119062e046c0f482cd0556023c212841928e6132a166c23f04aa068c08f41e98236046418b823f0556023c9e690b10d3625ccaac8553035e0e540f442ab823208fc0d1804512b2047e08f80008237048408c8317047e04dc08d82ab008a25645f342ab811e0aac12a85f50b2a379c304860b0995046e11f8317059a046c18b823f0bbe1be423c808f084a283421581e90d1e0664b09882a88f32594166c2cd0b3a2f9a166c5e9011e10942158b9b035e07a208dc12102320c5c08d852312ca023c50182cd1205046e18b896502363fd404741e983d2211423f4475873e021a238c6792ddd116e246868286cb001c1f1848d14921a0a18bc09715c615644b2831684af1f3400a806500c2095c1d7941686c7110c350800686bb225c2428894859f12042458ab885830e84509808685671aa400342618be2001a0e5ce850d46001a0aac2d900f9040e44087e3059d03a61978f4681cf1b4425f8c6c819b0ba495e40b38bda001a03ec0b32bda01f40aa8a8880fb040c0668a85016613fc9be881f2132121429680e7133a01cc0e580e914ae1bec29c85092a7e442416f80f501ca01f499483bd1029055605980cd150a13fc9be881f2132039c4cd899c8207033454280b3090a039c4ce80731886072c07391ef0a16033454280b309fe4df44138797090a267403980e914ae1bec07f8103150e4d0450c4103a3de040c1ce803d00761332081d1ef073a4f7c03f84630a42284a066c0b309fe0984a3888270f2e039c4ce823f0a7601cc1598103019a028c16081550ed10b065a281db10810ace27f826128e2209c3cb80e7133a08fc03991ef0566122ca5f8c15000e124c5ba426189fe039c4ce807304c247bc245952f103e209c41090e70f2e21341ae8a1908ea2a1c4ae8007048a0b0460a435daa5e209c3cb9136858319e42e4835d0756534c34342619432039c4ce81cb020646ec003895d003e2a1c2948a90820702e432f8b7481cf072c081826105820d941748363150a14ec0e6845b01ce2a4222dc2c1000e0d8c50c826102062a140e680e5016a14ec0598f1b1042213440f848f0ca214a43428a870c360fb488782731f9a1242073d0710e4a039a21fc51d02590d961608007016603a44fb8a568583072c13081030582007c059895d2bda11c454842c186c62a12130c10303960d94059801f04c22a1454b8331294a286a130c365024e14ec0e582610bde0ba437d845b0a16125c4908feb07ba456423f84e3073e0e84288862d27d20ccc6a98811018619dc7fa8551087e1a943ea8a1d03320b0222dc365024e14ec059952f103a41541b18a9108b63cec238ca870a52286222dc0b30a5e186c199951486cb001c0598f1b1042213440e9055091e072c13082e9299216f41b280070c420cc487b874e86cb001c0598f1b1042213424794c90b7a4c74322852f0c42207482a84ff0396098417483651522116c19994dc88b71ccc8964365893a43dc3a64261816603a4af68a56820702ccaf680b30396040c2f780070b7a17cc30f85350a85040e22d848100ea140c47788f302f2072c38480b31e32206c40e881f130a175482a90e7213211c435e903b06ca2a2430f861d0c4a14e4284807d000e007c548943f29ce098444384d702064624251916c88e3072c0748a5712660e6c54443658a6a0fe43a6873306ca50fa22dc1cb01d2295c17486fb0a161cba1b2c0e914ae44d423b8a8881d303a405984ff06ca2a448538a1886cb0d9400f81ca86cb03a400380b30a5e123c89f881f2132207482a87f909fe0a3c0e588852882477c29c850909e601d4072836f06f6595c9018a848227028c05880ad022657ca19dc39d092a423a0e5c363151e02cca3e881f25260d9419d907101722a3c0e58007016651f4413879708e22a1422d80a30b96401a22dca8f06ca0cec0e580b3090a41c405c947d104e1e5c40f881911de23cc22d80cf23ea187431280750d8e0b844f587110dce1b8c3d244718a7604b405180d1091611e4543839d2971116e54780b328fa207436388a0867702cc5478a572136475419d853915110cee282947123aa207c19d8a8888931ed4993949924e10d961b18a8f1522141481e80b286c757b4059428980da021a0e5c70306aa1dbc059864509fe51c424790071042147c39e884d263a0a3c3ab828906aa02cc247907125a2191433c81cb0d0a04b430d8223044a503c244824486c30fb44af433f8892195a171c95d000d0b7600385ed12410b2619a8006856714bc8fc42a18b360e4a146c51b025903a619780b301d20a348d9801f051e285446b428d81662bdca8388270fc65aec513427f816a00e2123c01f000d02ce1b182a11542007c0038a8b04fe2964164824701ee02cc197904706ca2a743ed87dd0f8a4264797837b265222d407286bd051a263482d840285432a2c13f836114b109fe12389a305660ba41b1870311fe2a2c16d832f06ca0a543ed93230baa03fc1aa90710736075c13f8a21153a0a8429c8815126608c43bb833e85670d8c5508a8b06aa03fc28282dd0e06091c4d188ff065e1b1c85c83650e262a743ee84d70a7242647cd90af01ca1f4c283812d065a) (q (ReplayFast.packedGroup 6 0x371c1af8e3c80cf03ac00e85610aae001c1bd80670b52023c057406781d612e400e85610aae090c003837b082a019c07884a5026e040445c816b1d12083c0ff80a10266123457d8ee91df63bfc1378dc71c7a14fc621416b800e16cc0b582ef091a3c0413783af080105ae003848d1e0209bc13c8eb88203001c09b8013074e04042d88a1309de22dc78e82ef1d7a30b41da8eb8820316ec382848d1e3a0bbc75c40eb80ce03c429b84a5003a158c09b8431296245644b0908107da22e426f850701d60404b09816b000e19cc3b5816d11525bf4117830f05de523a0b6c35100fa503c246854e82d7007419a868f0c76092a080c56302d60c940b68fc1105903ae29b80672102141ca58801d0ac2155c2d785a9011e03ac2d48335033e17747ab40eb811e001c057c48d1d01023e34c800704860f94246820f03fe06cc6fd8c431c7a331c77f93c51b8d019e07884a5003a158c09b926b097612fc37c915911720e9c48c401d8ac6155c03386dd0a6e007421984bf025900762b1855700ce1b748ce8509015e177c00e80b512ca023c2d9811b0395023e05a8007011e5bbc1b3408f86f60f72033c08f00ce10cc00e80070aae02d44b2833301d5023e033843300de02bc00e80070aae178429d80b5085e2594246852110ba1f0a033c08f00ce16b42b180af026e15843aa85ab0bc2007400385570a760d9c0d881b3094e02d411288d1025a3f8c24681c90a42012c1c988b9097240440808f1d10610d9e11380b5091a1eda047c0670b52158c05781370ac21d542f0801d000e155cb1383e1034e06ac0a681c5072602d44688f1d039a0fc425c88b72421019e0479627015e05341f0801d000e155c29d80b513e610d488781cd07e20d9c03385b50b6216cc13e84b9072603cca9083d106e655d45f1437383f2068c17f93fb00fa3c742a792531d7909f609b891880cf023c05783e12c4e02d429d843507e2073400e81370396063cb09827d00cd0d9e2b085570df20dcc4a381a30352088c5f195752022008a13ec0070ac2155c09b88fd0b621c141778f1d04f73b044558eb883cb1e2c012408f815e09ec29d801d0ac6155c09b825504fa3c44a078705217a023c05a8435221e079429086732c26019a047c0791026023c20b916a84f7158c0b485b50396065c41640af803a02bc122827a849f012c1f283cf24220decad340678096155c2dd8067049d02be05a8b19015e08fc42481dc803b574c00e85dd047e02d42b195d3003a17648ce85dd047e0c7412a8499281e0bb42b08557026e10cc112830300965864207431d841a51ea18bc3af04b50076ae9801d05cb046c05a401d803a1a7a127c39f11720e4a0f2c4330026006c1f8912110ed0076ae98433125e0894093823d0ac615842ab813704fa00746b081e50cea46741768255049e0c0c025961910fd09f62b185570bea146424c41e5aba610cc497855703ca0dcc284804b2a6a09520f2c1270c2e3ddc0f2837a84f720a421941e582be07320e2ce5d122a39620d0cd271a4619ec692419b863a054a09cc03d15f5032633c824480ef01dc09c405788d6001c246847b090e119c18681e5048a5bbc02b81fd041a0d9c06481c5033606c40d08ce11a2609ec08c8cd2834319f467b822d19d50326003847b090e11ac2468467061a0794b778367041a07f402b82450192068413e82e50cfa19fc1198e3e85cb31243408c4484fb066c0d88bf918560e4413a8bf283cb001c23d846b091a119c186848f03ca03240d08c1b0cfa30641048a4304662ffa0f2c00708f611ac2468467061a121c24781c51a1209f45a2867d1a0e08242c68cef148619441168ce5028616bc572806919b205e42f981e511da340421588eb110626e20e2c30d000e071433e867f1a0a015c69541c5861a001c69686811a12015c69841a1861a06840e28e8f000e11ac1229419035e015c30182e50d02372c13a8eba85cb373c13a8ebe838b157474741a1861a11ac003848d08ce121c247847b0cfa19fc18b8209038a015c23981a10be606d40d696b3148a28b451e82e50daa02d2239c209000a38441198a2d147a0cc405a41c58412119c1228f2b038a144c708823306cf02d451e41c59e56082423392ef2d6628f40e280b4862f119c18b82450396290c9778714862f119c18b81cb034217cc0da8715148a39741728a2c862f05e4b778199036607f46fe84891c7d0c362358007091a11ec243848f062e0c3423980c706ce19f433f847919921574650447988ce11e41228c9f1662163403487a3148511e60bc848b193e0f4c2f581ad1936087423c8c6e891705e4b77819903fe06cc63f8c8d0913169c9694367818e0d9c6518245034a06bc63b8275196111ce2358007062e0c34243847318c2342412296ef034a05e40d98ce11a5a1a042bf8d310c7a07fc6794473800e19f469980070cfe11ac2468317061a121c23982451a1511ce0bc84731a0a0f4c0d685eb1a02087466c847997da23b2239c179000e5bbc0cc81a503fe06cc6798cdd18ba11cc6744317800e11ac18380cb0192276464582452dde19f433f8c5f18ba083c0d88c5104ea315a186c00705320c3433e867f062e031c6a78bc9178e0914b77820f03622ef413a8bc2862f001c33f867d090e2f545dd8bdb17b20914b7781ff041e066c0bc8317179e2f44239c22d02c9) (ReplayFast.packedGroup 6 0x255407382d900fa1994199823d034a055a073c2d900fa1994199814f043a0894aad819901ce2e6c15d8f1c815f0b6403e86650666027411e8007015e15642ad814f044a52bc2c681431492115c228845507c6149c26f876f0e8d02be16c807d0cca027490c82d900fa1994199823d015e069c0ab40af85b201f43328333047a02fc05781579f5208920a1c54f091a11fa057c2d900fa1994199823d000e068c0c780e705763c748c0836509be142c155845a80ab008c09a8065023a04649ef8143126a12ac0ab8055015d050e08c814302820da42bd8225048a01f434d864702ce1a640c541678af601f444b888f11120d7422c833d0db5055e01180310232037c35582d9048a01f404186650ebe0bcc0734023826a019405f80c10062047401184ab128a037c92e845f1d2a0c643a181671f2222a44a58157045e4ad47df906706c508be00388a9028a053c49c83a303060d8caf185b50b6213bc16281fb0c2a142c0d4845a83f70bbc78e8f5483071d542f0850d2421055e93d86bb02ae177449c4167826a0194060802301be02fc08e84ab24ba0c6474a845f128a00c408c81670306091414b81e981061b620c1c135023200c403280c1023a008c4a280bf0956497406f845f1d2a0c640b393df1146089a0b3c7430182008c06f8167044e05b6a8d849882cf1d0c060802301be1c5c05c92bf047a001c0b6806d0aba556c0cc8afb05760e740c1860f0c2a059a0c1c46108d6034c3c98821116217ec16d817d9d823af433d8ec282db08f400380c10046037c255816b0362059c24c87311c2e1c6c1b296cf08b60e720b5c14502ce1d5430a8729037a4604398817727d60d920b3c6d90931039e75a82f91c45028665380cb1839027673782f71ca9019609a957501e600c608e8119026a129407780f1026e24d40508065093612d466380e71b8e242c018816b1dfe3a047748007048a05e404e816682d7522433987411e720fcc2a7807c82cf3ba4137864512363d1c22595c10362310c77d91c70a7e3bf40ff8e3c813b09bc2bb80891e1e3bfc3d387b91e2638f404e817c81cf12d424d8e8101ce5bbc075c14f0489039e24d8fbf01ce069c0d2810108fd039e7df849b000e129425f84b900725b1407380eb0356069c0008e6f1d020d640e240eb9d12068c0d2818f17ce09ec04392c11e39039ea4494ed0ec219ca032c0a101de04d409b80f1126a129408e811900ca12fc25c80e711ee02bc01c80eb0f6a24bc2f8818302b2059c0b58b1b09de0bbc38281fa82d70e7c1de939a82cf17c458881bf0d4e16dc93283bd28ce07d20acd1530782355435340eb826e24d424c809d01d608743478699047a58449ef969b130e0bcc3268ec31c4637c465988c31859039e2cf8597044a126404ec09b1b924972032c0a101de04d409b80f1126a047408c809d00ca155c2ad85e30b1e4c2c2f3859309be3e7417982c305d9019609b84a5015e039c04d925d004637a40ea87eb00ca45ac46587431636177436b92b50931039e07586970d3239bc355821d0be206ac63481671cc20d64740409d81de03c4252811d023204d4073809d015f18cc49881d0813b04d408c811d01de03c409b80e7014212940578fa702b201649ef8c0b11722bec11e821d013a141c0d48f9f21022504448919482b303bc09b80f1126a0404283908107c601941cf88b903ea02743588f9e820321e434184810fad02be09a813701ce24d425280eb0136302c92e80231bd207543f5806511961d0c58d919d24e2141c0578879068d039e2528055057e03a49ef80af210211243698225106e008c03283e2815f142441b850680ab24c40e8859900a9028609b811d023204d405080af1bca0e1c3189199086622e424b805901ce20dc074807902b20152074c23d029e089a073c5930fd102be05080ef026a04dc0788935094a047408c88f701d203ac057809b03a6497401184bf0972075480884d901ce16ac1f381f50d6e0c62073d53b0d3e07e4208916b093102be08c80f1014204d4077813701d203ac47b8935094a047405780e7116a49c42839199086e10cc45c83ef00b2074c92e81010fd2089c11e8836820303ac7df894b020217743dd88df0e963a42080c1370cee07d4350891703560862075c22300aa089411e8fbe81d30cd4319898103a1039e050813701e203bc252811d023204d425d9011117224ac0f7915923321864417836c815f04dc26f84e9210233f43578b1b0df2240cb2240a181de04d409b80f1126a129408e8119014202bc07580e709d203a48408cfd16360fbc7d3843681d319cc003837b091a0eac77f80e904dd039e077813701e224d407584a509de404445c809d01ce12fc1bd83ab0d5a5b0403340e7894a07bc09b908122b246640f4919507560e7c07340eb800e04dc28484b90a0e12341d580eb22b236c445c80590d0502be00380ef026e03c449a8387015e0404283848d0756119413784331e8e0cc41804101870e04dc2529011292a466445c40af870e04dc26f84e9292a4c2c8cc843311720eac02c83e2814303bc09a813701e224d4252811d02320284897891b0ede1db41c384df292a1df2050c0ef026a04dc0788935094a047408c85570e02246c2d994ed102a141c1d58067803a15842ab8243000e03ac1bd83f900ce16bc2da8e89041e07fc2468efb198e))))) (q (q (q (ReplayFast.packedGroup 6 0x10a4041811728d5055e00180ff098236740a3807c82ab000c07f810102aa130403e41558202000c17a8e6d028f02643324101800603f4a0f8119002237a400180fd01fe037427684eb09ce138408e85270852020c0a381551246055c0fc81ff047a05bc08086930fd21dbc0b38b031cfe06044718993069a270a0b3c7311cfe523a080c4eb09c20404398816682af08fc0ab8079034e589c08041578d32346c080c10107c5055601e807f2ab608f40d2882b00f225cca4741478106051425a849b04de3ba46638ea11a520bdc062807d188600f448c96ef0391020e0a2820b28d63954737803d05ee246403e88dd0391004600180fd01fe03742738011028e47fc08c812f02aa239445c804b009200f473687f10982158c29d83f901ca51acb4f81d32c1e07fc219808302ae0002041c497047a1fa4041883682af091447383ab02f223b40c58ef682ab07bc21485fc80230004001812f0a76046400881550bfa055c72a8e6f05ee01f40e480350a9a22920abc003025e14ec08c801102aa17f427381ef2dde07240ff807d02ae1df41d583cd02d7248c17b8d0f19520314614415580ca139c472804b007a51ac00096ef02d6026604c815482d749740ff877d063100460018065025e046429d80fd09ce05ac0bd88e51172012401e946b09321b6400881d303a1004611e801082f714ec005919922b21a6c24b816d95f651aa0b5c00309c20194097811901fa13b427584e70096049c346891902ae07bc2fe84970c322beca3581f9047a1a740b3c86f291d055e29d800309da13ac27384e1086627cc02581ef0632246492e81410449039e0a08573044902de097800280ab0e74aba40218bda125432540038002015408e813502320084024803d015e3a5402580030a462d7c5a187ed16522e9c18c81f10196162ca898bab16f20a3c0ff817b1ff62edc05b88cd176230345b34003826a046408e80210016012401e8055015e012c00480310006055c0b380e7186a149c8b587430b9e1264a8d86dd0db203a404140e781ce0a0c0b686d903a605aa0b6ccd1189e032c780416b810608f4b494167804204d408c811d0016012402a80af001200c422e94890d9645ac3a180c30932115c36c86dd13fa020a0adc6590221055e061815706321d0c24c88db03aa001c03286370db209140b587550e461c6cb67811082af236c0ea800722d630d4088815702b645a438f8f2723fd055e073800702224d34113824503620292073cc7917ee032c6e3400380aa047409a81190042002c024803d015e3a5417a804b001200c416c831b09821ae429282250f2a3e9c10e81d100ca030c0738fa9269a09142bb906702f20a3c0e8815700060a7c0528dd504f236a2052c27510c9000e0528bfd17ee30f40018c46814b059c6e68dd31b7e35f411688c118f2029483d416785063c344668e0482af362c1418e4a8223116c23f40e7844a23c41b692aa815f01f4050c3290001026605791fa80ab008401e80490096002c00480650062047408c8135013208940e884c50602000406183ed0862115c48d80a100aa039c293405580fa1f3402a40e7a7d2235424c40a1826a0084004800b023200c40258049007a047404c80c307da10c422b8455043a08940e88335048a0c04262806506361304465816d0a79026604c92bf0276366c1808001257e1834032938701860fb446585632a36228c1418b7722d5026621b83ed0185008608e8119026a00040ab809b004224c4088809916f1008609a8119023a00c401080e700fa055c050818303d6059c887957508da302c3398ccf189a032c77f416783d6060c050813502320474018802101ce01f40ab8001040a059caba80df0922115c75382a104da3c320b3c0e700fa081403289351256302c23683ab00c6578c1e58eef02ce3c246268e031e0a48140fc85790b4a3a9c6e982932b8d08163be9205063107ce4768ef683d704d408c8065023a00c401080e700fa188c4124183814204d408c811d00620084073807d02ae075403280e50c8a20e40b381f9030610cc887836f2aea302c0c5869f0b220c0a0c5ca41096607ca0c1c031240a04d408c811d006200840ab80e700fa02840c1864502ce07e418c877d0b3612620c1c46b01ce01f4322883901ca481418c877d06de0e4c24884970c5d05b6291874303060f9a0b3c22706c654842c9831913e60ffc3be40a1826a046408e80310042039c03e8157000207fc19a830110c6001c0b3816d0c8a55ac740848d091e028432783c7215105b60ff82051b362de4210831504d239520b3c021060204d408c811d0062039c03e886302ae019419a830103fe081403e81d5023a059c1f689351196037c2b1816c82cf19cc7474157804204d408c811d0062039c03e920505b1050e2bf863c822f2bec24840e785ea039c190814304e20bd41fc86650562210ca90856f04c6087411281170321039e17a83f901ce32f40ab8e2f03d60bec74e88432a423bc410e82251b72045e2c48335022e18f20abcba10287026c92e40e785ea039c04d920500aa4972073c2f705f2481470e4065828e05142bd807d0cca0194057c2f905ee3872032c147028a15ec03e91fb0cc90086018802101e501565c182f71741008e0038d97091e250a010c055004604d403280c10062047408c80210956037c16c807d015e) (ReplayFast.packedGroup 6 0x22e20b3c23d003a059c029810b1f3e166c0b58311093105aea08801f023204ccaac907105e1059e112812d0266012c0af893f08d200e445f95ef0ab60bcc3c3408b815e007405a841d083610443bc87e90d2a08f40b3813323de02d400e822507f2056409188bf24ba022c03a8169979a2fdc625885b1899059e05a8035025902be1d58a49083a106c00e80b5044a02bc4a7804b02ce00d41f6813302b222fa0b3c1c9028a0fb457d805900b64ebc09a81870626419c7cf839282b32d0c59480c5168d048e6658d2f018a311a085c04704fd02f61c7838d00164ba2029c047016a0e3a014c3170051013608c8f88807f3a24003401d8f6a01342cf810b028223ec00e8f910072141c01f821b041a02b402985f10d520d8c1de849502321f0448c937f11f24652029c123000e00fc056820d0406086c00e8f910b3e013447d810b0282110c04f95cd2476014c1038e191a1639bc1158deb023200b42da937f0c220f9c3b293e8813f027c42a4053800e00fc1068203043600741058e8d1c32342c02180931d024bf495c849b0f7e307421d878d00a602f2091c03f0b3e013400e80390796001c1068001013f3a04021c487091e0cbc55c403f803a00fc021803f003a01342cf88fb02163ea42cf804d11f604b400e803f06b6083c9078141009a167c47d8f91013600e428387b50216027c07ec16f28d5027e01c88fb00f60f040128035255204c4277888b02b1010e2cf804d007223ec3da810b0be23ea2018c031000d00fe01f8141009a167c47d801d1f22026c01c85070f6a042c021892f03f2069c0c7809f01fa4d941ce802515be246207ec007093612d423a8c43225e05a204fc507013e126c04384eb02d604b204fc935013703bc0964043807e00742cf804d11f6042c11180430026026c060946a813737a4096925d117e00d2021c223007e00747c8859f009a23ec0a0812d02ce22e201fc01d1f22167c02680390a0e23ec3da810b028206940d6819306124ae403d83c10446072c09686130e6222e40778947013e072404d8f6514ea118c61280430ce63c743b282ba803b00740e640318ce6110a00ec03f1f1e0dec25c81230026167c02688fb0216050447280310266007420883ab0a4e0e949d780fd09dd00760918007007e3e3c1bd848d097212fc05a859f009a23ec3da810b028205b41f683ef082a00740bd8a1318862f8c89781a702d105ee003888b11fa3bf47a98db1238e3bfa0b6c0b50282234410784c517c606b41848a13128e019c05a88d102f6149a07ec6b501f9048e01f81cd1f1e05bc19a80b50f6a08f44ae803f0972088c2cf804d11f6042ca3581ad00be016c008808308221aa2041c4ef0a4e22fc4018082807f02d42cf804d11f61ed40a0812d007e0e4c45c8123047a0cd4111809b02d9048e026803f02462bec7dc800682df04bc0b54123809a02d42cf88fb028204b401f8393097222e4085841d15f6048c27584ed02de0fc405a814103f21e720b7c141117202d40b741238282013405a859f11f604b401f8393117210740918141009a02d42cf88fb025a00fc1c988b902df088c0b3c09b28d5048e0fc816b0bf900fe05a804d0b3e23ec0a0812d01ca042c1b7837b2a42569c0b38007007e0f2420e841107960ef4248852709de000c00086b50ec654ac07e8f69031609b4753403f809a02d42cf88fb025a0decad38167007e083c091816e82f71ad4482416f809a167c47d812d06f6569c5f1816b8266000a091c0070f6a167c0858141035a0f441e087a109de1ad407e8e88807f013405a859f11f60504096837b2b4e059c00380f3119e1ed408588d1003a048c88789f307de05ac0d281ad03260f0401f81fb11fa0f44277416b800e03cc0b581a70be6482411184271eb63c740e2416b800e5a64aba8057188605a646c81a082cf1ed411e8335092e17c43544123803a10d41f7812282c705a449c8439055e1d4a0adc495000d05561a9807c822f194c03e40fd8c2216c40fa40b7818a02dc13681331a1902de06281331a29027621c807c81071ad4b784043828a18e476a960e806b020c03e8157028a046400184ed09d6139c270809d008601247e5891903925bbc01a4043813a02dc041807d2d3e055c0a2811902aa000c27684eb09ce13840218919126e07248338aeb00f1010e04e8007016e020c03e969f02ae0554025803d0086056c92f404382ae02dc08c803d28d6012c04e808300fa5a7c08e8155000603fc27584e709c203f4b328fb70e2e0d948ff82450362010a07ec163089e196421b8364813b02dc08e8157028a04640aa800301fa03fc08b946b01ba012404e40dda29e1a5449b409d89ce002c07881d303fe08f40f48227008608f41754083800604bc17a815702aa000c07f84eb013a020c0b7409d85ea260c04e40838006139c27580fd02aa055c08c82f5023a05ec04180ff01ba059c33a8b8b0f960914005842903f205e40b58afb079a06040c182f7197a36e477688c51dcd060e0c884030a1e23b20c0cca91b463a944628e9e82d705ac000416785ea055400184eb09ce04740b3815682f7051408b946b02de1a540b3416f9fc6118a0b3cf4524b9045e01e8afb092a453a041c00302aa055c08e81190105027604e820a810718349c380fd01fe037427684eb09ce13847f1925d03b65bf4231800b03fe)) (q (ReplayFast.packedGroup 6 0x12941de83c9003a0bcc00f80271f4203ca013c01d00120044179801f00d6125429c837b07060e042528061004e089404d8de9081e29d42934027803a002400f806b07920134056806b092a04dc0048383070212941de83c90d6624649e882b50e0a145c3a982570185007e457948e802300240358381094a0ef41e4801d0022009c00f813705de24ec1d784ef0dfe1b5c24c401f801204dc0138011015a007403583c9079a0ef41e5806107020e0c1bd8539094a00a400f8f4b00a1007e24d823d003e07740dd92cd06c500a605680290936030c11e945e805302b409b88e505d214e425284510a4e018c0dd81fd102a2c6c37b871b0dea1d140008f89165600a41ab809880c7128407c9264804f0044004853900d60dec1c184a500c20f2c1de83cd079200740de81c11e8607f411e849b004e02542b08f4b0c22018c2508b0702ee03e40a3967e812b02b4004806b07060e0425283bd0792014647e8918804f01ac004837b079a00741e581c1047a126c7a181bd002202b429c8383094a0ef41e4802708a2018c2508527117203e4899967f056a4992013c06b00120dec1e6801d0796070411e849b1e8606f400880ad07920ef41c083830a7212947a588e50a8224642db81190572222c2c04011803a01ac1e683cb00c200241bd8539044a00440de812d0e6200d47f08498802301ac004837b003a0184113823d093608940a283bd070214e4252801102d604b47a5803502622c6a008c00900d612941de83c905de0a9c005c16b12f9002603583cb003a0044004855b0b36002c24c8df3281e00d41a78f10801701ac0088009070a166c2ac806101ba0f2c1e683c9003a002c013836d270e0144187803504a901460b7836a804f007403583c9079a0f2c06e8061002200242cd83850016156424a8497015a0fdc061805100c6009c0ee84fb037604cc33c803506d65564179812122d61c242a588330f62025414790cb16922d641438b64804f007403583c9079a0f2c06e8061002200242cd83850016125405180b9092e11ac1b7823d01a21e3c3c987f9104222c44e289bd1d96271a005c55f0ab2002c056854102320dacaac801b047a02ba00dc1dd061e13ea005c5570cf2089c074869502f621ac005817302e218aa005c00b1902333c6318239056d002e4ea924b1c0500260358495092e19e403080dd07960f3400e87851f7a089c004800b004e1a5411e80c3024605ec89c87af102e47cc00d857f0ba2168c784401b8af217443b985a102e6380a008c06b077a0f341e4801b0936107c20d841101c20734008813302620564041401b80c201ac1e583bd079a0f2400e8491003648643c28fbd02be022c004800b001e061c09784ef04aa1abc36e4187844e091411284690cea3de40a89131205e06f430b82ee82f7338c5fb80c518f105863f08953018a22b200dc06b079a157c1c2801b095624d40ac8b79015a04641228cd7032e093200dc06b070a166c2af855b079a01841e583bd079200740b0817b20ce41c4b4f81810036097c24c418192321d9c2a0417b803a01ac1e483cd077a0f2c030859b070a05842af893708d2095408c82251fc60c3c24c41618abe156c22b8935017e0d8c48c8245028e09547888498828f05840de82b9056a051a0b0c2a30552051e01a913281e70584aac40958956544c07985f880c30254486800d083a4e341ca806b00c212540008597077a00740af85cb028e1ef49e3846903fe04cc04c831b04b905d6303957682d714e40b7812c812b01ac0308495083a165c29c84a51f51018620e806b079a126c34d816b121a129403583cd083a126c34d816b121a0ef41e4801d02ea01843bd813302d9018600e806b07920f341de83cb0b2e107424d869b02d624340ba835b012a14e40619481002e018c030901103762c6c35a88f10e0a0bc410c4175a8d602b4a3581190aa61eac13e416b8012002c02380c328d5059e15393d1291d057e28e92190f0a04b20a3c5972479037603583cb079a0074326801d00d60f241e683bd07960372070c01d016a107411240dd82f2062405e8bb10cc22ca205ec175281502be1ba82f28117129490c828c810b3b54293406b803a02bc045887900d6037429c80bd010a011c085855f057e166c0ee81191f12595c1b580e109c20c3c49a8134810b0074113894f0b2e021206ec01d00a60e3415f8226817b01ac057801d017a042c2ac82bf09f502f6035808b015e0074113836d0b2e0d6c01c8041270e51aa035c08b015e1a6c06e80bd0a7201ac2cd815f021604b205ec01d00a602f4112406b81ba02bc03580650d2a1a6c0458879003a129429c8147044a059c01c800b24b9059e2ac838b270e24da0a3c0af047a037403e806b003a2cbc08581470ab6503c0b540dd815e01ac032808b10f200740b3804700a6042c2cd81192cae038449a80dc82cf01ac045801d02da0e342cd816682db14e401a894e82cf0e3c025825480d702bc34d808b003a01ac29c8053071e0e34112800b009615642cd82a503c101ae05786950d3a08f434d808b10f200740b3852107ea01ac92e822500a6042c2cd811902d75564b2b82f280d702bc34d801d00d60894096830f02be1262035c0af011621e434d86950d3a059c292857507ea1134228823d003a2cbc029810b05fe155c2ad859b201647bc959825500d6) (q (ReplayFast.packedGroup 6 0x49e09380068483090400342a199f201f214fc47d00f905460a8807c842b19e410a422985ea08a2040c08100f9067e0cf8006852f0bd41a54185830a01f2149c67917d90a3633c856c850f19e42b3427f8fd2001a07dc0fb00f909f6600800684f70bd42b242738cf2303a136c679191109a633c863e84bf0fec03e425d8cf215ca12bc93900f9093600382f50efd092e470807c848b01f433c846c848719e481540698cf201a211ec679141908ce33c871c845f19e4504422d8cf2196a115c6792dc9086e3a9807c84335b6403e4213a17601f2106c6792d89081eb5a8006840b5a8403e420193fa001a0fdc901000d07de33c906683e719e44f741f185ea4e1a0f7c67913b907b6afc807c83d719e47d441e98e32001a0f3c8f1000d0786474800683b7181403e41d58cf24d320e9d0fd00f907262e9807c838f19a403e41c5aa2201f20dec95100f906ee4a7807c8343232c03e418f8cf24fc20c6c57500f9062e17a8b8a831315ac03e418785ea4f820c0c67927ed05ee17a8fe282ef19e49e341738cf24f8a0b8c679276105ae7bc807c82d3422403e4165a17a01f20afc679205d05661f3807c829719e47ad41498e8601f20a3c74100f904ee34e8006825f1a6c00341238d26001a090c68f000d03e6345800681e7199c00340eb8bde001a070c6790ce102de33c866e814b1a9400340918d3e001a042c5e7000d020e34c800680ef0c6c03e404985fe01f2018c2f506ad00661a7807c802f34ec135400f802e003c57d40138032020c0228013092e04dc0188019039a012401a8131026617f429d807707ae0f141ec808509de02441118301098a108418488fd0d6a39845ae834f1e3902460228013092e04dc0188019039a00d409881330a7601dc0d28244810b020c27787c703021bf43b18905123e03ac1b1408382962de203bc045001201dc3be820f28d501de0228009092e001c24883f928d60564000820f0a4e21ac1f78083024601dc3398f59048a5a641aa835329da068ca0785070a161b6478e8cb3016e30b2041c3c307aa069c2c9806b09dd01de33d85791c923bdc4298cce803300c400c8045039a004c01a813302f6011400483f907b236fc63c8d8b1b9a02442be85cc806301140e680130922125c29d8009006a04c4099807704e63f8c1a9808303f200c41ec946a81070064009804500120fe46df8c7919c637442c1878880ef011403b40198292006402281cd0026124424b800907f200d4041822503ce09140bc88ed1e5a01140048ef7174e1d942104083808a073401a81330262004c29d808300ef104c0ff8076810701140e68035029200640098491092e14ec00483f904e64664113852124ba09141a981790ce607ca00cc019008a073407281370026124424b853b001211ac1fc8101026204cc04181ff048a09cc8cc81790a420fbc7f188ed06a60d3c31788b901e2141c84080f30742503448c40838292089c2098077a8d60f5c1e28b79010500660a481e7008a0734009849700120fe4122817911da05bc6908e37197e08cc0b24013808a14ec004807707560fb421b84c5060200648f781cd006a00f4099813115f64ebc0098015002e0e9407080f900fa0214194820a810b00f410781af0cde0d5c3828ed5010a249c60283211086029207cc53b008a002403b83ab07da10dc18081cd006a04cc00c803d15f6005c1d280e1275e191419c861b000e11ac1a78685109621444c289890f3e5434a978ad71e5e2a02070c3ed29760ea42548236811b0e6c5174019808a073401a813301ca14ec004807707560fb421b861b000e11aca35820f03fe05ec00c85bd0d1221443cf87f700ea36d4851401987f2048c00c85c30b9218f465f83b3179901de022800907f219e419a81cd01c208f434a869d23de00d471888df02661804091884725ea20f43dc9009003207e40bd807702d202345e640e1808a002419a81cd04e6124c1118fe3066a089c1118035113604cc187946b041639548f780e10352583c4a0826d1d2103ce45c8b552961038619a822723de06b41b14045808a5bbc34d80e100f3046c03c40e1808a5bbc09384970d3a1a6c0a596210002237c0f681f70032038407983b3173232fa079cb99179903865cc8cca803338dc00c8c08808b038407980e1008a1bcc0708045069103860708425027503860f38227012e0382079c0f310d20d22079c18d01ad038642481e681bb39dc60e83b31d0d03462078378818b0cd403140c384463aa403140bdad3e01f204dc01d0f51024e0ea807c81130224b4c85a9127a46940498432813321b465140958a361484218406380c610ca049c01d0449022e19a86a480d723f42d585f680cb08042194063803a089a030d00f0b521d94032888280a314ec05a84c525b101365098afa807f322c629803f1182024c0488c5a807f339c0628c7c805347bc1e940278bb6001a00fc6a7007d00462cb84a5072a022a004c1370022002429c806b06f60e0c252806107960ef41e4801d003e001c12281dd044e02b40138029101a084cae6923b0eb622fc2a04029826e24ec27786fb0a8d009e09b82eb05e602f41d782a70df624ec162401f8022002403583bd003e009c17586fb01fe2052013c01f002201ac004838307960ef41e4801d09a2129440680f3097e071c019401f80d6004400483830702) (ReplayFast.packedGroup 6 0x4c00d8090806f47bc1e88cde803f00a401b801f007e0bda00fc01f0192004c00d80372ad639f200fc037007e015c0bc8029000a006c00983f9003e0e646638efb013607fc6e381431c7900fe002808a806f004c01f8e81002600fc1378029006e001404d80c9035e371c13a8eb8807f00dc0148005002600fc1388ca7013603240d78c7904ea32ca01fc013018e123c246847b000a0734045803506c20964963806702a900de01f8037000a073201fc0050036004c00e8110806f004c00d803f08fe012c1bd837d005214ec02892c7050e0c0c23a84db006a05443b2803703160892028c013000a022c1b0403f891a004c91f4029816a0016199800508e2049c00d80130fde001411f81a500260b0c08d81d0800b004c002801b05660014093801b00260ec45c288a4800b004c00d8029000a218474640058052004c00d81cb0b720012014c005041204ac0028013003610ac1d88419085a09b409f91a8800b006c009803f1d0200a410e883f04e619fc04c80048053004c01f853b005100fe0098064805318344ad81ee8037129c014803f0036004c05a806100c500a601f801b002601ac05a805104fa01a400382250b2206c40a28029055101ae01f853b0036004c093843300de27e43ec81b1047d00fe00d803f0592020c4a6819e807f00fc00d858d00c202d400d806b00fa06d4014407d811251aa035c0b5043e004c028801b22b21da404a808b28d606d48f783db078e00f4035891880d302d400d8c210ed100fe00d806900fa08fc01f407d836206ac095406183620322022ce9104161d2c746402786160c1c14c401b894e009c022847b091e006c000806100cf0c9c5614061816a01f4033801300a2006c0478027008a123406481f1044a17ac2f0844700c204dc8d58242811f009c022848d08f6123c00d801306c21404561404580fa019c022407d80fa00fc045c0b5011305bc3b4407d802600fc05a866d194d00fe199820a804f006c013803f004e004c16c819f0592456413d87d10de606541308f2a807f14ec00980c3014a02d42dc80d6804f004c0418067045202d4112817b11a1006e01f801b004e0b8c03380830155019e0098f37034e08fc04d4027807e006c009802700ce03e416c82c9011e111a033c01b004e050401f801305f6164c0ac83e1046d009e01f819f044e009c06c80b4804f00fc0cf80130149006e09b801b00ce009c01f801300fa022404588a5011f1f440ca408b804e00fc033801b00fa0224009827c8113004c093808a80fb01f409388bd010b049c00e801300a247bc154407d8106004c1728432803700fc00985590b26163c2c680850b22523caac8433003608fc05a401b83ba006c0804067807e048c00980670b261644452827c80cf048c07c85a9106a0544009960f0cee035c02840278a7600fc033803f05da009c03e813702b101f601f826105da009c009818d00fa08fc04180890ad2023c0fc81fd08660dec95382a8811f00fc0418261047e004c18e80b50449022612b81ce80fb004c052808b0c82067a033c2ed004e004c09180f9106a0544b07867703ba0f84308403f807e019c2d480130a7602d40288089016e0fb412f81c4807f019c01f805702de06f2033c03f0026019c034807d08e20ccc2dc819a80fb019c034848d002610cc1bd92a708e2004c10b8be301961bb4650867d1945019e03380e700fa1634117823d08e22de4158407d844a25a4111406780ce046c24f40678236163412e823d02b207cc20c842d08561234009809d00ee04948a682a10fa2138c1ef403f802600fc2388b7100ce18a412981410b2608bc11e82b080cf00fc238801300d2019c10840698b1a0a4a033c097007e004c2388b7103b100fe05a803e808b004c13780131d72004c13a8dc6807f011403e81ff00d2019c29d801301a2063403b80490266405c047843107da00fa047c58d098a23f40ff8049082a453404786b30e55023e262808e81a313140a48137011f1d54064407d80263a02034c53b0376004c1078c6902de2f8a033c53b008a004c033843112c20fb403481ff203201dc099803f80260324162808902f200fc62140698026019c04a80450b1a01f417880691bc6023a03ec21d0026019c4b0818d0a7610c41f69159037601142c680d105ea16ac2d781b710be00f4612807d1e3903460bc808f80260fe46c988ed1ce1019e29d81bb008a13142c6841500ce04dc04780d10341019e025801305ea019c1c940d18a7603420d0c58d00263f6c5b8824e811f032429d80450b1a06cc04782cd038e403a047d019082a14ec262858d0026023c068c5e1034101160098063058a14ec096816f198e2e8c6214013808a02d400940c58be60e841f1407d81a201f2003c0c5000d0c0e33c88c6811319e4044408b8116001a035c67900d505b60b6807c82c7058c03e43018cf22922010c021000d039e33c80e685ff19e424d42fbab32001a17cc33b000d093e33c824e804719e401142f78cf20c3202bc67900ad0bd633c8db085e319e41f240678cf2019a176c5e5000d03a6074800685b31a3400342c58cf21572161c907000d0afe490800685771ba403e42b98e0e001a15bc6790c6d0ad617a88ba83af0bd40eb42b18b0e01f2157c67911b50ab603e889b000d0aae2b8800685530c0c00342a5855a01f2151c8f5000d)))) (q (q (ReplayFast.packedGroup 6 0x17a01fc005000628ac51a8a0f145e1fd41694031800a004c1f4852109fe000c29790f1103a17543fc8abf090a575401f817b00fa009e2838f8924e2055c004801d026600c40b3832902320f04013403f89fe000c29790f1103e42648438ad10a0e3e2407291df02de05ac5364013800a000c009873300d200fc0418f9f0e6a23ac5688add090a3502041c733000e0dbc7cf8735000a145427f80030a5e43c440e85d50ff22afc5688485080a1d24258403f800a01a4009851509fe000c29790f1104e1e5c40d87ff03be1cd451b8ac9007e596405d850b01660e5c14480d280d3004c0ad8735010600fe001852f0a2a13fc878881f1032206c3ff8a37159208d456e40138026056c01f80690a5e056c03f850b0166020c23584ff000614bc878881b130a021451690a714c63fac0b582e923c6012c4d4408589fe000c29790f1103a17543fc887d0816002445a808c8107000c297815b00fe13fc878881d0baa1fe4041403f800614bc0ad807f09fe43c440e85d50ff201a401f80839592102c00488b500fb0e6c568403f800a00fc37d86e102b6000c297846b09fe43c440e85d523d60ce401a965707362002034c52f09fe43c440f881900d23f0c00d4069800614bc03f84ff21e2207c40c881b0ffe28dc5648add07d608d201fc0030a5e056c03f846b09fe43c440e87f910361ffc28580b30e5a0b1c01f8a3715920facb2c840b072e1354004939307c500fe16380b30a16056c05c852f00fe11ac27f803f23d60ce401a96570166056c05c846b09fe43c440e85d50ff2206c3ff8069081644ec004839709aa4e4c295406980060e6c560403f89fe000c29790f110361ffc26986f1009644ec53182e91351004e00284ff000614bc878881b130a00fc4888abf00fe257c1c480bf018219140098759157a1b84023403f807e1214740403f800a13fc001852f21e2209c3cb881d0ff2206c3ff807d024204bc1c481df00fe3bfc01f8a3715920facb2c840b087a22f4044403f800a04bc090800303be3bfc041852f09fe00fc51690a700d2298c00c816b1dd24afc1188e3c807f04bc5d4826f09fe43c44138797103a1fe4001887d0816458c48481ff00e63e8c71e80d3141e0bf401f407d80fa000c297815b00fe11ac27f90f1104e1e5c40e87f9010a28dc564840b017622f4069808980e626ca042c15b027611ac27f80030a5e43c44138797010a28b48538a6300d205ac05c80d3252a01cc45e89a880d313fc001852f21e2206c4c291e30dbe1b840348ac6810b11ac27f80030a5e43c44138797103a1fe443e840b121200240398fa301a603543f08a0f0172028c1e283d701fe3fec27781350dc24f0203fc00500062afc55a887d145501f600284ff000614bc878881b130a01f41c486450246108c2428abf00261d6455e86e100d101f6002800303be108a025c52f0dc2135c39682c7266500ce002800314622ae456b89491585006e0018a350a522b1a001c32f05b601f4025800300fe099c01982f3053a006c2fa407f826e0b6c025800304ce00cc01282f280fb0cb408c82db01ca00d419c81331e5201b403e832f004d01f6001804b05b6039401a833900fa3ca403a8507089201cc004812f065e060a03ec32f0415012e19688bd009601f408c816f065e1dd203ec04b026e0cb40018539025a01ac03e807f241649b42fa407f800a000c29c832d009604b409b80b100d622f403e93e5233a129403f814f04064f2c8ca82a522665204191893505561a4203fc5f504023e8203ec00527660952037c0ad016204dc25284b70b364e9c7d0810b0d5e038c13082c080d714e409680ad016222f4252850901d64ca4b2b8b8903d21b4c48c810b073e1ddc0f381ca80970b6c19688bd000600240258507264e039408c803506723ca403680fc809711ac0254067a73e05aa025c07505b6000c29c829b0a65000e025800300ce499c033804b0006541c41387e3111a479452540678006019ca83881b104e26143f19357111a091c8f28a4c80cf091c03340698a161c9a033c00323ca54a458a4003800a399c02582db065e019caf68003048e01a455b8b150e6a3b2403589c721da0d14523406b85d222f414a40698df60cbc16d84f922fa48a4b7480ed0d9a01cc4e5828b05d209240e94003abda0cbc02586d916265ba4a2986cd01da2c7407a833706aa000a033c32f2bda29fc53d82472dd22a02025c7090db21b1c0254065a3de41c441193df087e0be494f4063800a046c4528e2501ad018605689190956198a02fd1ef0a1600d401e807f2c3e005402f8f8f0892205437d81e3101a0bac74b94070065013610f84a50a72142445a8f73009a1b4c15140578a1601ec1d080c50012021a02ac0190049011e1ce850b0042001c02081e4804b001437d80ff102a142429c84a5006a04d49929657025a1974808859b008e00e402a802480a300141aa8477006a1cf49d3404b865e098a01fc0b902d500ee0e081b900ba2bea01bc005007500a600288c8803f0014361401b8a121122009c4f728f9001e28582dc800b00a40028013003e0b240038433013622f411281450036184c01b82b9039a2344042803502f6155c0aa8676806f004c0148005003e0b24219837f06fa001c04d82250036184c0a288bd0572234404582a90a4205ec05e84d9006d006e002801f0592) (ReplayFast.packedGroup 6 0x4ee40a988710b2a2e1418287fd0c161834303840b10222b0c01b80268017129c03d8013001601a428484a5000628c402e8a6700fa11244d682df185a1c847a7864c80bb001403d800b0006017456b8ab901ee0b2c3788129209e0d34561887b004242643e782650a064904086407d801603ac45e801300d21b4c28486d10a72000c02e8ad70e6a247417480cd0382278c0df81f5003a058c2a28297065203bc08c8033126a1c2a03dc005001601a4001805d15ae1cd448e8ab900ea00845618a31006604a419c802514cd01a6002800300162b2c1cd88050ffe017456b8ab9146224945618021059e01d41b88c43001230fa02ec247001700140018ab900261af456a803f159614d40058a671e4a216482a805d000a14e425290c10392045c0a3815501e6255c3b8405d80261af40018ad51e4a215c4c28ad7209e28c2005c4a700ba000c56a800b06aa265456b400b80160174001803f159601a4028850700ea0ca418f4069800600d456a850500261af456b9145187a35a443d81052739002e002805d000600fc5658539094a247400c816b042600d40058ad701f602c439a893500650176002800301fe00fc5658539094a2b5448e8ab9067200d40058135016202e402e821301f62b5c49a81df158643ec518405d800a000c55c853515aa141417090c1057a21c426b86e50f3e42bc56b804b8a0e014201fc4ad00631b64009c003002600c42fd8003002600c456586cd245203b40b5816f1ae900c60018013123a14e401f803100da01d40398507135a3e24840826101de129c00488bd010e0e84331816f13b100fe009800305960b7c1708a67135a5b1c56a40318006004c01880e5007e49c445a84f115aa1b1c01a82d70672299c883835515ad00fe002803101e203940018013157214d41b7803f020e1e6c3fc90550096189c19980a922021032025c01d001212e407784a5006a04c424c80050006078c277839d0782077c621403f800a00e4014800500060b3c1b7801315720b9c3fd84090012310c08c80e923dd00c60028539000613247c4836f0a0e0b3c09680a305ce1e4406a40138a5e004c03a805d0a7200c48729167088100c6002805d0096004c018803f00ea000c1678c43001222d478e405d800a01740258013006200fc03a8003059e13fc29790f1103e42648738069058e5564072810900f636d445e910c80d3001403a8003059e3c5c22080f700d2298203dc00500ea426427f800322aa042408380f705aa01a61b88a6480bb00140098031007e007403a84ff000614bc878881f21320172025c005002600c401f807509fe000c29790f1103e4264025801d00bb42ac53088b314ca4ecc45a80e51e3a041a025c005009600c4009807500060b3c27f852f21e2207c84c90ab0f5a2c94872844114ca03941b793a28097004c018803f23de22f402e80750a5e012c034827f03720b1c87280e504a901a600991ef035a004c8f7803100ea14bc0d487291e3a4394762828504cd018e53090a71455012e27f852f21e2209c3cb80130146521a01fc00500ea13fc0018001044228ac53090a70656426c55f81ed157900c6009803100c601d4297803f23de012a031c00500ea000c16784ff0a5e43c441387970152033c05c95b702d500fe00980750a5e00fc025cc4f04ca09e414290e4807f22f401f8005002601d400182cf09fe14bc878881f2132439c24c825501ca00d401e8109053a43cc01d403f802622f401f820701fe05340a78afb03f603040b5813506723a44002807500060b3c27f852f21e2207c84c90e72ba2429429c84d70776491c56e403f800a00c40098879009600fa02ec05d0326067457d803d2ab1012e002807500060b3c62180a9006e331a01fc005002621e400182cf117a3a02018c0050006244c487801300ea0b3c27f852f21e2209c3cb881f2132439c40d8985145600c455f807f01fe00fc55e94bf01aa02e4051813502d60ce48f195ff09ae134c37586ef0c8a195485183b9076e03942de804b087e070a01fd1710476431a018c0050006004c03a82cf09fe14bc87888270f2e20742ea835520e200d405c80cf014604b429c801e802700140018013007e077c24282f901e61494018912d14c100fe2978013007e059438183fd06aa41c4803816f03ae1cfc2e58063022500fe00982ad000600c4009803f245e29aa018c013006200fe37b850b01661c9a018c4ff0a5e43c440f90992cda00140098069276600c403d803f029e05540ed8093049501ee0028069276613fc001852f21e2207482a85d52ba24ee400f4069851e0bbcaac403f800a13fc00193b32ba24e7a018c4ff000614bc878881f213251e440c89b1224626aa013c15b0711004e27f852f21e2207c40c80311f860014009803107d213fc001852f21e220742ea87f90736009c55e801b159e12140ad850724e23c04137836f2d11009e00284ff000614bc878881d0baa0e6c0098031007e04dc290850b01663fac17480690a52009c55a86c3073a0a9c012406989fe000c29790f1103e4264517898f2cae0394884402780260fa427f852f21e220743fc84852baa17541cd8031007e14a400286fb0a161494290800301fe13bc1ce8de91582009c14f403f826e535427f80030a5e43c440e85d5073600fc853852914c629ac53283f50042142cb2b811500f6)) (q (ReplayFast.packedGroup 6 0xa04cd4b7000502560018005031d024e9b7800281230014893408f800a4f4a046c1810005022e002817700050226001800502e5021e0028171000502167d7800281074464001407f8006001496b407da46a000a03dc7f3000501ce387800280e30014895406f82be000a035cf69000501a6002873080cf052c0014065a58e000a031c649000501862e0800280bf171c001405d8ca2000a02dc67b00050166310800280af187c0014055800a3f7c001404f800a2afa026c005156d012e0028abc808f00145304041800a2ae201fc681000500ee24180028067121c0014031891e000a016c0e10005009e3428002804b3f6c00140238d12000a00dc0051455004e0018005002609a400d822b00430ccc0a9401b865a004e00180050036004c247848d090e11ac01084c700462ae45398aff073a0b4407b850b0dee28fc1a0888d02ba1f744de90990be6015c1ee8087008201b4030810f1e5213e407286cf156d008600180050036123c2438ab914e63d7c51f401b80260014001848f090e2ae400d8165064e0d54128401b800a28fc55c833d02c9004e0018005091e121c5808013000a2ae41a28a3e8027000c002848f090e2ae4580801315fe010ca4b401380060014243848f1572123428580130be60eb4a948a72802700140018487091e2ae44de801314e64d5c1a1810280270014001848d0a16131c1ce86fb01fe13bc0648b78801702dc00140078a0e4c9a001c005005a008400584ff0006004c00380628027004c35e800b09fe000c016904d00420092003c0070036004c35e800b09fe000c29790f1103a415401694e706661cd401080eb103e426440d89850a72142401384c301ca00d41698339141e450c95b84d714c6428c15f4027800a04dc003801b00261cc4013402d800a002c00986bd209a006c12381370042001c27f80030a5e43c440e8f6714da2afc5688af9090a493429c86d10da603946398027801201aa012ca65214e28ba010c01b026e091c00584ff00261af4001904d004a00845684025800a002c00986bd209a006c09b800705d21bec07584ff000614bc878881d004a2adc5178485249a4e7c43e88bd02d6086456080c1017e546ca9580470fca00ea012c01b026e002c27f80130d7a0086012939f0031001e002800b09fe000c00d852f21e2207482a80130d7a001c447802111c6091c4d994e70652015440440218036001c00584ff0006091c4d990a7131d001e002800b09fe000c00d852f21e2207c84c881d00261af4a3c802114c21214926800714ca14e4284844905d6442407292ad00124c92003c005001613fc001801b0a5e43c440f909928f20084530848500261af403988270f2e2bc481d836f000e298c9a08a0e80430014039800b0006006c2978013048e1bec07f802d00fe009c167839d0042001c40a8058804f009c005402d80161214039802789fe14bc87888270f2e457400584ff00261af4033401b800a000c005801b090a2af401882cf0a0e004c35e852f272248bc8d980e514c2227c00c818880370014018800b09fe004c35e8003227e207c40c801b1ee22af48de91851e462afc839804b14c1006e005913f103e206440e87f9006214e425280130d7a14b400d939105c203948c2812d20e6028c283889f264e46541b784070059006e002800b0a5a44fc40e9055006214e425280130d7a000c82f924d004e072400d4027806204dc013816b003205bc060816d01f6198a013c00b227e207c84c80031e3a29ac07b9479288241cc4d8806d04c2141c0ad84e48037006c56e400b800a002c03680031572004c35e8027159614c407697030baa21640278ad505c2461440340278006013456a800500261b4c29c8027007e02c405680330016000c48e88e502324c94267800903c1013601f800b00da000c48e80130d7a1414170811922be299c518804d15ae1b948de8857130a478c0b580fb00e10136002803300061c2400986bd001601b429c891d007e009c05680b10232457c53388e5030a1f24032919d049a220a01fc00b00da004c35e8003009a2b5401f8acb0a7204b4072803502de0b848af8339020e299c3cc907102d626148618ad6807f013401f4059800a4762026c003009a2b2c027c00509f2000c019800b00da247455c80130d7a5c0c914880b101e17fc3c1884f14ce1bec0b580c1017e229c02384d5059e40ca026c0050066009c00580130a7204b4398805f000e22f4075804c806700140198013009e091c36c84a50a72141c028807b0391013e0018ad70006020c002803300062b0c55c804f00ba28c2019c069004e002c0588afb00b2016c09a806f006601ea037c005004e000c00580b115f6016455c8ac300da028c27a8acb0a7212940b581c914ce2b5c19f8a30809f01a402780330031013e01380b10006247405688e5026a00d400580130a72141c01284c3009e00240374033800600ca034c003158601f40428069159614e4096803500670ce41aa8ad70e7600ca042c027000600640b68083959601a6076806880fb001401380031572004c533807b146204a456b824102aa05b203dc0050006299c1658ab9056a091c9188ad480d300140018ab90a6213e456183eb03be002c03680130d7a48544e6880509aa1ffc22280bb146101760948a66804f00140018ab90c4e002c00986bd0666) (q (ReplayFast.packedGroup 6 0x2c07d8075006605bc0608c431ada47bc00f8afb029a1612005c00d0016030c01980171d02004428580211462006c06b80cb08ae05aa010c00d002200cc29684ff2502207482a80570e6a1d3407186bd0b7a0dd2005c00d0066015c29a800b0e6a000428585f30e521cbc35e86e10e9a219c43889851312035489f8a30803f003407080bb015200dc666400787c657bc0039180803700345338a31209e01740464017801a00cc3ab80f90172019477f4011801600363c08001001a010401880110d7a1b3408f8729009a03c445a807101221b02008c041006213fc2a485d7001a0104018852f0a92206c40e898520aa417c04d8011008e07b4027904f00350046000800d0df6007c81b86430a121b4c39780190576177c10d400d808200c4297804b09fa569440d881d103e261482a88190d8e3c8c8608073008e0594056400b8f02002c000805715aa00cc1708ec101c23ae400480110a72019c006401195aa2b2c04386c8801700040058011002e008429a803b2b4a207482a881b130a13f440f881900e6024c51b8205019e02f4040816502aa076c33580bf1bf60a4450740218d8e004200bc03b002213f402b93168023002c00840139fda046c7464011807614d402b8a3520ca02cc410884d004e19141028a55065e0362005c03b001644fcaf6803b00ae20744109055109a009c068864515ba0814194807c8017015c01d85352b4a2084426800b01fa207482a8001010a033406880990c8a018c2de80610022081404990550ff214d402b892d1252004c35e88a100f61d3405387370aaa1f9c1bb84ad0db1004e494892d20aa1fe429a80570d8e493403d874d1d223c2c39b820f0aaa1afc46940118b7a14d401d95a5103a415427e80570e7202ac9ca874d0d7a1b1438680111cc23ae4107800911a64fd475b400b80be008a000c017000203840104001802e0004003800b008a022c0098025032237546e386c70d9a0024006849900560cbc5678f1101be57bc174963d009214aa012c0070002005c0058043008a022c0128059001201440168179035e065c017826302fe100a017c4990afe00bc1418f111c0a313c1478b0c80b3001c0098f01050609ba028c049035e03ec07a404981f647bc07a402d805a02bc17984dd0a5501160a990d71e15010e005800704163a441418d9a804b3c1c13582831b99002e0038025008616641058e9116f2002c1428d5a80870094022403f835247ba016c3d7015d005e003861b008a005c012c1a30185005e0038001005a186c02280250186186c1128059002e00fc2118009008a05e40d781830e96058406d806a804b186c0128016805b0164003861b0002005c01f8423001201140168043015e06bc08c802f0f75010e00380010c36005c01680450186186c00b803f084601640048045035e0f8c1ce80f8805b186c01f842300b200240068057005a142c17980c902f21d746ea402d8c36009601f80fb0845003693880fb0a0d000600380010c36010c022400b823a0292000c00700023c2c13180950116028c2c6860d0c120032000c0070016025404580a30b1a18343048001001b04dc194809d00ee0a74788825b005e00340d58fbe8017054c14182851ba230846b84007800e163c016800b0362467401240438362030a005c02d0db2001c2c7919d01e6141c29c8025035603bc92a808903ba025c8e58fbb01ce046406283bf1231001e003800b0b9610fc0168f9f0db1002e0168e1701121b648ce93e5094a12f41778013006a014400c82a70016061c0018527089a03e2003c119005a022400389f10236224a003c02d0db2022402d8007013e06bc07a859b1f42465400080430091001e07d8009000d012604f81fd0a9e0122033c595010e1294052405b85e600b60828001011e1c84016806900f2040c38d872300b6185c08380ed044a03a4033859b01ee0024325405b80d200b438d872300b6041e09e80c280b71c8402d40e981da1c84083408f8e4200b403480790206023c08d810680b703a41408dcd1ba6016c6e84103826e1c8439193290a7204b4369811b0012042c00984751b66000a03cc02d035e030a034c7230e3600b4081806901c201e2034c02d00d21c8406181af020f03fc07a402d805a04162ca808b2a36555c06ec539014900b601688930e42027c01680f9044e02c409b871b0e461c845bc81dd012e0d8c2298918805b227400e87211f1604143918363264e185c2a280dd0e420d8c39183e3073a00b2082cf8b0e4201a431a83b101ff03ec07f4103827a5262080c59500a90236867808480ff165c046807f071103fe07c8009073a14aa001c399000500460be8002800b0014008409f800a027c0014043800a010c00140fd8b7e000a01cc005007103ee0028301000503e6001800505fd03de002838c81eb044400140f385ea000a077c003000a0ada076c005055e000a075c003000a0852074cc110005039e00180050519038e5cf800281c30014134800281b33b6c00140d7a38a000a06ad1e7000503463a88002819f091400140cdaa62000a065d6b1000503260028898818f3d1c00140c58466000a061c0c9000502fe11680028177000c002822a81735b7c00140b78006001410640b583ee000a059d173000502b600288ea81573d2400140a5800600140f540a3800a0754001409ba8fe) (ReplayFast.packedGroup 4 0x1e040508003001600040b28ad680030034001801114ce17ec02b80010a72142405b82cb1d81000e006852d000a20ec410884d001e000c00886f70c3600ec0b48645004d001600780050146004428580030dee0404000872c800b003c00180110dee181c0b44003801a003c30d803b0022002c0098003000a4ca456891cd104e20843cb884d0012005400385bd0045001e008850b000e01b41e280f922ba05d200ac10101d60952004c00d0076002c0098011000a4ca45688003001e35b477984af1e020404303860b1dfe0e240634005801a000c00780e10c3600ec005836f0012001456891cd103a01fc3fc846f159100162cb800501b9000e0068013001e038401d80150052002400180b10d9d005600680130022002c9948ad122c20dc481d82850805004e00680e5001600d400c8a6d1ece2be2007c00d001e02ec009400f801a003c78c8821109a209c3cb803b0022002c00a8a3700ae033474680850b7a030c07f806d0332034c11c8e00802b07b4008400f81060032001c053003a03dc2ab85910b2e089403780028017005c00d800b00ea1d5c00680fb0066310c5d5800f003e35b408e8119007a04e400a83a524c23d2c05a805500722c0a00fc00d01f600cc13782770b0a00fc75c401b801a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35741 : (runProg 6 (evenMask 217) (s35741,get4 s35741 0) p35741).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3955 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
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
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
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
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6561 := (m.poolC false [27, 57] [40] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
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
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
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
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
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
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h24 h26 h62 h64 h76 h78 h79 h80 h87 h90 h126 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u96 := (R u80 (R u79 (R u78 Z806 78) 79) 80)
  have u112 := (R u80 (R u79 (R u78 Z807 78) 79) 80)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u107 (R u79 Z2421 79) 107) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u79 (R u78 Z648 78) 79) 109)
  have good : Claims4 f s35741 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3684,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1126,(R Z5494 u112 112),Z1126,Z1126⟩,⟨Z1959,Z6811,Z1959,Z1959⟩,⟨(R u49 Z2682 49),(R (R Z7563 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3886,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u26 Z1324 26),(R Z5701 u112 112),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u8 Z2062 8),(R (R Z6958 u64 64) u128 128),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2852,(R (R (R Z7677 u24 24) u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨(R u107 Z558 107),(R Z4536 u112 112),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1487,(R Z5831 u112 112),Z1487,Z1487⟩,⟨(R u43 Z2250 43),(R Z7111 u24 24),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u107 Z3042 107),(R (R Z7842 u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z997,Z5318,Z997,Z997⟩,⟨Z1771,Z6526,Z1771,Z1771⟩,⟨(R u49 Z2527 49),Z7414,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3761,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1144,(R (R Z5537 u87 87) u112 112),Z1144,Z1144⟩,⟨Z1983,Z6830,Z1983,Z1983⟩,⟨(R u62 Z2749 62),Z7593,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R Z244 u77 77),(R Z4329 u96 96),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1389,(R Z5744 u112 112),Z1389,Z1389⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6978 u24 24),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2888 u128 128),(R (R Z7722 u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R Z4574 u96 96),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨Z1519,Z5962,Z1519,Z1519⟩,⟨(R u109 Z2322 109),(R (R Z7157 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3093⟩,⟨⟨Z1025,Z5367,Z1025,Z1025⟩,⟨(R u107 Z1819 107),(R (R Z6626 u64 64) u128 128),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2575,Z7442,Z2575,Z2575⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3816,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1250 u72 72) u87 87),(R Z5566 u87 87),(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨Z2015,Z6869,Z2015,Z2015⟩,⟨(R Z2785 u126 126),(R (R Z7626 u64 64) u128 128),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4384 u87 87) u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1410,(R Z5768 u96 96),Z1410,Z1410⟩,⟨Z2202,Z7022,Z2202,Z2202⟩,⟨(R u62 (R u26 Z2953 26) 62),(R (R Z7765 u64 64) u128 128),(R u62 (R u26 Z2953 26) 62),(R u62 (R u26 Z2953 26) 62)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4628,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1577,Z6094,Z1577,Z1577⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7200,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R u109 Z3147 109)⟩,⟨⟨Z1041,Z5394,Z1041,Z1041⟩,⟨Z1867,(R Z6719 u24 24),Z1867,Z1867⟩,⟨Z2639,Z7474,Z2639,Z2639⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3864,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u26 Z1308 26),(R Z5664 u96 96),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R Z2043 u111 111),Z6898,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2816,(R (R (R Z7651 u24 24) u64 64) u128 128),Z2816,Z2816⟩⟩,⟨⟨(R u65 Z446 65),Z4484,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 (R u12 Z1429 12) 26),(R Z5791 u112 112),(R u26 (R u12 Z1429 12) 26),(R u26 (R u12 Z1429 12) 26)⟩,⟨(R u107 Z2230 107),Z7079,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2999,(R (R Z7793 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z958,Z4692,Z958,Z958⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),Z6366,(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2511 113),Z7255,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3248⟩,⟨⟨(R Z1094 u87 87),(R Z5459 u112 112),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1886,Z6750,Z1886,Z1886⟩,⟨Z2664,(R Z7502 u24 24),Z2664,Z2664⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3710,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1131,(R Z5499 u112 112),Z1131,Z1131⟩,⟨Z1966,(R (R Z6817 u64 64) u128 128),Z1966,Z1966⟩,⟨(R u113 Z2712 113),(R Z7568 u24 24),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),(R Z4258 u87 87),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R u26 Z1328 26),(R Z5711 u96 96),(R u26 Z1328 26),(R u26 Z1328 26)⟩,⟨Z2066,Z6964,Z2066,Z2066⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z7682 u24 24),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4552,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1497,Z5842,Z1497,Z1497⟩,⟨(R u107 Z2271 107),(R Z7115 u24 24),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3052,(R (R Z7850 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z1004,Z5323,Z1004,Z1004⟩,⟨Z1775,Z6554,Z1775,Z1775⟩,⟨(R u49 Z2531 49),Z7420,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3765,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1159,(R (R Z5542 u87 87) u96 96),Z1159,Z1159⟩,⟨Z1987,(R (R Z6838 u64 64) u128 128),Z1987,Z1987⟩,⟨Z2757,Z7601,Z2757,Z2757⟩⟩,⟨⟨(R u8 Z263 8),Z4340,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1393,(R Z5754 u96 96),Z1393,Z1393⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6991 u64 64) u128 128),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2892 u128 128),(R (R Z7732 u64 64) u128 128),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u78 Z716 78),(R Z4585 u96 96),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u62 (R u26 Z1526 26) 62),(R (R Z6026 u64 64) u128 128),(R u62 (R u26 Z1526 26) 62),(R u62 (R u26 Z1526 26) 62)⟩,⟨Z2329,(R (R Z7162 u64 64) u128 128),Z2329,Z2329⟩,(R Z3100 u128 128)⟩,⟨⟨Z1029,(R Z5375 u96 96),Z1029,Z1029⟩,⟨Z1833,(R (R Z6669 u64 64) u128 128),Z1833,Z1833⟩,⟨(R u113 Z2602 113),(R (R Z7452 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3825,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1254,(R Z5573 u87 87),Z1254,Z1254⟩,⟨Z2021,Z6878,Z2021,Z2021⟩,⟨Z2791,(R (R Z7631 u64 64) u128 128),Z2791,Z2791⟩⟩,⟨⟨(R u8 Z360 8),(R Z4400 u87 87),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u26 Z1414 26),(R Z5773 u96 96),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨Z2206,Z7027,Z2206,Z2206⟩,⟨(R u26 Z2962 26),Z7776,(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨Z883,Z4640,Z883,Z883⟩,⟨Z1585,Z6178,Z1585,Z1585⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7215 u24 24),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R u62 Z3163 62)⟩,⟨⟨Z1057,Z5407,Z1057,Z1057⟩,⟨Z1874,Z6727,Z1874,Z1874⟩,⟨Z2647,Z7479,Z2647,Z2647⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3874,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u26 Z1312 26),(R Z5668 u96 96),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R Z2048 u111 111),Z6910,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2827,(R Z7657 u24 24),Z2827,Z2827⟩⟩,⟨⟨(R u12 Z463 12),(R Z4496 u112 112),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨Z1448,(R Z5802 u112 112),Z1448,Z1448⟩,⟨(R u107 Z2238 107),Z7090,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u43 Z3009 43),(R (R Z7807 u64 64) u128 128),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z971,(R Z4696 u112 112),Z971,Z971⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z6446 u64 64) u128 128),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2515 113),(R (R Z7271 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R (R Z3258 u111 111) u128 128)⟩,⟨⟨Z1102,(R Z5467 u96 96),Z1102,Z1102⟩,⟨Z1890,Z6782,Z1890,Z1890⟩,⟨Z2669,(R Z7509 u24 24),Z2669,Z2669⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3716,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1135,(R Z5526 u87 87),Z1135,Z1135⟩,⟨Z1970,(R Z6821 u24 24),Z1970,Z1970⟩,⟨(R u113 Z2719 113),(R Z7573 u24 24),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4276 u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1365,(R Z5716 u96 96),Z1365,Z1365⟩,⟨Z2076,(R (R Z6970 u64 64) u128 128),Z2076,Z2076⟩,⟨Z2872,(R (R (R Z7687 u24 24) u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z4558 u96 96),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨Z1505,(R Z5853 u112 112),Z1505,Z1505⟩,⟨(R u45 Z2300 45),Z7131,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3074 u64 64)⟩,⟨⟨Z1017,(R Z5331 u87 87),Z1017,Z1017⟩,⟨Z1780,Z6578,Z1780,Z1780⟩,⟨(R u113 Z2551 113),(R Z7425 u24 24),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3394⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3774,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1163,(R (R (R Z5546 u87 87) u96 96) u112 112),Z1163,Z1163⟩,⟨Z1991,Z6849,Z1991,Z1991⟩,⟨Z2772,Z7612,Z2772,Z2772⟩⟩,⟨⟨(R u78 Z290 78),(R Z4350 u112 112),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1398,(R Z5758 u96 96),Z1398,Z1398⟩,⟨Z2176,Z6998,Z2176,Z2176⟩,⟨(R u113 Z2924 113),Z7739,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u80 (R u79 Z756 79) 80),Z4589,(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨(R u62 Z1534 62),(R Z6054 u24 24),(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨(R u45 Z2334 45),Z7167,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3104 u128 128)⟩,⟨⟨Z1033,(R Z5379 u96 96),Z1033,Z1033⟩,⟨Z1850,(R (R Z6686 u64 64) u128 128),Z1850,Z1850⟩,⟨(R u113 Z2612 113),Z7457,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3498⟩⟩,⟨⟨⟨Z88,Z3831,Z88,Z88⟩,⟨Z1293,(R (R Z5578 u87 87) u112 112),Z1293,Z1293⟩,⟨Z2026,Z6886,Z2026,Z2026⟩,⟨Z2796,(R Z7639 u24 24),Z2796,Z2796⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),(R Z4412 u87 87),(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨(R u12 Z1419 12),(R Z5778 u96 96),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u43 Z2216 43),(R (R Z7036 u64 64) u128 128),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2975,Z7783,Z2975,Z2975⟩⟩,⟨⟨(R Z930 u90 90),(R Z4656 u112 112),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1611,Z6206,Z1611,Z1611⟩,⟨(R u49 Z2497 49),(R Z7231 u24 24),(R u49 Z2497 49),(R u49 Z2497 49)⟩,(R (R u62 Z3181 62) u64 64)⟩,⟨⟨Z1067,(R Z5425 u87 87),Z1067,Z1067⟩,⟨Z1878,Z6734,Z1878,Z1878⟩,⟨Z2651,(R (R Z7485 u64 64) u128 128),Z2651,Z2651⟩,Z3589⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3878,(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨(R u26 Z1316 26),(R Z5675 u112 112),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u8 Z2053 8),Z6937,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R Z2836 u87 87),(R Z7667 u24 24),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u78 Z503 78),(R Z4514 u96 96),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R (R Z1464 u76 76) u96 96),(R Z5818 u112 112),(R (R Z1464 u76 76) u96 96),(R (R Z1464 u76 76) u96 96)⟩,⟨Z2242,Z7098,Z2242,Z2242⟩,⟨(R u43 Z3018 43),(R (R Z7817 u64 64) u128 128),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z984 u87 87),(R Z4708 u112 112),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1742,(R Z6470 u24 24),Z1742,Z1742⟩,⟨(R u113 Z2519 113),(R (R Z7289 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,(R Z3263 u111 111)⟩,⟨⟨Z1112,(R Z5472 u96 96),Z1112,Z1112⟩,⟨(R u109 Z1925 109),Z6788,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2673,(R (R Z7530 u64 64) u128 128),Z2673,Z2673⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3756,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1139,(R (R Z5532 u87 87) u96 96),Z1139,Z1139⟩,⟨Z1979,(R Z6825 u24 24),Z1979,Z1979⟩,⟨Z2731,(R (R (R Z7577 u24 24) u64 64) u128 128),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z227 65),Z4300,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1383,Z5732,Z1383,Z1383⟩,⟨(R (R Z2097 u72 72) u112 112),(R Z6974 u24 24),(R (R Z2097 u72 72) u112 112),(R (R Z2097 u72 72) u112 112)⟩,⟨Z2879,Z7703,Z2879,Z2879⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R Z4566 u96 96),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R Z1515 u77 77),(R Z5863 u112 112),(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨(R u45 Z2312 45),Z7139,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3080⟩,⟨⟨Z1021,(R Z5358 u112 112),Z1021,Z1021⟩,⟨(R u43 Z1789 43),Z6594,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2555 113),(R Z7432 u24 24),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3799,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1167,(R Z5551 u87 87),Z1167,Z1167⟩,⟨Z1995,Z6854,Z1995,Z1995⟩,⟨(R Z2781 u126 126),Z7618,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z300,Z4368,Z300,Z300⟩,⟨Z1404,(R (R Z5763 u96 96) u112 112),Z1404,Z1404⟩,⟨Z2196,Z7006,Z2196,Z2196⟩,⟨(R u113 Z2937 113),(R (R Z7758 u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4604 u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1572,Z6070,Z1572,Z1572⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z7190 u24 24),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(R u62 (R u45 Z3115 45) 62)⟩,⟨⟨Z1037,(R Z5385 u112 112),Z1037,Z1037⟩,⟨Z1862,(R (R Z6710 u64 64) u128 128),Z1862,Z1862⟩,⟨(R u113 Z2617 113),(R (R Z7467 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3859,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1302 u90 90),(R Z5658 u112 112),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2034,Z6892,Z2034,Z2034⟩,⟨Z2808,(R Z7646 u24 24),Z2808,Z2808⟩⟩,⟨⟨(R u1 Z414 1),(R Z4473 u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 Z1424 26),(R Z5783 u96 96),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u43 Z2225 43),(R Z7070 u24 24),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R (R Z2995 u90 90) u126 126),Z7787,(R (R Z2995 u90 90) u126 126),(R (R Z2995 u90 90) u126 126)⟩⟩,⟨⟨(R Z934 u90 90),(R Z4676 u112 112),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1626,Z6294,Z1626,Z1626⟩,⟨(R u113 Z2507 113),(R Z7236 u24 24),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z1089 u87 87),(R Z5449 u112 112),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1882,Z6743,Z1882,Z1882⟩,⟨Z2659,Z7490,Z2659,Z2659⟩,Z3614⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3882,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u26 Z1320 26),(R Z5688 u112 112),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R u8 Z2058 8),(R (R Z6945 u64 64) u128 128),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2840,(R Z7673 u24 24),Z2840,Z2840⟩⟩,⟨⟨(R u107 (R u79 Z551 79) 107),Z4524,(R u107 (R u79 Z551 79) 107),(R u107 (R u79 Z551 79) 107)⟩,⟨Z1468,Z5825,Z1468,Z1468⟩,⟨(R u43 (R u12 Z2246 12) 43),Z7104,(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨(R u107 Z3033 107),(R (R Z7832 u64 64) u128 128),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z989,(R Z5313 u87 87),Z989,Z989⟩,⟨Z1756,(R (R (R Z6490 u24 24) u64 64) u128 128),Z1756,Z1756⟩,⟨(R u49 Z2523 49),(R Z7399 u24 24),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3322⟩,⟨⟨Z1122,(R Z5483 u112 112),Z1122,Z1122⟩,⟨Z1943,Z6793,Z1943,Z1943⟩,⟨Z2677,Z7552,Z2677,Z2677⟩,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3686,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1127,Z5495,Z1127,Z1127⟩,⟨Z1962,Z6812,Z1962,Z1962⟩,⟨(R u49 Z2688 49),(R (R Z7565 u64 64) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z190 u72 72),(R Z3955 u112 112),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u26 Z1325 26),(R Z5708 u96 96),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2063,(R Z6959 u24 24),Z2063,Z2063⟩,⟨(R Z2861 u64 64),(R Z7678 u24 24),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u12 Z573 12),Z4540,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1488,Z5836,Z1488,Z1488⟩,⟨(R u43 (R u12 Z2251 12) 43),(R Z7112 u24 24),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨(R u107 Z3044 107),(R (R Z7845 u64 64) u128 128),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z998,Z5320,Z998,Z998⟩,⟨Z1772,(R (R Z6530 u64 64) u128 128),Z1772,Z1772⟩,⟨(R u49 Z2528 49),Z7417,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3762,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1145,(R Z5538 u87 87),Z1145,Z1145⟩,⟨Z1984,Z6834,Z1984,Z1984⟩,⟨Z2750,(R (R Z7596 u64 64) u128 128),Z2750,Z2750⟩⟩,⟨⟨Z247,(R Z4330 u96 96),Z247,Z247⟩,⟨Z1390,(R Z5746 u112 112),Z1390,Z1390⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6979 u24 24),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2889,(R (R Z7726 u64 64) u128 128),Z2889,Z2889⟩⟩,⟨⟨(R u80 (R u78 Z713 78) 80),(R Z4576 u96 96),(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨(R u26 Z1520 26),Z5994,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u109 Z2323 109),Z7158,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3094⟩,⟨⟨Z1026,(R Z5368 u112 112),Z1026,Z1026⟩,⟨(R u107 Z1827 107),Z6638,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2576 49),(R (R Z7443 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3817,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1251 u72 72) u87 87) u96 96),(R (R Z5567 u87 87) u112 112),(R (R (R Z1251 u72 72) u87 87) u96 96),(R (R (R Z1251 u72 72) u87 87) u96 96)⟩,⟨Z2017,(R (R Z6873 u64 64) u128 128),Z2017,Z2017⟩,⟨(R Z2786 u126 126),Z7627,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4388 u87 87),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1411,(R (R Z5769 u96 96) u112 112),Z1411,Z1411⟩,⟨Z2203,Z7023,Z2203,Z2203⟩,⟨(R u26 Z2956 26),(R (R Z7767 u64 64) u128 128),(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4630 u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1579,(R (R Z6098 u64 64) u128 128),Z1579,Z1579⟩,⟨(R Z2456 u64 64),(R (R Z7201 u64 64) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R u109 Z3150 109)⟩,⟨⟨Z1044,Z5396,Z1044,Z1044⟩,⟨Z1869,Z6721,Z1869,Z1869⟩,⟨Z2640,Z7475,Z2640,Z2640⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3866,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u26 Z1309 26),(R Z5665 u96 96),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R Z2044 u111 111),(R (R Z6900 u64 64) u128 128),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2818,(R Z7654 u24 24),Z2818,Z2818⟩⟩,⟨⟨(R Z455 u77 77),Z4488,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u12 Z1430 12),Z5792,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u107 Z2232 107),(R (R Z7081 u64 64) u128 128),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u43 Z3002 43),(R (R Z7795 u64 64) u128 128),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z959,(R Z4693 u112 112),Z959,Z959⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z6386,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2512 113),(R (R Z7256 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3250⟩,⟨⟨Z1095,(R Z5464 u96 96),Z1095,Z1095⟩,⟨Z1887,(R Z6752 u24 24),Z1887,Z1887⟩,⟨Z2665,(R Z7506 u24 24),Z2665,Z2665⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3712,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1132,(R Z5500 u112 112),Z1132,Z1132⟩,⟨Z1967,(R Z6818 u24 24),Z1967,Z1967⟩,⟨(R u113 Z2713 113),(R Z7569 u24 24),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z194,(R Z4260 u87 87),Z194,Z194⟩,⟨(R u26 Z1330 26),(R (R Z5712 u96 96) u112 112),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨(R u8 Z2067 8),Z6965,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2867,(R Z7683 u24 24),Z2867,Z2867⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4554 u96 96),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨Z1499,(R Z5843 u112 112),Z1499,Z1499⟩,⟨(R u107 Z2276 107),(R (R (R Z7117 u24 24) u64 64) u128 128),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3054,(R (R Z7851 u64 64) u128 128),Z3054,Z3054⟩⟩,⟨⟨Z1005,Z5324,Z1005,Z1005⟩,⟨Z1777,Z6561,Z1777,Z1777⟩,⟨(R u49 Z2532 49),(R (R Z7422 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3767,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1160,(R (R Z5543 u87 87) u96 96),Z1160,Z1160⟩,⟨Z1988,Z6845,Z1988,Z1988⟩,⟨Z2763,Z7602,Z2763,Z2763⟩⟩,⟨⟨(R Z272 u14 14),Z4344,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1394,(R Z5755 u96 96),Z1394,Z1394⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6992,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2893,Z7733,Z2893,Z2893⟩⟩,⟨⟨(R u78 Z717 78),(R Z4586 u96 96),(R u78 Z717 78),(R u78 Z717 78)⟩,⟨(R u62 Z1528 62),Z6034,(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R u45 Z2330 45),Z7163,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3101 u128 128)⟩,⟨⟨Z1030,(R Z5376 u96 96),Z1030,Z1030⟩,⟨Z1837,(R (R Z6670 u64 64) u128 128),Z1837,Z1837⟩,⟨(R u113 Z2603 113),Z7453,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3826,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u26 Z1255 26),(R Z5574 u87 87),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2022,(R (R Z6880 u64 64) u128 128),Z2022,Z2022⟩,⟨Z2792,(R (R Z7632 u64 64) u128 128),Z2792,Z2792⟩⟩,⟨⟨(R u8 Z366 8),(R (R Z4402 u87 87) u112 112),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u26 (R u12 Z1416 12) 26),(R (R Z5774 u96 96) u112 112),(R u26 (R u12 Z1416 12) 26),(R u26 (R u12 Z1416 12) 26)⟩,⟨(R u43 Z2212 43),(R (R Z7030 u64 64) u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u62 (R u26 Z2964 26) 62),Z7777,(R u62 (R u26 Z2964 26) 62),(R u62 (R u26 Z2964 26) 62)⟩⟩,⟨⟨Z906,Z4646,Z906,Z906⟩,⟨Z1587,(R Z6186 u24 24),Z1587,Z1587⟩,⟨(R u49 Z2490 49),Z7223,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u62 Z3176 62)⟩,⟨⟨Z1063,(R Z5411 u112 112),Z1063,Z1063⟩,⟨Z1875,Z6728,Z1875,Z1875⟩,⟨Z2648,Z7480,Z2648,Z2648⟩,Z3572⟩⟩,⟨⟨⟨Z139,Z3875,Z139,Z139⟩,⟨(R u26 Z1313 26),(R Z5669 u96 96),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2049,(R (R Z6916 u64 64) u128 128),Z2049,Z2049⟩,⟨Z2830,(R (R (R Z7659 u24 24) u64 64) u128 128),Z2830,Z2830⟩⟩,⟨⟨(R u26 Z469 26),Z4504,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R (R (R Z1460 u76 76) u90 90) u96 96),(R Z5807 u112 112),(R (R (R Z1460 u76 76) u90 90) u96 96),(R (R (R Z1460 u76 76) u90 90) u96 96)⟩,⟨(R u107 Z2239 107),Z7091,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u43 Z3011 43),(R (R Z7811 u64 64) u128 128),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z972,(R Z4698 u112 112),Z972,Z972⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6454 u24 24),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2516 113),(R (R Z7277 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R (R Z3260 u111 111) u128 128)⟩,⟨⟨Z1103,(R (R Z5468 u96 96) u112 112),Z1103,Z1103⟩,⟨(R u45 Z1892 45),Z6783,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2670,(R (R (R Z7511 u24 24) u64 64) u128 128),Z2670,Z2670⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3719,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1136,(R (R Z5527 u87 87) u112 112),Z1136,Z1136⟩,⟨Z1972,(R Z6822 u24 24),Z1972,Z1972⟩,⟨(R u113 Z2720 113),(R Z7574 u24 24),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z206 1),Z4280,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1371,(R Z5720 u112 112),Z1371,Z1371⟩,⟨Z2078,(R Z6971 u24 24),Z2078,Z2078⟩,⟨Z2873,Z7688,Z2873,Z2873⟩⟩,⟨⟨(R u45 Z637 45),(R Z4559 u96 96),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1507,(R Z5854 u112 112),Z1507,Z1507⟩,⟨(R u45 Z2301 45),Z7134,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3075 u64 64)⟩,⟨⟨Z1018,(R Z5332 u87 87),Z1018,Z1018⟩,⟨Z1781,Z6582,Z1781,Z1781⟩,⟨(R u113 Z2552 113),(R Z7428 u24 24),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3793,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1164,(R (R Z5547 u87 87) u96 96),Z1164,Z1164⟩,⟨Z1992,Z6850,Z1992,Z1992⟩,⟨Z2773,Z7613,Z2773,Z2773⟩⟩,⟨⟨(R u78 Z291 78),(R Z4352 u112 112),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1399,(R Z5760 u96 96),Z1399,Z1399⟩,⟨Z2177,(R (R Z7000 u64 64) u128 128),Z2177,Z2177⟩,⟨(R u113 Z2928 113),(R (R Z7740 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 (R u79 Z758 79) 80),Z4592,(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨(R u62 (R u26 Z1537 26) 62),Z6058,(R u62 (R u26 Z1537 26) 62),(R u62 (R u26 Z1537 26) 62)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z7169 u64 64) u128 128),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3105⟩,⟨⟨Z1034,(R Z5381 u96 96),Z1034,Z1034⟩,⟨Z1853,Z6694,Z1853,Z1853⟩,⟨(R u113 Z2613 113),Z7458,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3837,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1296,(R (R Z5580 u87 87) u112 112),Z1296,Z1296⟩,⟨Z2028,Z6888,Z2028,Z2028⟩,⟨Z2797,(R Z7641 u24 24),Z2797,Z2797⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),(R Z4420 u87 87),(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1420,(R (R Z5779 u96 96) u112 112),Z1420,Z1420⟩,⟨(R u43 Z2222 43),Z7050,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2986,Z7784,Z2986,Z2986⟩⟩,⟨⟨(R Z931 u90 90),Z4664,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u79 Z1614 79),Z6214,(R u79 Z1614 79),(R u79 Z1614 79)⟩,⟨(R u49 Z2500 49),(R Z7232 u24 24),(R u49 Z2500 49),(R u49 Z2500 49)⟩,(R (R u62 Z3182 62) u64 64)⟩,⟨⟨Z1076,(R (R Z5426 u87 87) u112 112),Z1076,Z1076⟩,⟨Z1879,Z6735,Z1879,Z1879⟩,⟨Z2652,(R (R Z7487 u64 64) u128 128),Z2652,Z2652⟩,Z3591⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z3879,(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨(R u26 Z1317 26),(R Z5682 u112 112),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2054,Z6939,Z2054,Z2054⟩,⟨(R Z2837 u87 87),(R Z7668 u24 24),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4515 u96 96),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R (R (R Z1465 u76 76) u90 90) u96 96),Z5819,(R (R (R Z1465 u76 76) u90 90) u96 96),(R (R (R Z1465 u76 76) u90 90) u96 96)⟩,⟨(R u43 Z2243 43),Z7101,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u43 Z3019 43),(R (R Z7822 u64 64) u128 128),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R Z985 u87 87),Z4712,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1746,(R Z6474 u24 24),Z1746,Z1746⟩,⟨(R u113 Z2520 113),(R (R Z7291 u64 64) u128 128),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3317⟩,⟨⟨Z1113,Z5473,Z1113,Z1113⟩,⟨(R u109 Z1930 109),Z6790,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2674,(R (R Z7538 u64 64) u128 128),Z2674,Z2674⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3758,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1140,(R Z5534 u87 87),Z1140,Z1140⟩,⟨Z1980,(R Z6826 u24 24),Z1980,Z1980⟩,⟨Z2734,Z7584,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z232 65),Z4312,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1385,(R Z5733 u112 112),Z1385,Z1385⟩,⟨(R (R Z2099 u72 72) u112 112),(R Z6975 u24 24),(R (R Z2099 u72 72) u112 112),(R (R Z2099 u72 72) u112 112)⟩,⟨Z2882,(R (R Z7704 u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R Z4568 u96 96),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R Z1516 u77 77),(R Z5865 u112 112),(R Z1516 u77 77),(R Z1516 u77 77)⟩,⟨(R u109 Z2314 109),Z7141,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3082⟩,⟨⟨Z1022,Z5360,Z1022,Z1022⟩,⟨(R u43 Z1801 43),(R (R Z6597 u64 64) u128 128),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2556 113),(R (R (R Z7433 u24 24) u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3800,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1168,(R (R Z5554 u87 87) u112 112),Z1168,Z1168⟩,⟨Z1996,(R (R Z6855 u64 64) u128 128),Z1996,Z1996⟩,⟨(R Z2782 u126 126),Z7619,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u8 Z310 8),(R Z4376 u87 87),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1407,(R Z5764 u96 96),Z1407,Z1407⟩,⟨Z2197,(R (R Z7008 u64 64) u128 128),Z2197,Z2197⟩,⟨Z2942,Z7760,Z2942,Z2942⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4608,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1573,Z6074,Z1573,Z1573⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7192,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(R u45 Z3121 45)⟩,⟨⟨Z1038,Z5389,Z1038,Z1038⟩,⟨Z1863,Z6713,Z1863,Z1863⟩,⟨Z2626,Z7468,Z2626,Z2626⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3860,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1304 u90 90),Z5660,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2035,Z6895,Z2035,Z2035⟩,⟨Z2809,(R Z7647 u24 24),Z2809,Z2809⟩⟩,⟨⟨(R u1 Z417 1),(R Z4474 u96 96),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u26 (R u12 Z1425 12) 26),(R Z5785 u96 96),(R u26 (R u12 Z1425 12) 26),(R u26 (R u12 Z1425 12) 26)⟩,⟨(R u107 Z2226 107),Z7073,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z2996 u90 90),Z7788,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨Z936,Z4680,Z936,Z936⟩,⟨(R (R Z1646 u16 16) u24 24),(R Z6302 u24 24),(R (R Z1646 u16 16) u24 24),(R (R Z1646 u16 16) u24 24)⟩,⟨(R u113 Z2508 113),(R (R (R Z7237 u24 24) u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z1090 u87 87),Z5451,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1883,Z6744,Z1883,Z1883⟩,⟨Z2660,Z7492,Z2660,Z2660⟩,Z3615⟩⟩,⟨⟨⟨Z177,Z3883,Z177,Z177⟩,⟨(R u26 Z1321 26),(R Z5693 u112 112),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u8 Z2059 8),(R Z6947 u24 24),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2841,(R Z7674 u24 24),Z2841,Z2841⟩⟩,⟨⟨(R u107 Z554 107),Z4528,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1471,Z5827,Z1471,Z1471⟩,⟨(R u43 Z2247 43),(R (R Z7106 u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u107 Z3035 107),(R (R Z7836 u64 64) u128 128),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z991,Z5315,Z991,Z991⟩,⟨Z1768,Z6498,Z1768,Z1768⟩,⟨(R u49 Z2524 49),Z7405,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3325⟩,⟨⟨Z1123,Z5484,Z1123,Z1123⟩,⟨Z1953,Z6795,Z1953,Z1953⟩,⟨Z2678,(R (R Z7556 u64 64) u128 128),Z2678,Z2678⟩,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3707,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1128,Z5496,Z1128,Z1128⟩,⟨Z1964,Z6813,Z1964,Z1964⟩,⟨(R u49 Z2694 49),(R (R Z7566 u64 64) u128 128),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z191 u76 76),Z4254,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u26 Z1326 26),(R Z5709 u96 96),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u8 Z2064 8),Z6961,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7679 u24 24),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u12 Z579 12),Z4544,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1489,(R Z5838 u112 112),Z1489,Z1489⟩,⟨(R u43 (R u12 Z2252 12) 43),(R Z7113 u24 24),(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨(R u107 Z3045 107),(R (R Z7847 u64 64) u128 128),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z999,Z5321,Z999,Z999⟩,⟨Z1773,Z6534,Z1773,Z1773⟩,⟨(R u49 Z2529 49),Z7418,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1146,(R Z5539 u87 87),Z1146,Z1146⟩,⟨Z1985,Z6835,Z1985,Z1985⟩,⟨(R u62 Z2751 62),Z7599,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R u8 Z251 8),(R Z4331 u96 96),(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1391,Z5749,Z1391,Z1391⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6980 u24 24),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2890 u128 128),(R (R Z7729 u64 64) u128 128),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u78 Z714 78),(R Z4578 u96 96),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1521,Z6014,Z1521,Z1521⟩,⟨(R u109 Z2325 109),Z7159,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3098⟩,⟨⟨Z1027,(R Z5373 u96 96),Z1027,Z1027⟩,⟨(R u107 Z1828 107),Z6646,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2579 49),Z7444,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3818,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z1252 u72 72) u87 87) u96 96),(R Z5569 u87 87),(R (R (R Z1252 u72 72) u87 87) u96 96),(R (R (R Z1252 u72 72) u87 87) u96 96)⟩,⟨Z2018,Z6875,Z2018,Z2018⟩,⟨Z2787,Z7628,Z2787,Z2787⟩⟩,⟨⟨(R u8 Z354 8),(R Z4392 u87 87),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1412,(R Z5770 u96 96),Z1412,Z1412⟩,⟨Z2204,Z7024,Z2204,Z2204⟩,⟨(R u62 Z2958 62),(R (R Z7768 u64 64) u128 128),(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4632 u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1581,(R Z6122 u24 24),Z1581,Z1581⟩,⟨(R Z2457 u16 16),Z7210,(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R u109 Z3151 109)⟩,⟨⟨Z1045,(R Z5398 u112 112),Z1045,Z1045⟩,⟨Z1870,Z6722,Z1870,Z1870⟩,⟨Z2645,Z7477,Z2645,Z2645⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3868,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u26 Z1310 26),(R Z5666 u96 96),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R Z2046 u111 111),Z6902,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2819,(R Z7655 u24 24),Z2819,Z2819⟩⟩,⟨⟨Z459,Z4492,Z459,Z459⟩,⟨(R u12 Z1432 12),Z5795,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u107 Z2233 107),(R Z7083 u24 24),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u43 Z3005 43),(R (R Z7796 u64 64) u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z960,(R Z4694 u112 112),Z960,Z960⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),Z6394,(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2513 113),Z7263,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3252⟩,⟨⟨Z1100,(R Z5465 u96 96),Z1100,Z1100⟩,⟨Z1888,(R (R Z6763 u64 64) u128 128),Z1888,Z1888⟩,⟨Z2666,(R Z7507 u24 24),Z2666,Z2666⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3713,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1133,(R Z5502 u112 112),Z1133,Z1133⟩,⟨Z1968,(R Z6819 u24 24),Z1968,Z1968⟩,⟨(R u113 Z2714 113),(R Z7571 u24 24),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4272,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u26 Z1333 26),(R Z5713 u96 96),(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨(R u8 Z2068 8),Z6966,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2869,(R (R (R Z7684 u24 24) u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨(R u12 Z589 12),(R Z4556 u96 96),(R u12 Z589 12),(R u12 Z589 12)⟩,⟨Z1501,(R Z5844 u112 112),Z1501,Z1501⟩,⟨(R (R Z2294 u76 76) u112 112),Z7118,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3067,(R (R Z7852 u64 64) u128 128),Z3067,Z3067⟩⟩,⟨⟨Z1009,Z5326,Z1009,Z1009⟩,⟨Z1778,(R (R Z6566 u64 64) u128 128),Z1778,Z1778⟩,⟨(R u113 Z2549 113),(R Z7423 u24 24),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3769,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1161,(R (R Z5544 u87 87) u96 96),Z1161,Z1161⟩,⟨Z1989,(R (R Z6847 u64 64) u128 128),Z1989,Z1989⟩,⟨Z2764,(R (R Z7604 u64 64) u128 128),Z2764,Z2764⟩⟩,⟨⟨(R u78 Z281 78),Z4346,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1395,(R (R Z5756 u96 96) u112 112),Z1395,Z1395⟩,⟨Z2155,Z6995,Z2155,Z2155⟩,⟨Z2916,Z7737,Z2916,Z2916⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R Z4587 u96 96),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u26 Z1530 26),Z6042,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u45 Z2331 45),Z7164,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3102⟩,⟨⟨Z1031,(R (R Z5377 u96 96) u112 112),Z1031,Z1031⟩,⟨Z1847,Z6674,Z1847,Z1847⟩,⟨(R u113 Z2604 113),Z7455,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3829,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u26 Z1258 26),(R Z5576 u87 87),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2023,(R (R Z6882 u64 64) u128 128),Z2023,Z2023⟩,⟨Z2794,(R Z7636 u24 24),Z2794,Z2794⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),(R (R Z4404 u87 87) u112 112),(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨(R u26 Z1417 26),(R Z5775 u96 96),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u43 Z2213 43),(R (R Z7033 u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u62 (R u26 Z2965 26) 62),(R (R Z7781 u64 64) u128 128),(R u62 (R u26 Z2965 26) 62),(R u62 (R u26 Z2965 26) 62)⟩⟩,⟨⟨Z921,Z4648,Z921,Z921⟩,⟨Z1590,Z6194,Z1590,Z1590⟩,⟨(R u49 Z2491 49),(R (R Z7226 u64 64) u128 128),(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R (R u62 Z3179 62) u64 64)⟩,⟨⟨Z1064,(R (R Z5421 u87 87) u96 96),Z1064,Z1064⟩,⟨Z1876,(R (R Z6730 u64 64) u128 128),Z1876,Z1876⟩,⟨Z2649,(R (R Z7482 u64 64) u128 128),Z2649,Z2649⟩,Z3574⟩⟩,⟨⟨⟨Z141,Z3876,Z141,Z141⟩,⟨(R u26 Z1314 26),(R Z5671 u96 96),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2050,Z6933,Z2050,Z2050⟩,⟨Z2834,(R Z7663 u24 24),Z2834,Z2834⟩⟩,⟨⟨(R u26 (R u12 Z475 12) 26),Z4512,(R u26 (R u12 Z475 12) 26),(R u26 (R u12 Z475 12) 26)⟩,⟨(R (R Z1461 u90 90) u96 96),(R Z5808 u112 112),(R (R Z1461 u90 90) u96 96),(R (R Z1461 u90 90) u96 96)⟩,⟨(R u107 Z2240 107),(R (R Z7094 u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u43 Z3015 43),(R (R Z7814 u64 64) u128 128),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z982,(R Z4700 u112 112),Z982,Z982⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6458 u24 24),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2517 113),(R (R Z7282 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R (R Z3261 u111 111) u128 128)⟩,⟨⟨Z1104,(R Z5469 u96 96),Z1104,Z1104⟩,⟨(R u109 Z1918 109),Z6784,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2671,Z7517,Z2671,Z2671⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3722,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1137,(R Z5529 u87 87),Z1137,Z1137⟩,⟨Z1975,(R Z6823 u24 24),Z1975,Z1975⟩,⟨(R u113 Z2725 113),(R Z7575 u24 24),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4282,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1381,(R Z5727 u112 112),Z1381,Z1381⟩,⟨Z2081,(R Z6972 u24 24),Z2081,Z2081⟩,⟨Z2876,Z7695,Z2876,Z2876⟩⟩,⟨⟨(R u45 Z638 45),(R Z4560 u96 96),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1510,(R Z5856 u112 112),Z1510,Z1510⟩,⟨(R u45 Z2309 45),Z7135,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3077 u64 64)⟩,⟨⟨Z1019,(R (R Z5335 u87 87) u112 112),Z1019,Z1019⟩,⟨Z1782,Z6586,Z1782,Z1782⟩,⟨(R u113 Z2553 113),(R Z7429 u24 24),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3397⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3794,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1165,(R (R Z5548 u87 87) u96 96),Z1165,Z1165⟩,⟨Z1993,Z6851,Z1993,Z1993⟩,⟨Z2776,Z7614,Z2776,Z2776⟩⟩,⟨⟨(R u78 Z293 78),Z4356,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1401,(R Z5761 u96 96),Z1401,Z1401⟩,⟨Z2178,Z7003,Z2178,Z2178⟩,⟨(R u113 Z2930 113),(R (R Z7747 u64 64) u128 128),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),Z4600,(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨(R u78 Z1553 78),Z6062,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z7171 u64 64) u128 128),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,(R u62 (R u45 Z3108 45) 62)⟩,⟨⟨Z1035,Z5382,Z1035,Z1035⟩,⟨Z1856,(R (R Z6698 u64 64) u128 128),Z1856,Z1856⟩,⟨(R u113 Z2614 113),Z7459,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3854,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1299,(R Z5585 u87 87),Z1299,Z1299⟩,⟨Z2029,(R Z6889 u24 24),Z2029,Z2029⟩,⟨Z2802,(R (R (R Z7642 u24 24) u64 64) u128 128),Z2802,Z2802⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),Z4470,(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨(R u12 Z1421 12),(R (R Z5780 u96 96) u112 112),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u43 Z2223 43),(R (R Z7052 u64 64) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2993 u126 126),Z7785,(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨Z932,Z4672,Z932,Z932⟩,⟨(R u79 Z1617 79),Z6218,(R u79 Z1617 79),(R u79 Z1617 79)⟩,⟨(R u49 Z2505 49),(R Z7233 u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R (R u62 Z3184 62) u64 64)⟩,⟨⟨Z1077,(R Z5444 u96 96),Z1077,Z1077⟩,⟨Z1880,(R Z6736 u24 24),Z1880,Z1880⟩,⟨Z2653,(R (R Z7488 u64 64) u128 128),Z2653,Z2653⟩,Z3593⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3880,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨(R u26 Z1318 26),Z5686,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u8 Z2056 8),Z6942,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R Z2838 u87 87),(R Z7669 u24 24),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z512,(R Z4516 u96 96),Z512,Z512⟩,⟨Z1466,Z5822,Z1466,Z1466⟩,⟨(R u43 Z2244 43),Z7102,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u107 Z3028 107),(R (R Z7829 u64 64) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z986,Z4720,Z986,Z986⟩,⟨Z1754,(R Z6478 u24 24),Z1754,Z1754⟩,⟨(R u113 Z2521 113),(R (R Z7292 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3319⟩,⟨⟨Z1114,Z5475,Z1114,Z1114⟩,⟨(R u109 Z1931 109),Z6791,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2675,(R (R Z7545 u64 64) u128 128),Z2675,Z2675⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3759,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1142,(R Z5535 u87 87),Z1142,Z1142⟩,⟨Z1981,(R (R (R Z6828 u24 24) u64 64) u128 128),Z1981,Z1981⟩,⟨(R u62 Z2742 62),(R (R Z7587 u64 64) u128 128),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4316 u87 87),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1387,(R Z5738 u112 112),Z1387,Z1387⟩,⟨(R (R Z2100 u72 72) u112 112),(R Z6976 u24 24),(R (R Z2100 u72 72) u112 112),(R (R Z2100 u72 72) u112 112)⟩,⟨Z2885,(R (R Z7711 u64 64) u128 128),Z2885,Z2885⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R (R Z4570 u96 96) u112 112),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R Z1517 u77 77),(R Z5867 u112 112),(R Z1517 u77 77),(R Z1517 u77 77)⟩,⟨(R u109 Z2315 109),(R (R Z7144 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3087⟩,⟨⟨Z1023,(R Z5363 u96 96),Z1023,Z1023⟩,⟨(R u107 Z1815 107),(R (R Z6598 u64 64) u128 128),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2557 113),Z7434,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3810,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1240,(R Z5559 u87 87),Z1240,Z1240⟩,⟨Z2002,(R (R Z6862 u64 64) u128 128),Z2002,Z2002⟩,⟨Z2783,(R (R Z7622 u64 64) u128 128),Z2783,Z2783⟩⟩,⟨⟨(R Z326 u15 15),(R Z4378 u87 87),(R Z326 u15 15),(R Z326 u15 15)⟩,⟨Z1408,(R Z5765 u96 96),Z1408,Z1408⟩,⟨Z2200,(R (R Z7015 u64 64) u128 128),Z2200,Z2200⟩,⟨Z2946,(R (R Z7762 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4612,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1574,Z6082,Z1574,Z1574⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7193,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u109 Z3143 109)⟩,⟨⟨Z1039,(R Z5392 u112 112),Z1039,Z1039⟩,⟨Z1864,Z6716,Z1864,Z1864⟩,⟨Z2628,Z7469,Z2628,Z2628⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3861,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1305 u90 90),Z5662,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2038,Z6896,Z2038,Z2038⟩,⟨Z2810,(R Z7648 u24 24),Z2810,Z2810⟩⟩,⟨⟨(R u65 Z434 65),(R Z4476 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1426 26),(R Z5787 u96 96),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u107 Z2228 107),Z7077,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R Z2997 u90 90) u126 126),(R (R Z7790 u64 64) u128 128),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z941,Z4684,Z941,Z941⟩,⟨(R (R Z1647 u24 24) u64 64),Z6334,(R (R Z1647 u24 24) u64 64),(R (R Z1647 u24 24) u64 64)⟩,⟨(R u113 Z2509 113),(R (R Z7247 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z1091 u87 87),(R Z5454 u96 96),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1884,Z6745,Z1884,Z1884⟩,⟨Z2661,Z7497,Z2661,Z2661⟩,Z3616⟩⟩,⟨⟨⟨Z183,Z3884,Z183,Z183⟩,⟨(R u26 Z1322 26),(R Z5698 u112 112),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2060,Z6953,Z2060,Z2060⟩,⟨Z2843,(R Z7675 u24 24),Z2843,Z2843⟩⟩,⟨⟨(R u107 (R u79 Z556 79) 107),Z4532,(R u107 (R u79 Z556 79) 107),(R u107 (R u79 Z556 79) 107)⟩,⟨Z1474,(R Z5828 u112 112),Z1474,Z1474⟩,⟨(R u43 Z2248 43),(R Z7108 u24 24),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u107 Z3037 107),(R (R Z7839 u64 64) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z992,Z5316,Z992,Z992⟩,⟨Z1769,Z6506,Z1769,Z1769⟩,⟨(R u49 Z2525 49),(R (R Z7410 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3327⟩,⟨⟨Z1124,Z5488,Z1124,Z1124⟩,⟨Z1955,(R (R Z6805 u64 64) u128 128),Z1955,Z1955⟩,⟨Z2679,Z7557,Z2679,Z2679⟩,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3708,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1130,Z5498,Z1130,Z1130⟩,⟨Z1965,Z6814,Z1965,Z1965⟩,⟨(R u113 Z2708 113),(R Z7567 u24 24),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z4256,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R u26 Z1327 26),(R Z5710 u96 96),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u8 Z2065 8),Z6962,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R (R Z7681 u24 24) u64 64) u128 128),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4550,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨Z1493,Z5839,Z1493,Z1493⟩,⟨(R u107 Z2270 107),(R Z7114 u24 24),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3047,(R (R Z7848 u64 64) u128 128),Z3047,Z3047⟩⟩,⟨⟨Z1003,(R Z5322 u112 112),Z1003,Z1003⟩,⟨Z1774,Z6542,Z1774,Z1774⟩,⟨(R u49 Z2530 49),Z7419,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3375⟩⟩,⟨⟨⟨Z35,Z3764,Z35,Z35⟩,⟨Z1147,(R Z5541 u87 87),Z1147,Z1147⟩,⟨Z1986,Z6837,Z1986,Z1986⟩,⟨(R u62 Z2754 62),Z7600,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u8 Z260 8),(R Z4332 u96 96),(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1392,(R Z5753 u96 96),Z1392,Z1392⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R (R Z6981 u24 24) u64 64) u128 128),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2891 u128 128),(R (R Z7731 u64 64) u128 128),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u78 Z715 78),(R Z4580 u96 96),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u62 Z1523 62),Z6022,(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),Z7160,(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,(R Z3099 u128 128)⟩,⟨⟨Z1028,(R Z5374 u96 96),Z1028,Z1028⟩,⟨(R u107 Z1830 107),(R (R Z6650 u64 64) u128 128),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2588 49),Z7451,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3821,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1253 u72 72) u96 96),(R (R Z5572 u87 87) u112 112),(R (R Z1253 u72 72) u96 96),(R (R Z1253 u72 72) u96 96)⟩,⟨Z2020,(R (R Z6877 u64 64) u128 128),Z2020,Z2020⟩,⟨Z2789,(R (R Z7629 u64 64) u128 128),Z2789,Z2789⟩⟩,⟨⟨(R u8 Z357 8),(R Z4396 u87 87),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1413,(R Z5771 u96 96),Z1413,Z1413⟩,⟨Z2205,(R (R Z7026 u64 64) u128 128),Z2205,Z2205⟩,⟨(R u62 (R u26 Z2959 26) 62),(R (R Z7775 u64 64) u128 128),(R u62 (R u26 Z2959 26) 62),(R u62 (R u26 Z2959 26) 62)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4636,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1583,(R (R Z6166 u64 64) u128 128),Z1583,Z1583⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7214 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R Z3153 u126 126)⟩,⟨⟨Z1046,(R Z5403 u112 112),Z1046,Z1046⟩,⟨Z1873,Z6726,Z1873,Z1873⟩,⟨Z2646,(R (R Z7478 u64 64) u128 128),Z2646,Z2646⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3873,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u26 Z1311 26),(R (R Z5667 u96 96) u112 112),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R Z2047 u111 111),(R Z6905 u24 24),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2821,(R Z7656 u24 24),Z2821,Z2821⟩⟩,⟨⟨(R u26 (R u12 Z462 12) 26),(R Z4494 u112 112),(R u26 (R u12 Z462 12) 26),(R u26 (R u12 Z462 12) 26)⟩,⟨(R u12 Z1433 12),(R Z5797 u112 112),(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R u107 Z2234 107),Z7089,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u43 Z3007 43),(R (R Z7802 u64 64) u128 128),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z970,(R Z4695 u112 112),Z970,Z970⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z6398 u64 64) u128 128),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2514 113),(R (R Z7264 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3255⟩,⟨⟨Z1101,(R Z5466 u96 96),Z1101,Z1101⟩,⟨Z1889,(R Z6781 u24 24),Z1889,Z1889⟩,⟨Z2667,(R Z7508 u24 24),Z2667,Z2667⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3715,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1134,(R (R Z5522 u87 87) u96 96),Z1134,Z1134⟩,⟨Z1969,(R Z6820 u24 24),Z1969,Z1969⟩,⟨(R u113 Z2718 113),(R Z7572 u24 24),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u1 Z199 1),(R Z4274 u96 96),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1360,(R Z5714 u96 96),Z1360,Z1360⟩,⟨(R u8 Z2069 8),Z6967,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2870,(R (R (R Z7686 u24 24) u64 64) u128 128),Z2870,Z2870⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z4557 u96 96),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨Z1503,(R Z5846 u112 112),Z1503,Z1503⟩,⟨(R u45 Z2299 45),(R (R Z7127 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3073 u64 64)⟩,⟨⟨Z1016,(R (R Z5330 u87 87) u96 96),Z1016,Z1016⟩,⟨Z1779,Z6574,Z1779,Z1779⟩,⟨(R u113 Z2550 113),(R Z7424 u24 24),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3393⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3773,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1162,(R (R Z5545 u87 87) u96 96),Z1162,Z1162⟩,⟨Z1990,Z6848,Z1990,Z1990⟩,⟨Z2770,(R (R Z7611 u64 64) u128 128),Z2770,Z2770⟩⟩,⟨⟨(R u78 Z282 78),Z4348,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1397,(R Z5757 u96 96),Z1397,Z1397⟩,⟨Z2175,Z6997,Z2175,Z2175⟩,⟨(R u113 Z2921 113),Z7738,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R Z4588 u96 96),(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨(R u62 (R u26 Z1532 26) 62),Z6046,(R u62 (R u26 Z1532 26) 62),(R u62 (R u26 Z1532 26) 62)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z7166 u64 64) u128 128),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,(R Z3103 u128 128)⟩,⟨⟨Z1032,(R Z5378 u96 96),Z1032,Z1032⟩,⟨Z1849,Z6682,Z1849,Z1849⟩,⟨(R u113 Z2605 113),Z7456,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3496⟩⟩,⟨⟨⟨Z87,Z3830,Z87,Z87⟩,⟨Z1292,(R (R Z5577 u87 87) u112 112),Z1292,Z1292⟩,⟨Z2025,(R (R Z6883 u64 64) u128 128),Z2025,Z2025⟩,⟨Z2795,(R Z7638 u24 24),Z2795,Z2795⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R Z4408 u87 87),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1418,(R Z5776 u96 96),Z1418,Z1418⟩,⟨(R u43 Z2214 43),(R (R Z7035 u64 64) u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u26 Z2966 26),Z7782,(R u26 Z2966 26),(R u26 Z2966 26)⟩⟩,⟨⟨Z922,Z4652,Z922,Z922⟩,⟨(R u79 Z1610 79),Z6198,(R u79 Z1610 79),(R u79 Z1610 79)⟩,⟨(R u49 Z2495 49),(R Z7227 u24 24),(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R (R u62 Z3180 62) u64 64)⟩,⟨⟨Z1065,(R Z5423 u87 87),Z1065,Z1065⟩,⟨Z1877,Z6733,Z1877,Z1877⟩,⟨Z2650,Z7483,Z2650,Z2650⟩,Z3575⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3877,(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨(R u26 Z1315 26),Z5672,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2051,(R Z6934 u24 24),Z2051,Z2051⟩,⟨(R Z2835 u87 87),(R (R (R Z7666 u24 24) u64 64) u128 128),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u78 Z492 78),(R Z4513 u96 96),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R (R (R Z1462 u76 76) u90 90) u96 96),(R Z5810 u112 112),(R (R (R Z1462 u76 76) u90 90) u96 96),(R (R (R Z1462 u76 76) u90 90) u96 96)⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z7095 u24 24),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R u43 Z3016 43),(R (R Z7816 u64 64) u128 128),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R Z983 u87 87),(R Z4706 u112 112),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1731,(R Z6466 u24 24),Z1731,Z1731⟩,⟨(R u113 Z2518 113),(R (R Z7286 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,(R (R Z3262 u111 111) u128 128)⟩,⟨⟨Z1105,(R Z5470 u96 96),Z1105,Z1105⟩,⟨(R u109 Z1924 109),Z6786,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2672,(R (R Z7521 u64 64) u128 128),Z2672,Z2672⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3733,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1138,(R Z5531 u87 87),Z1138,Z1138⟩,⟨Z1976,(R Z6824 u24 24),Z1976,Z1976⟩,⟨(R u113 Z2726 113),(R Z7576 u24 24),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4294 u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1382,Z5731,Z1382,Z1382⟩,⟨Z2087,(R Z6973 u24 24),Z2087,Z2087⟩,⟨Z2878,(R (R Z7696 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R (R Z639 u14 14) u15 15),(R Z4564 u96 96),(R (R Z639 u14 14) u15 15),(R (R Z639 u14 14) u15 15)⟩,⟨(R Z1513 u77 77),Z5859,(R Z1513 u77 77),(R Z1513 u77 77)⟩,⟨(R u45 Z2311 45),(R (R Z7136 u64 64) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R Z3078 u64 64)⟩,⟨⟨Z1020,(R Z5353 u96 96),Z1020,Z1020⟩,⟨Z1784,Z6590,Z1784,Z1784⟩,⟨(R u113 Z2554 113),(R Z7430 u24 24),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3795,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1166,(R (R Z5550 u87 87) u96 96),Z1166,Z1166⟩,⟨Z1994,Z6853,Z1994,Z1994⟩,⟨Z2779,(R (R Z7617 u64 64) u128 128),Z2779,Z2779⟩⟩,⟨⟨(R Z296 u72 72),Z4360,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1403,(R Z5762 u96 96),Z1403,Z1403⟩,⟨Z2195,Z7005,Z2195,Z2195⟩,⟨(R u113 Z2934 113),(R (R Z7753 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z830,(R Z4602 u112 112),Z830,Z830⟩,⟨(R (R (R Z1567 u90 90) u96 96) u126 126),Z6066,(R (R (R Z1567 u90 90) u96 96) u126 126),(R (R (R Z1567 u90 90) u96 96) u126 126)⟩,⟨(R u109 Z2360 109),(R (R Z7172 u64 64) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u62 (R u45 Z3111 45) 62)⟩,⟨⟨Z1036,Z5384,Z1036,Z1036⟩,⟨Z1859,(R (R Z6706 u64 64) u128 128),Z1859,Z1859⟩,⟨(R u113 Z2616 113),(R (R Z7460 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3858,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1301 u90 90),(R Z5653 u96 96),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2032,Z6891,Z2032,Z2032⟩,⟨Z2807,(R Z7643 u24 24),Z2807,Z2807⟩⟩,⟨⟨Z406,Z4472,Z406,Z406⟩,⟨(R u12 Z1423 12),(R (R Z5782 u96 96) u112 112),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u43 Z2224 43),Z7069,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R (R Z2994 u90 90) u126 126),(R (R Z7786 u64 64) u128 128),(R (R Z2994 u90 90) u126 126),(R (R Z2994 u90 90) u126 126)⟩⟩,⟨⟨(R Z933 u90 90),(R Z4674 u112 112),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R (R Z1620 u87 87) u96 96),(R (R Z6230 u64 64) u128 128),(R (R Z1620 u87 87) u96 96),(R (R Z1620 u87 87) u96 96)⟩,⟨(R u113 Z2506 113),(R Z7234 u24 24),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3211⟩,⟨⟨Z1078,Z5448,Z1078,Z1078⟩,⟨Z1881,Z6739,Z1881,Z1881⟩,⟨Z2654,(R Z7489 u24 24),Z2654,Z2654⟩,Z3613⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3881,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u26 Z1319 26),Z5687,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2057,Z6943,Z2057,Z2057⟩,⟨(R Z2839 u87 87),(R (R (R Z7672 u24 24) u64 64) u128 128),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u43 (R u12 Z522 12) 43),Z4520,(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨Z1467,(R Z5823 u112 112),Z1467,Z1467⟩,⟨(R u43 Z2245 43),Z7103,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u107 Z3031 107),(R (R Z7831 u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R Z988 u87 87),Z4728,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1755,(R Z6486 u24 24),Z1755,Z1755⟩,⟨Z2522,Z7398,Z2522,Z2522⟩,Z3321⟩,⟨⟨Z1115,(R Z5476 u112 112),Z1115,Z1115⟩,⟨Z1939,(R (R Z6792 u64 64) u128 128),Z1939,Z1939⟩,⟨Z2676,(R (R Z7551 u64 64) u128 128),Z2676,Z2676⟩,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3760,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1143,(R Z5536 u87 87),Z1143,Z1143⟩,⟨Z1982,Z6829,Z1982,Z1982⟩,⟨(R u62 Z2748 62),Z7588,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R u65 Z239 65),Z4324,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1388,(R Z5743 u112 112),Z1388,Z1388⟩,⟨(R (R Z2101 u72 72) u112 112),(R Z6977 u24 24),(R (R Z2101 u72 72) u112 112),(R (R Z2101 u72 72) u112 112)⟩,⟨(R Z2887 u128 128),(R (R Z7717 u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R (R Z4572 u96 96) u112 112),(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R Z1518 u77 77),Z5954,(R Z1518 u77 77),(R Z1518 u77 77)⟩,⟨(R u109 Z2316 109),(R (R Z7151 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3092⟩,⟨⟨Z1024,Z5364,Z1024,Z1024⟩,⟨(R u107 Z1818 107),(R (R Z6599 u64 64) u128 128),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2558 113),Z7435,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3813,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R Z1248 u72 72) u87 87) u96 96),(R (R Z5561 u87 87) u112 112),(R (R (R Z1248 u72 72) u87 87) u96 96),(R (R (R Z1248 u72 72) u87 87) u96 96)⟩,⟨Z2006,(R (R Z6868 u64 64) u128 128),Z2006,Z2006⟩,⟨(R Z2784 u126 126),Z7623,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4380 u87 87),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1409,(R Z5767 u96 96),Z1409,Z1409⟩,⟨Z2201,(R (R Z7021 u64 64) u128 128),Z2201,Z2201⟩,⟨(R u62 Z2947 62),Z7763,(R u62 Z2947 62),(R u62 Z2947 62)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4620,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1576,Z6086,Z1576,Z1576⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7195,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u109 Z3145 109)⟩,⟨⟨Z1040,Z5393,Z1040,Z1040⟩,⟨Z1866,Z6718,Z1866,Z1866⟩,⟨Z2633,(R (R Z7473 u64 64) u128 128),Z2633,Z2633⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3863,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1306,(R Z5663 u96 96),Z1306,Z1306⟩,⟨Z2041,Z6897,Z2041,Z2041⟩,⟨Z2815,(R Z7649 u24 24),Z2815,Z2815⟩⟩,⟨⟨(R u65 Z440 65),Z4480,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 (R u12 Z1427 12) 26),Z5789,(R u26 (R u12 Z1427 12) 26),(R u26 (R u12 Z1427 12) 26)⟩,⟨(R u107 Z2229 107),Z7078,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R Z2998 u90 90) u126 126),Z7791,(R (R Z2998 u90 90) u126 126),(R (R Z2998 u90 90) u126 126)⟩⟩,⟨⟨Z957,Z4690,Z957,Z957⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R Z6346 u64 64) u128 128),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2510 113),Z7248,(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R Z3236 u64 64)⟩,⟨⟨Z1093,Z5458,Z1093,Z1093⟩,⟨Z1885,(R (R Z6747 u64 64) u128 128),Z1885,Z1885⟩,⟨Z2663,(R (R Z7500 u64 64) u128 128),Z2663,Z2663⟩,Z3617⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z3885,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R u26 Z1323 26),(R Z5699 u112 112),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2061,Z6954,Z2061,Z2061⟩,⟨Z2846,(R Z7676 u24 24),Z2846,Z2846⟩⟩,⟨⟨(R u107 (R u79 Z557 79) 107),(R Z4534 u112 112),(R u107 (R u79 Z557 79) 107),(R u107 (R u79 Z557 79) 107)⟩,⟨Z1477,(R Z5829 u112 112),Z1477,Z1477⟩,⟨(R u43 (R u12 Z2249 12) 43),(R Z7109 u24 24),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨(R u107 Z3041 107),(R (R Z7841 u64 64) u128 128),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z993,(R Z5317 u96 96),Z993,Z993⟩,⟨Z1770,Z6518,Z1770,Z1770⟩,⟨(R u49 Z2526 49),(R Z7411 u24 24),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3328⟩,⟨⟨Z1125,(R Z5489 u112 112),Z1125,Z1125⟩,⟨Z1956,(R Z6806 u24 24),Z1956,Z1956⟩,⟨Z2680,(R (R Z7560 u64 64) u128 128),Z2680,Z2680⟩,Z3680⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35741 ok35741)
