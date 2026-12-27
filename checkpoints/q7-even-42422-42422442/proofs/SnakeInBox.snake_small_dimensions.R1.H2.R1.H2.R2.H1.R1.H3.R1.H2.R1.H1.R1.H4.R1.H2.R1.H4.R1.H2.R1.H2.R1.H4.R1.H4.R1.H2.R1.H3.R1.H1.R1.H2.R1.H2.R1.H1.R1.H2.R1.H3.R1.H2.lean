import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s18827 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 15033172012) (lf 90119) (lf 90119)) (node (lf 7852204069) (lf 93469494558756) (lf 7852204069) (lf 7852204069)) (lf 15101272265) (lf 3424567)) (node (node (lf 1220629) (lf 139651802185806) (lf 1220629) (lf 1220629)) (node (lf 1548349) (lf 129755123646526) (lf 1548349) (lf 1548349)) (lf 15638241445) (lf 3441023)) (node (node (lf 1400995) (lf 1062965522482430002) (lf 1400995) (lf 1400995)) (node (lf 141300197728441) (lf 7010564480006927826982) (lf 141300197728441) (lf 141300197728441)) (lf 62129856913489) (lf 16107462768)) (node (node (lf 59926403964965) (lf 8781388847497343172622) (lf 59926403964965) (lf 59926403964965)) (node (lf 8781650092566125297806) (lf 6936804531906789441586) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 2089087) (lf 116558433779736))) (node (node (node (lf 2617368583) (lf 1008919572671741998) (lf 2617368583) (lf 2617368583)) (node (lf 9076653869361651925158) (lf 103365233573926) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 761941) (lf 3293509)) (node (node (lf 10671546515) (lf 950349691261059092) (lf 10671546515) (lf 10671546515)) (node (lf 35738356244511) (lf 17181868148) (lf 35738356244511) (lf 35738356244511)) (lf 108807456308923179341512744) (lf 13087473688)) (node (node (lf 1384489) (lf 93467615510536) (lf 1384489) (lf 1384489)) (node (lf 14295834821) (lf 7010564482205951082538) (lf 14295834821) (lf 14295834821)) (lf 132507057856689) (lf 10603446288)) (node (node (lf 61026049810471) (lf 1153024868229808142) (lf 61026049810471) (lf 61026049810471)) (node (lf 123709085573321) (lf 9003074058645175894072) (lf 123709085573321) (lf 123709085573321)) (lf 9445881518900173848766) (lf 864777994169073694))) (node (node (node (lf 110511187370119) (lf 131953610063926) (lf 110511187370119) (lf 110511187370119)) (node (lf 106115288604825) (lf 101166881374256) (lf 106115288604825) (lf 106115288604825)) (lf 123709958062288) (lf 3490139)) (node (node (lf 972878684850667668) (lf 14966833214) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 69823216672799) (lf 7674638258362913259556) (lf 69823216672799) (lf 69823216672799)) (lf 15906726059) (lf 1597484)) (node (node (lf 57727649128457) (lf 6494001586253917896712) (lf 57727649128457) (lf 57727649128457)) (node (lf 99135754527527676485877768) (lf 1153049059365027882) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 958579) (lf 927847081589604368)) (node (node (lf 62126769446957) (lf 17181081620) (lf 62126769446957) (lf 62126769446957)) (node (lf 1098997070630109332) (lf 9003074065242245660740) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3178761) (lf 131951999451166))) (node (node (node (lf 113260302033030) (lf 131954281152576) (lf 113260302033030) (lf 113260302033030)) (node (lf 105016045559963) (lf 17181327410) (lf 105016045559963) (lf 105016045559963)) (lf 1925283) (lf 3457393)) (node (node (lf 1302559) (lf 1004406082002976804) (lf 1302559) (lf 1302559)) (node (lf 35738356260913) (lf 7674692301558441803812) (lf 35738356260913) (lf 35738356260913)) (lf 62129856700463) (lf 1080971125838446656)) (node (node (lf 6789194545579406164104) (lf 7231970428395444469768) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1712325) (lf 8781496952580097933360) (lf 1712325) (lf 1712325)) (lf 16577781943) (lf 10200907800)) (node (node (lf 1089971177395601554) (lf 8707655917696434176020) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 1728711) (lf 3522847) (lf 116559507521576)))) (node (node (node (node (lf 1597575) (lf 864791188308672558) (lf 1597575) (lf 1597575)) (node (lf 7852236821) (lf 103365099356196) (lf 7852236821) (lf 7852236821)) (lf 1007709) (lf 3506491)) (node (node (lf 10268876947) (lf 139652204838996) (lf 10268876947) (lf 10268876947)) (node (lf 4094124077) (lf 129755526299716) (lf 4094124077) (lf 4094124077)) (lf 16443547813) (lf 92369915805712)) (node (node (lf 88255274378863047984037892) (lf 1062965523690389572) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1153027620231151800) (lf 8560136018197622521894) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 62129722695729) (lf 711652306021711888)) (node (node (lf 59927477755949) (lf 8560054940210190172174) (lf 59927477755949) (lf 59927477755949)) (node (lf 62127843434569) (lf 7010609522600271380530) (lf 62127843434569) (lf 62127843434569)) (lf 14093884494345342271550) (lf 139648178307096))) (node (node (node (lf 13355786375) (lf 1144030862041055278) (lf 13355786375) (lf 13355786375)) (node (lf 9076653868811560468630) (lf 96768432144426) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 778271) (lf 3440975)) (node (node (lf 12282159239) (lf 1099000914557960212) (lf 12282159239) (lf 12282159239)) (node (lf 69823350956087) (lf 6936723459416915230756) (lf 69823350956087) (lf 69823350956087)) (lf 132506789404841) (lf 10940039198)) (node (node (lf 57727112241189) (lf 104462731952136) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893181639) (lf 9002839863767970807850) (lf 13893181639) (lf 13893181639)) (lf 141303419314353) (lf 100059182366736)) (node (node (lf 1450033) (lf 90169885884436) (lf 1450033) (lf 1450033)) (node (lf 16175079633) (lf 9002866895261339729980) (lf 16175079633) (lf 16175079633)) (lf 141304358772929) (lf 100066161770526))) (node (node (node (lf 109961364447366) (lf 109963645616186) (lf 109961364447366) (lf 109961364447366)) (node (lf 105565532782744) (lf 114361021104176) (lf 105565532782744) (lf 105565532782744)) (lf 876647) (lf 3440993)) (node (node (lf 2080595987) (lf 15839518828) (lf 2080595987) (lf 2080595987)) (node (lf 140200686117051) (lf 6789203550022498926628) (lf 140200686117051) (lf 140200686117051)) (lf 16846250155) (lf 1335342)) (node (node (lf 101716705222823) (lf 6494019600652427411464) (lf 101716705222823) (lf 101716705222823)) (node (lf 8560226109437932765320) (lf 7010564485504485965872) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16443654372) (lf 14227767312)) (node (node (lf 91882494582086001678942224) (lf 6789140490831622602772) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 729111) (lf 8781713142954398154832) (lf 729111) (lf 729111)) (lf 3440913) (lf 864783491727212584))) (node (node (node (lf 44531361898505) (lf 9371873840927309676616) (lf 44531361898505) (lf 44531361898505)) (node (lf 103916399583387) (lf 127555697705016) (lf 103916399583387) (lf 103916399583387)) (lf 7315726437) (lf 3187075)) (node (node (lf 10551960982613777367054) (lf 1004399485067329574) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 11806208975238779568176) (lf 1153024869706203172) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 140203907735783) (lf 13423370312)) (node (node (lf 1400875) (lf 1153051256106614792) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 9002866888664269963312) (lf 1695823) (lf 1695823)) (lf 8523833403) (lf 1143997876691910680)) (node (node (lf 3825623061) (lf 8707664924895688933396) (lf 3825623061) (lf 3825623061)) (lf 2023575) (lf 3227943) (lf 113254932529196)))) (node (node (node (node (lf 1409359877) (lf 864793387331960878) (lf 1409359877) (lf 1409359877)) (node (lf 11363716799950965997588) (lf 127554355527716) (lf 11363716799950965997588) (lf 11363716799950965997588)) (lf 1007643) (lf 3408193)) (node (node (lf 1237015) (lf 846751502306869256) (lf 1237015) (lf 1237015)) (node (lf 532541) (lf 129756331606096) (lf 532541) (lf 532541)) (lf 7047274535) (lf 1335312)) (node (node (lf 15302172834) (lf 1099008065611399276) (lf 15302172834) (lf 15302172834)) (node (lf 565315) (lf 6936768498711723900970) (lf 565315) (lf 565315)) (lf 132507192107241) (lf 864774695634010128)) (node (node (lf 26941189349391) (lf 9002803819577788989454) (lf 26941189349391) (lf 26941189349391)) (node (lf 62127843434513) (lf 8707718984583891894322) (lf 62127843434513) (lf 62127843434513)) (lf 141304358985919) (lf 9371702681051725103134))) (node (node (node (lf 1122313) (lf 17046683694) (lf 1122313) (lf 1122313)) (node (lf 3825655833) (lf 107763548586026) (lf 3825655833) (lf 3825655833)) (lf 1826975) (lf 3375445)) (node (node (lf 10330573011789929414664) (lf 14161362986) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 34638576148527) (lf 6936741473815424745508) (lf 34638576148527) (lf 34638576148527)) (lf 1080992018976014504) (lf 819747502097350696)) (node (node (lf 57728185999399) (lf 17180983304) (lf 57728185999399) (lf 57728185999399)) (node (lf 15503777927) (lf 8707709972986590625834) (lf 15503777927) (lf 15503777927)) (lf 8892402629997261095088) (lf 105557411610640)) (node (node (lf 35737416622121) (lf 97866467393556) (lf 35737416622121) (lf 35737416622121)) (node (lf 1728707) (lf 8560226102284798001212) (lf 1728707) (lf 1728707)) (lf 141304291655872) (lf 105563719991326))) (node (node (node (lf 5033287691) (lf 131953878499386) (lf 5033287691) (lf 5033287691)) (node (lf 33539064487979) (lf 134152230699056) (lf 33539064487979) (lf 33539064487979)) (lf 1990885) (lf 3309923)) (node (node (lf 1269907) (lf 1004396186398179364) (lf 1269907) (lf 1269907)) (node (lf 105015911309471) (lf 1153019372147982372) (lf 105015911309471) (lf 105015911309471)) (lf 7315693613) (lf 12215148598)) (node (node (lf 128104984289445) (lf 1153014972222357512) (lf 128104984289445) (lf 128104984289445)) (node (lf 1663051) (lf 6936804530807277813808) (lf 1663051) (lf 1663051)) (lf 16443539668) (lf 17046683664)) (node (node (lf 16107577512) (lf 1153011674492731412) (lf 16107577512) (lf 16107577512)) (lf 581655) (lf 3408153) (lf 11274666024))) (node (node (node (lf 1225023082331250702) (lf 9372026963314640552008) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 105015911211163) (lf 104466221613116) (lf 105015911211163) (lf 105015911211163)) (lf 7852630117) (lf 3416479)) (node (node (lf 999903581552459918) (lf 1004403883784994864) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1441187618913452080) (lf 6494019617145101828134) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 1080995317913796814) (lf 14227767363)) (node (node (lf 128655344099490) (lf 96766553096206) (lf 128655344099490) (lf 128655344099490)) (node (lf 100948774286038799349235726) (lf 8781587024572645507120) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 16846315707) (lf 7822257240352062128152)) (node (node (lf 7852236851) (lf 8707691946493453205524) (lf 7852236851) (lf 7852236851)) (lf 5973385289) (lf 3244331) (lf 900822184887795756)))) (node (node (node (node (lf 4630814725) (lf 12885426222) (lf 4630814725) (lf 4630814725)) (node (lf 34638307680295) (lf 17181212708) (lf 34638307680295) (lf 34638307680295)) (lf 2056347) (lf 3522881)) (node (node (lf 10268893331) (lf 950362884998135822) (lf 10268893331) (lf 10268893331)) (node (lf 12886450362) (lf 134155988795496) (lf 12886450362) (lf 12886450362)) (lf 16040911047) (lf 819744752580083736)) (node (node (lf 127005875298439) (lf 7674485120582419595272) (lf 127005875298439) (lf 127005875298439)) (node (lf 1613893) (lf 9002803834970951778346) (lf 1613893) (lf 1613893)) (lf 132507192074449) (lf 86864371630096)) (node (node (lf 34637904994319) (lf 8560136005003482988558) (lf 34637904994319) (lf 34637904994319)) (node (lf 12396716473473078771784) (lf 1153055656971763762) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 140204578824383) (lf 900806791724892190))) (node (node (node (lf 40134926082057) (lf 109963377180726) (lf 40134926082057) (lf 40134926082057)) (node (lf 3825541145) (lf 130853293113386) (lf 3825541145) (lf 3825541145)) (lf 1585320401457348688) (lf 3539285)) (node (node (lf 101715094462601) (lf 14161428530) (lf 101715094462601) (lf 101715094462601)) (node (lf 69823216705583) (lf 1153014974101405732) (lf 69823216705583) (lf 69823216705583)) (lf 7449960491) (lf 11275624488)) (node (node (lf 57727649128485) (lf 6936714436824497684488) (lf 57727649128485) (lf 57727649128485)) (node (lf 44535120437257) (lf 8707718980185845383210) (lf 44535120437257) (lf 44535120437257)) (lf 16443662515) (lf 927841584031383568)) (node (node (lf 35737416605737) (lf 107762072190996) (lf 35737416605737) (lf 35737416605737)) (node (lf 64327135043605) (lf 1153049060572987452) (lf 64327135043605) (lf 64327135043605)) (lf 3252619) (lf 9371846796239801221150))) (node (node (node (lf 43433863553039) (lf 8265069192104676802624) (lf 43433863553039) (lf 43433863553039)) (node (lf 94905178124558541550665754) (lf 104465550524466) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1892547) (lf 3342697)) (node (node (lf 1269909) (lf 1004400584444756004) (lf 1269909) (lf 1269909)) (node (lf 1144019871287689398) (lf 8707691955289546227748) (lf 1144019871287689398) (lf 1144019871287689398)) (lf 131957302051044) (lf 954865386523361338)) (node (node (lf 101716705222793) (lf 7674638242969750470664) (lf 101716705222793) (lf 101716705222793)) (node (lf 1712331) (lf 7010609521500759752752) (lf 1712331) (lf 1712331)) (lf 7986798647) (lf 83565971079192)) (node (node (lf 3959873587) (lf 8707628896098669903892) (lf 3959873587) (lf 3959873587)) (lf 1827033) (lf 3408159) (lf 9371783751342576058408))) (node (node (node (lf 10403094675) (lf 9371900865823608832078) (lf 10403094675) (lf 10403094675)) (node (lf 9224227824150620029082) (lf 129754989428796) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 6778560549) (lf 3539325)) (node (node (lf 319523) (lf 1004417077924724784) (lf 319523) (lf 319523)) (node (lf 106115691389105) (lf 6789194543922755797030) (lf 106115691389105) (lf 106115691389105)) (lf 1974385) (lf 15033172003)) (node (node (lf 26941055131685) (lf 134149948997646) (lf 26941055131685) (lf 26941055131685)) (node (lf 131405666967695) (lf 8781713125362212110384) (lf 131405666967695) (lf 131405666967695)) (lf 1711434936395464764) (lf 7600959361861928157208)) (node (node (lf 4094107685) (lf 9002857866071852417044) (lf 4094107685) (lf 4094107685)) (lf 5973286937) (lf 3424565) (lf 12885426220))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 16107044908) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7852204053) (lf 96768029491236) (lf 7852204053) (lf 7852204053)) (lf 15101272217) (lf 3359035)) (node (node (lf 5704425491) (lf 123159530176596) (lf 5704425491) (lf 5704425491)) (node (lf 4362575931) (lf 134153170223166) (lf 4362575931) (lf 4362575931)) (lf 16443613413) (lf 3473791)) (node (node (lf 1466531) (lf 140752455090226) (lf 1466531) (lf 1466531)) (node (lf 141300197728433) (lf 6936804525309719674918) (lf 141300197728433) (lf 141300197728433)) (lf 62129856913457) (lf 16107724912)) (node (node (lf 59927477723179) (lf 6936723447322287325198) (lf 59927477723179) (lf 59927477723179)) (node (lf 8781650092566125265038) (lf 8707691962986127622194) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 14093884496544902529118) (lf 123155503644696))) (node (node (node (lf 9597689991) (lf 13825065006) (lf 9597689991) (lf 9597689991)) (node (lf 9076653869361651925142) (lf 129753513033766) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 794719) (lf 3342661)) (node (node (lf 12282159251) (lf 1004392886789505044) (lf 12282159251) (lf 12282159251)) (node (lf 69823350956091) (lf 6272640672762163413028) (lf 69823350956091) (lf 69823350956091)) (lf 13282128667113555558440) (lf 1144003925751349272)) (node (node (lf 26940786663461) (lf 96766150443016) (lf 26940786663461) (lf 26940786663461)) (node (lf 15369674949) (lf 8707664936990316838954) (lf 15369674949) (lf 15369674949)) (lf 141303419347153) (lf 864783491727163408)) (node (node (lf 34637770743823) (lf 7674728318260832927758) (lf 34637770743823) (lf 34637770743823)) (node (lf 132505178595529) (lf 1153051259327840312) (lf 132505178595529) (lf 132505178595529)) (lf 9408965512754617893054) (lf 10603577374))) (node (node (node (lf 110512261111943) (lf 139650191573046) (lf 110512261111943) (lf 110512261111943)) (node (lf 105565532897448) (lf 103365904662576) (lf 105565532897448) (lf 105565532897448)) (lf 140752589668568) (lf 3318163)) (node (node (lf 972878684850667656) (lf 14161674320) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 69823216607263) (lf 8560081973902582349860) (lf 69823216607263) (lf 69823216607263)) (lf 16846282987) (lf 100066497314862)) (node (node (lf 97318121824421) (lf 6936723444023752441864) (lf 97318121824421) (lf 97318121824421)) (node (lf 110514274869385) (lf 9003074050948594499626) (lf 110514274869385) (lf 110514274869385)) (lf 958565) (lf 12885426192)) (node (node (lf 62125695672337) (lf 6272631656766815633428) (lf 62125695672337) (lf 62125695672337)) (node (lf 1098995421161226388) (lf 1153051260133146692) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3326217) (lf 9372026940224896368670))) (node (node (node (lf 13825597574) (lf 139650862661696) (lf 13825597574) (lf 13825597574)) (node (lf 138001528627387) (lf 103366441533496) (lf 138001528627387) (lf 138001528627387)) (lf 1990851) (lf 3482023)) (node (node (lf 10551960965571011592206) (lf 1098994318561935396) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 35738356228145) (lf 8560136017098110894116) (lf 35738356228145) (lf 35738356228145)) (lf 69826438094895) (lf 12886237248)) (node (node (lf 8560118009301034123428) (lf 7674692286165279014920) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1941713) (lf 9002857881465015205936) (lf 1941713) (lf 1941713)) (lf 2056315) (lf 837753097467314200)) (node (node (lf 1089973376418857106) (lf 9002803822876323872788) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 2023635) (lf 3326245) (lf 123156577386536)))) (node (node (node (node (lf 1335443) (lf 900819985864507438) (lf 1335443) (lf 1335443)) (node (lf 7852040213) (lf 104464611000356) (lf 7852040213) (lf 7852040213)) (lf 761883) (lf 3522875)) (node (node (lf 14295408787) (lf 131956428636256) (lf 14295408787) (lf 14295408787)) (node (lf 499771) (lf 134153572876356) (lf 499771) (lf 499771)) (lf 15369543845) (lf 107215269134352)) (node (node (lf 11275640994) (lf 140752455237700) (lf 11275640994) (lf 11275640994)) (node (lf 1153027620231151792) (lf 1153024869840420902) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 62129722499121) (lf 83565836697616)) (node (node (lf 59927477723173) (lf 8781415869095107444750) (lf 59927477723173) (lf 59927477723173)) (node (lf 44535523123217) (lf 8707709977384637136946) (lf 44535523123217) (lf 44535523123217)) (lf 115457101795695841518534718) (lf 6862945487022662680606))) (node (node (node (lf 11208351879) (lf 1080987063388209198) (lf 11208351879) (lf 11208351879)) (node (lf 1515577) (lf 97867943788586) (lf 1515577) (lf 1515577)) (lf 1843423) (lf 3457359)) (node (node (lf 1253401) (lf 140752454844436) (lf 1253401) (lf 1253401)) (node (lf 35738356146207) (lf 8560036937906308562980) (lf 35738356146207) (lf 35738356146207)) (lf 132506789159081) (lf 13087522846)) (node (node (lf 31339370061863) (lf 114358336749576) (lf 31339370061863) (lf 31339370061863)) (node (lf 13490512007) (lf 7010609518202224869418) (lf 13490512007) (lf 13490512007)) (lf 132506789224625) (lf 102258474057744)) (node (node (lf 26941189365801) (lf 91269397528596) (lf 26941189365801) (lf 26941189365801)) (node (lf 132506252353737) (lf 1153025970828460092) (lf 132506252353737) (lf 132506252353737)) (lf 141303419248833) (lf 7084387480700872769566))) (node (node (node (lf 109962438189190) (lf 113262180548666) (lf 109962438189190) (lf 109962438189190)) (node (lf 1531963) (lf 127555160834096) (lf 1531963) (lf 1531963)) (lf 106994141370981130044981282) (lf 3490145)) (node (node (lf 2080595979) (lf 16376291444) (lf 2080595979) (lf 2080595979)) (node (lf 106115691372703) (lf 6936777502612443775012) (lf 106115691372703) (lf 106115691372703)) (lf 15772246187) (lf 548910)) (node (node (lf 97318121824393) (lf 6936741458422261956616) (lf 97318121824393) (lf 97318121824393)) (node (lf 8560262138234951729288) (lf 8707664940288851722288) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16443654356) (lf 15033171984)) (node (node (lf 132504104607913) (lf 6936714443421567451156) (lf 132504104607913) (lf 132504104607913)) (node (lf 974931) (lf 8781713156148537688168) (lf 974931) (lf 974931)) (lf 3457297) (lf 900812289283047464))) (node (node (node (lf 44533509398543) (lf 116561655005256) (lf 44533509398543) (lf 44533509398543)) (node (lf 138001394393259) (lf 129754720993336) (lf 138001394393259) (lf 138001394393259)) (lf 7852597349) (lf 3219847)) (node (node (lf 86441664369572064459407374) (lf 1004403883113906214) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1441187619047702584) (lf 9003074047650059616292) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 132507192058063) (lf 13826023502)) (node (node (lf 32438747504683) (lf 1153055654153191432) (lf 32438747504683) (lf 32438747504683)) (node (lf 61028331806735) (lf 1153029268558086192) (lf 61028331806735) (lf 61028331806735)) (lf 17114816755) (lf 7379517368183718068248)) (node (node (lf 7852204083) (lf 9002812830075578630164) (lf 7852204083) (lf 7852204083)) (lf 9076798002143725928598) (lf 3326247) (lf 376876)))) (node (node (node (node (lf 2483101701) (lf 954865381221548078) (lf 2483101701) (lf 2483101701)) (node (lf 1499191) (lf 129753378816036) (lf 1499191) (lf 1499191)) (lf 104576584825608356753915930) (lf 3440961)) (node (node (lf 2080579607) (lf 1062965519663857672) (lf 2080579607) (lf 2080579607)) (node (lf 4362575917) (lf 130855843250256) (lf 4362575917) (lf 4362575917)) (lf 16577798375) (lf 548880)) (node (node (lf 88859811084653856798556166) (lf 78074452492296) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1614019) (lf 7010555475006696325162) (lf 1614019) (lf 1614019)) (lf 141303419363565) (lf 900803493189845008)) (node (node (lf 61026184060971) (lf 6936804512115580141582) (lf 61026184060971) (lf 61026184060971)) (node (lf 53331750363153) (lf 9002866889763781591090) (lf 53331750363153) (lf 53331750363153)) (lf 141304358953151) (lf 86864505962526))) (node (node (node (lf 22541666230281) (lf 7084387493895012302902) (lf 22541666230281) (lf 22541666230281)) (node (lf 35737953558553) (lf 114360618450986) (lf 35737953558553) (lf 35737953558553)) (lf 1843297) (lf 3391829)) (node (node (lf 10330573028832560988180) (lf 14966669354) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 34638576148511) (lf 7674611236765148987428) (lf 34638576148511) (lf 34638576148511)) (lf 7449976939) (lf 837761900606865448)) (node (node (lf 57727112241161) (lf 6125057697579801018376) (lf 57727112241161) (lf 57727112241161)) (node (lf 8486430125394151096454) (lf 8781496949281563050026) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 9445818464107209818288) (lf 109955994992656)) (node (node (lf 35737416622097) (lf 101165002326036) (lf 35737416622097) (lf 35737416622097)) (node (lf 1990867) (lf 8707800054874742849596) (lf 1990867) (lf 1990867)) (lf 1157564758318907584) (lf 7822320294045380313118))) (node (node (node (lf 1171471) (lf 139650460008506) (lf 1171471) (lf 1171471)) (node (lf 34638576115755) (lf 17181311024) (lf 34638576115755) (lf 34638576115755)) (lf 1876163) (lf 3178857)) (node (node (lf 1532059) (lf 950356289404665892) (lf 1532059) (lf 1532059)) (node (lf 140200551866551) (lf 6936804524210208047140) (lf 140200551866551) (lf 140200551866551)) (lf 13429734148749317144620) (lf 13087719478)) (node (node (lf 101716168319113) (lf 6789194527430081380360) (lf 101716168319113) (lf 101716168319113)) (node (lf 1695947) (lf 8560118009296671146032) (lf 1695947) (lf 1695947)) (lf 7986896951) (lf 86871619387416)) (node (node (lf 16107700401) (lf 6494019607249497178132) (lf 16107700401) (lf 16107700401)) (lf 974871) (lf 3424537) (lf 100066832859176))) (node (node (node (lf 10035389090457605750792) (lf 139651399532616) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 138001528610987) (lf 107764756545596) (lf 138001528610987) (lf 138001528610987)) (lf 7315693637) (lf 3441021)) (node (node (lf 999903581552427150) (lf 950362887279837232) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 106115691421881) (lf 6567806593440074252326) (lf 106115691421881) (lf 106115691421881)) (lf 1144046262788374734) (lf 14228676692)) (node (node (lf 15704875170) (lf 114358739402766) (lf 15704875170) (lf 15704875170)) (node (lf 100949364644900102929465358) (lf 1153035865627951152) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16846250171) (lf 102264782405656)) (node (node (lf 3422855189) (lf 9002839851673342902292) (lf 3422855189) (lf 3422855189)) (lf 5973385241) (lf 3326251) (lf 927843783054671916)))) (node (node (node (node (lf 1105927) (lf 13422362670) (lf 1105927) (lf 1105927)) (node (lf 93694038668630720082395158) (lf 93469628776486) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 1126021966727823514) (lf 3547567)) (node (node (lf 10671562903) (lf 1062965520066510862) (lf 10671562903) (lf 10671562903)) (node (lf 1564735) (lf 130857722298476) (lf 1564735) (lf 1564735)) (lf 16040911015) (lf 10200834072)) (node (node (lf 819747502366670982) (lf 81372987424776) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 11953940559313576148996) (lf 1153018273038991402) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 141303419363537) (lf 86864505847824)) (node (node (lf 61026184060943) (lf 8707709957593427836942) (lf 61026184060943) (lf 61026184060943)) (node (lf 14027448521) (lf 7010609525898806263864) (lf 14027448521) (lf 14027448521)) (lf 9445881521099734106334) (lf 10603560990))) (node (node (node (lf 79791760605864921497911300) (lf 9371846809433940754486) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 106115288719529) (lf 134151828045866) (lf 106115288719529) (lf 106115288719529)) (lf 1585320401457315920) (lf 3424599)) (node (node (lf 101715094446217) (lf 14966734898) (lf 101715094446217) (lf 101715094446217)) (node (lf 69823216705567) (lf 6567833613938326896676) (lf 69823216705567) (lf 69823216705567)) (lf 16040960235) (lf 13087604776)) (node (node (lf 57728185999397) (lf 7231862342004387381256) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729259970569) (lf 1153029268155433002) (lf 57729259970569) (lf 57729259970569)) (lf 16846315699) (lf 12214255632)) (node (node (lf 26941055115281) (lf 127553281785876) (lf 26941055115281) (lf 26941055115281)) (node (lf 102762974726248130400632852) (lf 1153051259596275772) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3293443) (lf 113260301500446))) (node (node (node (lf 43433863667727) (lf 113262583201856) (lf 43433863667727) (lf 43433863667727)) (node (lf 94905178124558541550600218) (lf 107764085456946) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1892515) (lf 3342701)) (node (node (lf 1548443) (lf 950360687451242532) (lf 1548443) (lf 1548443)) (node (lf 1144019321196298398) (lf 9002839860469435924516) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 1957999) (lf 12483584058)) (node (node (lf 128105521225897) (lf 8560081958509419560968) (lf 128105521225897) (lf 128105521225897)) (node (lf 1663173) (lf 7674692308155511570480) (lf 1663173) (lf 1663173)) (lf 17114783987) (lf 819738698689380376)) (node (node (lf 102816619585683) (lf 9002776801278559600660) (lf 102816619585683) (lf 102816619585683)) (lf 1777863) (lf 3440927) (lf 7379562412976084877352))) (node (node (node (lf 12013707411) (lf 123159127523406) (lf 12013707411) (lf 12013707411)) (node (lf 9224227824150619963546) (lf 130854501072956) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 15906709733) (lf 3359103)) (node (node (lf 352291) (lf 1044951123838697520) (lf 352291) (lf 352291)) (node (lf 141300197744825) (lf 6936768496512700645414) (lf 141300197744825) (lf 141300197744825)) (lf 62129856946281) (lf 15033720928)) (node (node (lf 33538393350187) (lf 6936714440123032567822) (lf 33538393350187) (lf 33538393350187)) (node (lf 131405532684431) (lf 9003074054247129382960) (lf 131405532684431) (lf 131405532684431)) (lf 1711434935858593852) (lf 109961363914776)) (node (node (lf 4094107669) (lf 9003074038853966594068) (lf 4094107669) (lf 4094107669)) (lf 15101272277) (lf 3506485) (lf 13422362668))))) (node (node (node (node (node (lf 1204359) (lf 17046683692) (lf 1204359) (lf 1204359)) (node (lf 4093943829) (lf 97867541135396) (lf 4093943829) (lf 4093943829)) (lf 14564270233) (lf 3391803)) (node (node (lf 5704458261) (lf 131955623329876) (lf 5704458261) (lf 5704458261)) (node (lf 35738222026797) (lf 17181425726) (lf 35738222026797) (lf 35738222026797)) (lf 15906676901) (lf 3506559)) (node (node (lf 1351717) (lf 1062965522885083192) (lf 1351717) (lf 1351717)) (node (lf 141300197695665) (lf 8560118003799113007142) (lf 141300197695665) (lf 141300197695665)) (lf 62129856716849) (lf 17046986878)) (node (node (lf 33538393350181) (lf 6936741461720796839950) (lf 33538393350181) (lf 33538393350181)) (node (lf 1712209) (lf 9002839868166017318962) (lf 1712209) (lf 1712209)) (lf 14093884496544902398014) (lf 131951596797976))) (node (node (node (lf 10134560903) (lf 1080980466318344238) (lf 10134560903) (lf 10134560903)) (node (lf 9076626847213796245654) (lf 134151559610406) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 778319) (lf 3424585)) (node (node (lf 10671546503) (lf 1004403881905946644) (lf 10671546503) (lf 10671546503)) (node (lf 35738356211759) (lf 6494001601647080685604) (lf 35738356211759) (lf 35738356211759)) (lf 13282160193960348811304) (lf 89620801241118)) (node (node (lf 31338833174565) (lf 101164197019656) (lf 31338833174565) (lf 31338833174565)) (node (lf 1026937276696404162) (lf 6936804527508742930474) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 141303419347121) (lf 11274616848)) (node (node (lf 61026049810447) (lf 9003074035555431710734) (lf 61026049810447) (lf 61026049810447)) (node (lf 15101206729) (lf 1153055657374416952) (lf 15101206729) (lf 15101206729)) (lf 141304358904033) (lf 6863008537417445982238))) (node (node (node (lf 110512261243017) (lf 7822284280641524072506) (lf 110512261243017) (lf 110512261243017)) (node (lf 105565532897432) (lf 104465416306736) (lf 105565532897432) (lf 105565532897432)) (lf 140752589668560) (lf 3375457)) (node (node (lf 972878684850651272) (lf 14966980688) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 106115691405495) (lf 9002803831672416895012) (lf 106115691405495) (lf 106115691405495)) (lf 16040943819) (lf 102265520603182)) (node (node (lf 101716168335525) (lf 7010510420318724866056) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107132035269) (lf 1153051258388316202) (lf 128107132035269) (lf 128107132035269)) (lf 958549) (lf 13422362640)) (node (node (lf 35737416572945) (lf 6493992585651732906004) (lf 35737416572945) (lf 35737416572945)) (node (lf 729159) (lf 8707908152260916215888) (lf 729159) (lf 729159)) (lf 3326223) (lf 139648580960286))) (node (node (node (lf 13825720463) (lf 8855365006862502707272) (lf 13825720463) (lf 13825720463)) (node (lf 103916399648939) (lf 104465953177656) (lf 103916399648939) (lf 103916399648939)) (lf 1990819) (lf 3252619)) (node (node (lf 10551960982613777399830) (lf 1099000915631702052) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 35738222010417) (lf 8707709969688055742500) (lf 35738222010417) (lf 35738222010417)) (lf 110620845065368920025317422) (lf 13087801408)) (node (node (lf 8560081976655523119240) (lf 8560136001704948105224) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1941701) (lf 1153024870511509552) (lf 1941701) (lf 1941701)) (lf 1040507) (lf 900803493190025240)) (node (node (lf 4094107699) (lf 6789203541226405904404) (lf 4094107699) (lf 4094107699)) (lf 1728663) (lf 3162407) (lf 100059182383148)))) (node (node (node (node (lf 1597587) (lf 1008906378532012078) (lf 1597587) (lf 1597587)) (node (lf 11363716799950966112292) (lf 107763145932836) (lf 11363716799950966112292) (lf 11363716799950966112292)) (lf 1007691) (lf 3350935)) (node (node (lf 14295441557) (lf 139653010145376) (lf 14295441557) (lf 14295441557)) (node (lf 4094124077) (lf 17181474884) (lf 4094124077) (lf 4094124077)) (lf 9003074085041038983332) (lf 131954482479120)) (node (node (lf 125355601207458) (lf 1062977069569114216) (lf 125355601207458) (lf 125355601207458)) (node (lf 1153027620231119024) (lf 6567833617236861780010) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 62129454063665) (lf 83565970915344)) (node (node (lf 26941189349415) (lf 9002776797980024717326) (lf 26941189349415) (lf 26941189349415)) (node (lf 62128917192783) (lf 9002857882564526833714) (lf 62128917192783) (lf 62128917192783)) (lf 141304358985975) (lf 7084306415907579953182))) (node (node (node (lf 13355835527) (lf 15033172014) (lf 13355835527) (lf 13355835527)) (node (lf 4362543159) (lf 101166478721066) (lf 4362543159) (lf 4362543159)) (lf 1827023) (lf 3539279)) (node (node (lf 31337759285257) (lf 14161313828) (lf 31337759285257) (lf 31337759285257)) (node (lf 69823350956079) (lf 6567806592340562624548) (lf 69823350956079) (lf 69823350956079)) (lf 1080992019110461640) (lf 1144003926154002462)) (node (node (lf 26940786663433) (lf 129751499767816) (lf 26940786663433) (lf 26940786663433)) (node (lf 15503843527) (lf 7674692304856976687146) (lf 15503843527) (lf 15503843527)) (lf 141303419117745) (lf 113254932512784)) (node (node (lf 35737416622125) (lf 93468420816916) (lf 35737416622125) (lf 35737416622125)) (node (lf 696403) (lf 7674728343549600366652) (lf 696403) (lf 696403)) (lf 141304291786976) (lf 102265185058846))) (node (node (node (lf 109962438312073) (lf 116560715481146) (lf 109962438312073) (lf 109962438312073)) (node (lf 34638710399027) (lf 129754184122416) (lf 34638710399027) (lf 34638710399027)) (lf 1892581) (lf 3514795)) (node (node (lf 3959676955) (lf 2097363) (lf 3959676955) (lf 3959676955)) (node (lf 140200686117047) (lf 8707664933691781955620) (lf 140200686117047) (lf 140200686117047)) (lf 1941613) (lf 1597486)) (node (node (lf 101716705222821) (lf 7010528434717234380808) (lf 101716705222821) (lf 101716705222821)) (node (lf 8560262142083443769480) (lf 9002812845468741419056) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 134706416615636) (lf 16107044880)) (node (node (lf 12886352040) (lf 8707601874500905631764) (lf 12886352040) (lf 12886352040)) (node (lf 778263) (lf 1153051262549065832) (lf 778263) (lf 778263)) (lf 3522833) (lf 927833887449923624))) (node (node (node (lf 44533509398537) (lf 123158724870216) (lf 44533509398537) (lf 44533509398537)) (node (lf 105015911276699) (lf 134152767569976) (lf 105015911276699) (lf 105015911276699)) (lf 7047258181) (lf 3375485)) (node (node (lf 999886538786652302) (lf 1004399485335765034) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1441187619047702576) (lf 1153051257985663012) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 140203907735759) (lf 14227767331)) (node (node (lf 90068884478223274941366282) (lf 90169483231246) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 61028197556239) (lf 8560226095687728234544) (lf 61028197556239) (lf 61028197556239)) (lf 17114816747) (lf 8264961083723387158552)) (node (node (lf 4094058533) (lf 1153019371074240532) (lf 4094058533) (lf 4094058533)) (lf 1777753) (lf 3162411) (lf 837769590141796396)))) (node (node (node (node (lf 4630585349) (lf 12482723886) (lf 4630585349) (lf 4630585349)) (node (lf 34638441930803) (lf 130852890460196) (lf 34638441930803) (lf 34638441930803)) (lf 1827019) (lf 3473729)) (node (node (lf 3691192343) (lf 140752454746120) (lf 3691192343) (lf 3691192343)) (node (lf 499757) (lf 134154378182736) (lf 499757) (lf 499757)) (lf 15638257863) (lf 1597456)) (node (node (lf 88859811120682653817520134) (lf 6272532570977943535624) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1630403) (lf 7674638261661448142890) (lf 1630403) (lf 1630403)) (lf 132507192107185) (lf 927825091356721168)) (node (node (lf 34637904994343) (lf 7010609502809062080526) (lf 34637904994343) (lf 34637904994343)) (node (lf 62127843385361) (lf 9003074055346641010738) (lf 62127843385361) (lf 62127843385361)) (lf 141304358887615) (lf 819741997224263710))) (node (node (node (lf 40133852274697) (lf 102266795671606) (lf 40133852274697) (lf 40133852274697)) (node (lf 4362543145) (lf 127554758180906) (lf 4362543145) (lf 4362543145)) (lf 12986944728738600517712) (lf 3424597)) (node (node (lf 10330573028832560988168) (lf 14161412144) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 69823216705591) (lf 8560054952304818077732) (lf 69823216705591) (lf 69823216705591)) (lf 7315742795) (lf 900812295390167080)) (node (node (lf 31339370061861) (lf 6493992579054663139336) (lf 31339370061861) (lf 31339370061861)) (node (lf 1646665) (lf 9002857878166480322602) (lf 1646665) (lf 1646665)) (lf 16577896691) (lf 376848)) (node (node (lf 62126769446959) (lf 103364025614356) (lf 62126769446959) (lf 62126769446959)) (node (lf 1728659) (lf 8781587031169715273788) (lf 1728659) (lf 1728659)) (lf 1157564758318907584) (lf 8855337962174994251806))) (node (node (node (lf 25840603766799) (lf 7822320312737077985344) (lf 25840603766799) (lf 25840603766799)) (node (lf 94902964506261946789871642) (lf 101167015591986) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 1876131) (lf 3211625)) (node (node (lf 10671579283) (lf 1004399484933111844) (lf 10671579283) (lf 10671579283)) (node (lf 140200551866527) (lf 7010591500505180471332) (lf 140200551866527) (lf 140200551866527)) (lf 16175177963) (lf 1144014371850010678)) (node (node (lf 128105521160357) (lf 6936768480020026228744) (lf 128105521160357) (lf 128105521160357)) (node (lf 1925323) (lf 8707691961886615994416) (lf 1925323) (lf 1925323)) (lf 8523800679) (lf 7084306412609045069848)) (node (node (lf 131954281685160) (lf 6789167512429386874900) (lf 131954281685160) (lf 131954281685160)) (lf 103367511432038938879508502) (lf 3522841) (lf 7084387486198430908456))) (node (node (node (lf 1225023082331250696) (lf 8855392031758801862734) (lf 1225023082331250696) (lf 1225023082331250696)) (node (lf 7010609527555859234970) (lf 114361826410556) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 7315693605) (lf 3473789)) (node (node (lf 8191210140077751713934) (lf 1004406082808283184) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115691421873) (lf 6936741474914936373286) (lf 106115691421873) (lf 106115691421873)) (lf 1144046262788341966) (lf 1144030864524427348)) (node (node (lf 128655344099490) (lf 129751902421006) (lf 128655344099490) (lf 128655344099490)) (node (lf 100949364644900102929432590) (lf 8707908134668730171440) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1144052310303654074) (lf 7379562404179991855128)) (node (node (lf 7852154917) (lf 1153022669609173012) (lf 7852154917) (lf 7852154917)) (lf 6510288969) (lf 3178801) (lf 12482723884)))) (node (node (node (node (lf 1006706695) (lf 1144024264971190318) (lf 1006706695) (lf 1006706695)) (node (lf 93696104730989123407855638) (lf 96768163708966) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 6510321749) (lf 3195205)) (node (node (lf 10268893319) (lf 14161182740) (lf 10268893319) (lf 10268893319)) (node (lf 35738356244535) (lf 134156257230956) (lf 35738356244535) (lf 35738356244535)) (lf 9076870068535266164902) (lf 10939990040)) (node (node (lf 1035927981128999074) (lf 90169080578056) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 97926681115941660810297348) (lf 6789203553321033809962) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 141303419363505) (lf 819741997224149008)) (node (node (lf 34637770743847) (lf 8781496933888400261134) (lf 34637770743847) (lf 34637770743847)) (node (lf 15101206735) (lf 9002857885863061717048) (lf 15101206735) (lf 15101206735)) (lf 9445881521099733975230) (lf 819741997224280094))) (node (node (node (lf 79791760605869319544422404) (lf 116560447045686) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 106115288719513) (lf 17181261866) (lf 106115288719513) (lf 106115288719513)) (lf 141302345441489) (lf 3359067)) (node (node (lf 828746454143238280) (lf 14161510460) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 34638307647519) (lf 6789194542823244169252) (lf 34638307647519) (lf 34638307647519)) (lf 16846266603) (lf 1144006675268616232)) (node (node (lf 57727112224777) (lf 8560027915313891016712) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729796874249) (lf 8707800044979138199594) (lf 57729796874249) (lf 57729796874249)) (lf 9224480056519836713138) (lf 12482723856)) (node (node (lf 62125695672361) (lf 129752305074196) (lf 62125695672361) (lf 62125695672361)) (node (lf 1098997070630109380) (lf 1153055657642852412) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3350935) (lf 116558836432926))) (node (node (node (lf 81605370723237347941498886) (lf 116561118134336) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 105016045559987) (lf 129754318340146) (lf 105016045559987) (lf 105016045559987)) (lf 1990891) (lf 3342703)) (node (node (lf 1548437) (lf 1004403882979688484) (lf 1548437) (lf 1548437)) (node (lf 1581121) (lf 1153022670682914852) (lf 1581121) (lf 1581121)) (lf 69826572574799) (lf 13087752250)) (node (node (lf 128104984289417) (lf 8707655911099364409352) (lf 128104984289417) (lf 128104984289417)) (node (lf 1941707) (lf 8560136023695180660784) (lf 1941707) (lf 1941707)) (lf 16577880247) (lf 837753097467297816)) (node (node (lf 133603213631667) (lf 6567833605142233874452) (lf 133603213631667) (lf 133603213631667)) (lf 2023641) (lf 3473695) (lf 105564391079976))) (node (node (node (lf 12013756563) (lf 131955220676686) (lf 12013756563) (lf 12013756563)) (node (lf 9224218816401005428890) (lf 134153036005436) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 16443580645) (lf 3383707)) (node (node (lf 1351843) (lf 1062965522348212272) (lf 1351843) (lf 1351843)) (node (lf 141300197744817) (lf 8560081975002093977638) (lf 141300197744817) (lf 141300197744817)) (lf 62129856946257) (lf 15033172035)) (node (node (lf 59926672416811) (lf 7674584203072756809742) (lf 59926672416811) (lf 59926672416811)) (node (lf 8781650092566125297862) (lf 1153051258790969392) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 14020074998952721350716) (lf 9371846792941266337816)) (node (node (lf 7852236857) (lf 1153055654958497812) (lf 7852236857) (lf 7852236857)) (lf 14564368585) (lf 3522869) (lf 13825065004))))) (node (node (node (node (node (lf 1335431) (lf 837769590141796398) (lf 1335431) (lf 1335431)) (node (lf 7852236837) (lf 101166076067876) (lf 7852236837) (lf 7852236837)) (lf 761931) (lf 3440955)) (node (node (lf 5704425477) (lf 9372026969911710318676) (lf 5704425477) (lf 5704425477)) (node (lf 4362575931) (lf 114362363281476) (lf 4362575931) (lf 4362575931)) (lf 16443547845) (lf 3539327)) (node (node (lf 3020234789) (lf 1099000916973879352) (lf 3020234789) (lf 3020234789)) (node (lf 869299194305118384) (lf 7674692302657953431590) (lf 869299194305118384) (lf 869299194305118384)) (lf 62129722695761) (lf 17047249022)) (node (node (lf 59926672416805) (lf 7674611224670521081870) (lf 59926672416805) (lf 59926672416805)) (node (lf 53331750412361) (lf 1153022671622438962) (lf 53331750412361) (lf 53331750412361)) (lf 14093884496544365527102) (lf 9372026936926361485336))) (node (node (node (lf 11208302727) (lf 14227767342) (lf 11208302727) (lf 11208302727)) (node (lf 9076653869361651826838) (lf 17181229094) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1040479) (lf 3359055)) (node (node (lf 12282224791) (lf 1062965520469164052) (lf 12282224791) (lf 12282224791)) (node (lf 35738356211743) (lf 6789149506826970382372) (lf 35738356211743) (lf 35738356211743)) (lf 13282160193960214593576) (lf 837759151492251678)) (node (node (lf 22542605918217) (lf 103363220307976) (lf 22542605918217) (lf 22542605918217)) (node (lf 5302198343) (lf 8707691958588081111082) (lf 5302198343) (lf 5302198343)) (lf 132507057660081) (lf 3087368208)) (node (node (lf 61027123585063) (lf 1153055654555844622) (lf 61027123585063) (lf 61027123585063)) (node (lf 16174948553) (lf 8707718990081450033212) (lf 16174948553) (lf 16174948553)) (lf 141304358904001) (lf 7084369466302363254814))) (node (node (node (lf 92369178402950) (lf 105565599039546) (lf 92369178402950) (lf 92369178402950)) (node (lf 864792845495894168) (lf 107763951239216) (lf 864792845495894168) (lf 864792845495894168)) (lf 843877) (lf 3408225)) (node (node (lf 1269787) (lf 15839420524) (lf 1269787) (lf 1269787)) (node (lf 106115691405471) (lf 1153018272636338212) (lf 106115691405471) (lf 106115691405471)) (lf 16040943787) (lf 376867)) (node (node (lf 92919941079177) (lf 8560036922513145774088) (lf 92919941079177) (lf 92919941079177)) (node (lf 7969930299079227113608) (lf 6789203556619568693296) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 134706416615636) (lf 13825064976)) (node (node (lf 62126769446929) (lf 6567779561946705330196) (lf 62126769446929) (lf 62126769446929)) (node (lf 974937) (lf 8781695128555888640080) (lf 974937) (lf 974937)) (lf 3375377) (lf 11274649640))) (node (node (node (lf 26939175854089) (lf 113263120072776) (lf 26939175854089) (lf 26939175854089)) (node (lf 138001394393267) (lf 107764488110136) (lf 138001394393267) (lf 138001394393267)) (lf 8929278100447367282850) (lf 3449251)) (node (node (lf 10551960982613777399822) (lf 140752454975524) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 11806208975238779568176) (lf 9002857874867945439268) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 140203907735787) (lf 13423108168)) (node (node (lf 8560118009301034107016) (lf 1153024867827154952) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 129756332376260) (lf 8707718983484380266544) (lf 129756332376260) (lf 129756332376260)) (lf 1007675) (lf 10200924184)) (node (node (lf 3825623077) (lf 6936777493816350752788) (lf 3825623077) (lf 3825623077)) (lf 2023647) (lf 3211559) (lf 102258474074156)))) (node (node (node (node (lf 106663500726406) (lf 12214255662) (lf 106663500726406) (lf 106663500726406)) (node (lf 11363716799950966112276) (lf 114360215797796) (lf 11363716799950966112276) (lf 11363716799950966112276)) (lf 614427) (lf 3375425)) (node (node (lf 116558434312338) (lf 139654083887216) (lf 116558434312338) (lf 116558434312338)) (node (lf 4362575917) (lf 127557308317776) (lf 4362575917) (lf 4362575917)) (lf 7449944167) (lf 286736)) (node (node (lf 125355601207458) (lf 140753059438696) (lf 125355601207458) (lf 125355601207458)) (node (lf 1153027620096901296) (lf 6789194546121779052586) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 13577312605488510795824) (lf 819738698689216528)) (node (node (lf 34637904994347) (lf 6936768483318561112078) (lf 34637904994347) (lf 34637904994347)) (node (lf 53331750412305) (lf 1153024870645727282) (lf 53331750412305) (lf 53331750412305)) (lf 141304358985967) (lf 92369580261406))) (node (node (node (lf 7305658333200028598407) (lf 16107044910) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3825655849) (lf 103365502009386) (lf 3825655849) (lf 3825655849)) (lf 2089183) (lf 3244369)) (node (node (lf 10330428896601853558792) (lf 14966620196) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 69823350956063) (lf 6789167521225479897124) (lf 69823350956063) (lf 69823350956063)) (lf 1080992019110232232) (lf 92369915854888)) (node (node (lf 57727649128487) (lf 134149546344456) (lf 57727649128487) (lf 57727649128487)) (node (lf 13893165191) (lf 8560136020396645777450) (lf 13893165191) (lf 13893165191)) (lf 9445818464107210014896) (lf 360464)) (node (node (lf 26941189365777) (lf 96766955749396) (lf 26941189365777) (lf 26941189365777)) (node (lf 1745107) (lf 8560172059089269456956) (lf 1745107) (lf 1745107)) (lf 141304291786944) (lf 7600923336363444011038))) (node (node (node (lf 2885804043) (lf 123157785346106) (lf 2885804043) (lf 2885804043)) (node (lf 34638710399019) (lf 130853695766576) (lf 34638710399019) (lf 34638710399019)) (lf 1925349) (lf 3539297)) (node (node (lf 1302683) (lf 1004393987374891044) (lf 1302683) (lf 1302683)) (node (lf 140200686117023) (lf 9002812838871671652388) (lf 140200686117023) (lf 140200686117023)) (lf 7584194605) (lf 837769597188259894)) (node (node (lf 97318121808009) (lf 7231889363602151653384) (lf 97318121808009) (lf 97318121808009)) (node (lf 8560262142083443753096) (lf 1153019372953288752) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 134706416615636) (lf 1144046255204073488)) (node (node (lf 131954281685160) (lf 9002749779680795328532) (lf 131954281685160) (lf 131954281685160)) (node (lf 974919) (lf 1153055660864077932) (lf 974919) (lf 974919)) (lf 3375385) (lf 1008898681950552104))) (node (node (node (lf 1225005488064806920) (lf 131954818023496) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 138001528610995) (lf 17181376568) (lf 138001528610995) (lf 138001528610995)) (lf 7047258149) (lf 3391869)) (node (node (lf 999903581552459926) (lf 1004406082405629994) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1441187619047669808) (lf 1153055656032239652) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 1144046262788374758) (lf 14228414548)) (node (node (lf 12483649698) (lf 93468018163726) (lf 12483649698) (lf 12483649698)) (node (lf 100949364644900102929465414) (lf 8707800048277673082928) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 17114816699) (lf 100065759117336)) (node (node (lf 4094058517) (lf 6936804515414115024916) (lf 4094058517) (lf 4094058517)) (lf 6510288981) (lf 3195179) (lf 12214255660)))) (node (node (node (node (lf 4630683653) (lf 927847081589604398) (lf 4630683653) (lf 4630683653)) (node (lf 31339772796967) (lf 134151425392676) (lf 31339772796967) (lf 31339772796967)) (lf 1728667) (lf 3506497)) (node (node (lf 3691241495) (lf 950349690858405902) (lf 3691241495) (lf 3691241495)) (node (lf 12953559227) (lf 129757942218856) (lf 12953559227) (lf 12953559227)) (lf 15638257831) (lf 107212584615960)) (node (node (lf 100616656707719) (lf 6936615357632695353352) (lf 100616656707719) (lf 100616656707719)) (node (lf 1663171) (lf 8560081977201117233194) (lf 1663171) (lf 1663171)) (lf 141303419363561) (lf 10200743952)) (node (node (lf 26941189316623) (lf 7674692289463813898254) (lf 26941189316623) (lf 26941189316623)) (node (lf 62128917192721) (lf 1153051258925187122) (lf 62128917192721) (lf 62128917192721)) (lf 140204578889919) (lf 837756396002181150))) (node (node (node (lf 40134926016521) (lf 105565330604086) (lf 40134926016521) (lf 40134926016521)) (node (lf 4362543129) (lf 129753781469226) (lf 4362543129) (lf 4362543129)) (lf 1585320401457348696) (lf 3490133)) (node (node (lf 10330573028832560971784) (lf 14966718512) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 34638576082975) (lf 9002776810074652622884) (lf 34638576082975) (lf 34638576082975)) (lf 7315742763) (lf 1008898686447255592)) (node (node (lf 26940786647049) (lf 6789140484234552836104) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729796874309) (lf 1153024870108856362) (lf 57729796874309) (lf 57729796874309)) (lf 16846332147) (lf 864791188308672528)) (node (node (lf 62125695688721) (lf 104463537258516) (lf 62125695688721) (lf 62125695688721)) (node (lf 1744981) (lf 1153035866433257532) (lf 1744981) (lf 1744981)) (lf 141303352131776) (lf 109961766567966))) (node (node (node (lf 43432789811215) (lf 109964048269376) (lf 43432789811215) (lf 43432789811215)) (node (lf 94905178124558541550665770) (lf 103366038880306) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 1925351) (lf 3309929)) (node (node (lf 12550660251) (lf 950357388916310052) (lf 12550660251) (lf 12550660251)) (node (lf 140200551833759) (lf 8560118002699601379364) (lf 140200551833759) (lf 140200551833759)) (lf 16175177957) (lf 864793393975787578)) (node (node (lf 128104447385737) (lf 7010555456314998652936) (lf 128104447385737) (lf 128104447385737)) (node (lf 15906513099) (lf 1153022671488221232) (lf 15906513099) (lf 15906513099)) (lf 8523800631) (lf 92369177608216)) (node (node (lf 1466419) (lf 6936741465019331723284) (lf 1466419) (lf 1466419)) (lf 1777875) (lf 3359007) (lf 7379535391378320605224))) (node (node (node (lf 10134659219) (lf 116562057658446) (lf 10134659219) (lf 10134659219)) (node (lf 9224227824150620029098) (lf 127555966140476) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 7852564549) (lf 3506557)) (node (node (lf 303139) (lf 950373882396278832) (lf 303139) (lf 303139)) (node (lf 141300197744829) (lf 6567833615037838524454) (lf 141300197744829) (lf 141300197744829)) (lf 1144045712696983758) (lf 1144030866671910996)) (node (node (lf 128655344099490) (lf 130851414065166) (lf 128655344099490) (lf 128655344099490)) (node (lf 100949364644899552838074382) (lf 8781695110963702595632) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 1711434936395595836) (lf 105563317338136)) (node (node (lf 7852154901) (lf 7010609506107596963860) (lf 7852154901) (lf 7852154901)) (lf 6510288921) (lf 3211569) (lf 1144016568389681196)))) (node (node (node (node (lf 2617319431) (lf 954876376337989678) (lf 2617319431) (lf 2617319431)) (node (lf 7010591510958326464662) (lf 101166210285606) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 794717) (lf 3227973)) (node (node (lf 12282175639) (lf 14966489108) (lf 12282175639) (lf 12282175639)) (node (lf 35738356244527) (lf 17181802604) (lf 35738356244527) (lf 35738356244527)) (lf 13282160193960349040680) (lf 10201096216)) (node (node (lf 1035920284480454790) (lf 91268592222216) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 11953940565910645915652) (lf 6936777505910978658346) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 141303419347177) (lf 864777994168942608)) (node (node (lf 25841409253391) (lf 9002857862773317533710) (lf 25841409253391) (lf 25841409253391)) (node (lf 16174948559) (lf 1153024871048380472) (lf 16174948559) (lf 16174948559)) (lf 9445881521099197104318) (lf 837756396002197534))) (node (node (node (lf 92919001325703) (lf 123157516910646) (lf 92919001325703) (lf 92919001325703)) (node (lf 101717107875993) (lf 97868346441776) (lf 101717107875993) (lf 101717107875993)) (lf 1153045214564909264) (lf 3440987)) (node (node (lf 972861642219094152) (lf 14966816828) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 69823216672815) (lf 6936768495413189017636) (lf 69823216672815) (lf 69823216672815)) (lf 15906726091) (lf 1335340)) (node (node (lf 57728186064937) (lf 6272640657369000624136) (lf 57728186064937) (lf 57728186064937)) (node (lf 99135164195684672269221896) (lf 1153035865225297962) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 2007157) (lf 900825483422728208)) (node (node (lf 35737416605713) (lf 134150351650836) (lf 35737416605713) (lf 35737416605713)) (node (lf 972894631594852500) (lf 1153055657777070142) (lf 972894631594852500) (lf 972894631594852500)) (lf 3547567) (lf 123155906297886))) (node (node (node (lf 10604372102) (lf 123158187999296) (lf 10604372102) (lf 10604372102)) (node (lf 105016045559979) (lf 134152364916786) (lf 105016045559979) (lf 105016045559979)) (lf 1925315) (lf 3375473)) (node (node (lf 12617728148) (lf 950362886474530852) (lf 12617728148) (lf 12617728148)) (node (lf 35738356260921) (lf 7010609514903689986084) (lf 35738356260921) (lf 35738356260921)) (lf 69826572574767) (lf 1144016570873266234)) (node (node (lf 128105521160329) (lf 1153018270757289992) (lf 128105521160329) (lf 128105521160329)) (node (lf 15906513093) (lf 8707709976285125509168) (lf 15906513093) (lf 15906513093)) (lf 17114783927) (lf 900803493190008856)) (node (node (lf 837769598262853778) (lf 6789194534027151147028) (lf 837769598262853778) (lf 837769598262853778)) (lf 1777815) (lf 3490079) (lf 9371810772940340330536))) (node (node (node (lf 7748434236364146507923) (lf 9372026966613175435342) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224227823600260169882) (lf 17181409340) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 15638241477) (lf 3408255)) (node (node (lf 1368227) (lf 1071972721602969648) (lf 1368227) (lf 1368227)) (node (lf 106115557171377) (lf 6936777503711955402790) (lf 106115557171377) (lf 106115557171377)) (lf 62129856946225) (lf 15033983072)) (node (node (lf 33538124898341) (lf 8560027918612425900046) (lf 33538124898341) (lf 33538124898341)) (node (lf 8191291231262545068174) (lf 1153055656837546032) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1711431637323710524) (lf 113259898847256)) (node (node (lf 3825508373) (lf 91270471270436) (lf 3825508373) (lf 3825508373)) (lf 14564368537) (lf 3359031) (lf 14227767340))))))
set_option maxRecDepth 524288 in
private def p18827 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15a421382b50aae1612624cc4907920f1c5f34c3788620b5c61b4cc9806e01d2321c429199116ee31385c68007000c32185ba98db10a46364c0d82023032668c09301652f5621482c117a930e62178c38983702f405f809f048518de32686368b9b186c2e645c9996a1722313c67d0c4d02de0808c1a815f02dc1e480ae999f32d430943bd875e0ef22e0c3af0b811986331866097db183c17743a387462fb261fc429187d3336150809305d630f462b4ca5885206cc02a8ca505d9330e62c861097cf109c5f34c6b884e31aa110c423083e1594661421f843e0fa41104be797ce0392665c08d013e0ffc0604c71886231c261cc2d3187133260728c87987a0bba338c37900c919961d786648c0b19c430245ff8cfa17fa221c0cf0862026c2018bd917fe110c17b82fb190e037a639c41118e532ce0f68a068c33186c30c464b8c960a1c6594cc78d0618ae331862a998b00d405a4cc38b0a31f421b4be188620b545f04cc1840602c265fc0cf190132761d78c9c992310c46484cbd87ea0e4c21a4c91858e2f822ebc60f0c2e19f432685d70c9632440724c6d98da024c32780e50bc3186c2f04cbb94c629f41008a0899730874300c6670c0132de3248cb58cce174a61fcc3f01c932ce2e882ea8cdf19c4337857a98d3183c30b867d0c9a175c32580e5081610da61dc2a918d231e233dcc3b0cf532c621782cf0b3a10640774be9812a0acc5f44c838846033421a86450cfa024c15b8c82995f10bc1678bd8990b32142eb4be987ee108c0668be901c915b62b6856b08cd32b61d9856b0a7932ae2ef85d105d932a60d28b60994f10bc2b782d50b450f061d783c0877b0c841de4ca58c2e31040734ca388f61362172ca6505ca2912650c3af0779327e326864a993b02341e04c9b80f6077a5f4cbe9016532660498c56992f15bc14c4c9584660baa649c23305dd32461e48436991f06d41774c8d8ace0a1c2bc4c8b89ce13a42334c538522314a644c2310439321e0618023011131262138c48990b19f43224c838bae0392640c4310596029c0774c7f851615e2624c4370c8a19f42eb867b189131962138c648b9f08dc2e74c4d87e60eb4626463397b60bac32585d18c9a185a2e7c3ad07e6024c04280b30b9e174433e86710bae18cc072840b077531f63228c7b8cfa19ea63cc4270aae0aa42c24c778102037a63ac08d01bd31ce213855705821612638c2d1014e2f82637c40b0af131b61fb843698d71614634c67b0cfa183c1754c67855e10a4632c41f0cd2314433783c70ce2191c21b4c63819a159c214809703b20acc12c86050ce217640724c618aae0aa462840898112003a62fc0a717b13176215844298b70ca41a64bf397e615e262cc6710cdd315e21482a1019a0392107c1d9041d315631b864d0cee15e2629c57917e62f6a31ac6670c69129e1d683ef0776129c5ed4c51884e15943348585189f19bc338867e989b0eec0598c4b8c6619c42e84c4981ca0f4c2c24c47813603025f9cbf30cdd311602b8072988708b41754c418c9a177a61fc2eb187b175c61dc67d0c1d302e04f855f044519a62b285788bcb10ac6054109803204222e0c321077d00ee01d85e50cd2170261cc56f186f157c2ce407d88ba118403e81e282eb04040ba4c35893613ba619c529039d05c626081709863117426c465b8206196a617c04f033e05b218fc311063d14ee081853b03c118863218620985b0d7420d4c2b86b6106a614c31107720c72613c47d183917c625d84d88bab120408845b98be216e46044477862211dc1dc831e8b7f02d42df85d4984b12140864c238056047a610c489021b03f4086465b80f6304a2dec5bd0cb517a633485e48b7316e42f4437b862a00b41bd8499066517d625d84ee8ac3179433485f48233119c007811908ce003c2b080a9044d307e2fa81c8983b14e42a445ef8cd617ba60dc4c102e5306629284d8822303f40884c178626122c1924c1581fa120408645ed8cd217b2332c3fd0781187e332861e982714e40f14c11829a042e07e810a821f03f4245810e981f132c0ba4c0d898e05ca605c3fb0881302607d8021033e044a603c67d0bad301623f84ac92af040c06880d303c525362a287489293007c2488112928b215c49fc2370ef512c6258893f129206544a644b1896225140c78940896306740c68956895f12c422684ae980710ac1d783fb07d524f6097812312793006215839d06a60dfa5ffc0cf01d92fb62168bec97fb131c2784bfb899205ca5fcc27d069f15cc2b8846686930d3c1ed8348898b03f4245811089871314261841a97ef03440074bf5880a030a253c647094b19c43194447894e111c2524bf38ce2191a5f8ca0d029a291a2c6c42f07d6163420d4597885e0fac2cb841a879b0f4c1e6858497df10b4194835307360dfa5f6c3290705167e2b7859e887f10ac1d2843e97d70d4c1b344f58ade14ec0f14177898e05da279c4f508ae13ca5f4c5d70cfa173a5f3c58509cb177c326868484ef05bc0b980d309920316265841a817b03141ef80bc84eb09dc20c82748973123c25c84e497cb11f42564be385060baa5f0c0d701dd2f7e116829d03b208725eec04506952f6e21183ef083a10da5ecc0cf01dd2f5e5eb8237046220da5ebc777045a1dba5eac09701c92f4e211839707ee10ea5e8c07b03c1) (ReplayFast.packedGroup 6 0x1e0462e83ed016517ee145822b084215141078b8d0bf60bcc31b8b9307760acc1f987529adf17dc1208d6f195d35b66b6820e8bef356c120823b0bed364e107884e9b1f05e40c3818516612d7e0bf818116bd3636244811092930c9c4a44d0b806a342a6c2c409086d31f62c48c7d0869125604b80950ea5124e24a849307d535e63c083f7110535ce0bf8185163535c66b88d679ace07c46b94ceb812a33aa6bac095016535c653e8d7514bd356e115823b048202046c28d71052e152c047807b1ab636346c74d5b9b2235e416087531ab61ef26c8c76f1ab620f26c7cd89150607c452c4d8d852e0a6c17d8d8d1b1207c45304d718482034c1638d709b1b0bec6c5c54b1541362653882fb14fd361e64f84349b0b090414b82c90b7a360e03d808e9b0314e45e84d7f84f22fec13a4d7d806a24ba6bdc6350ce615f26adc4210a8a356c62680930f5135e64448789108635de2108d5a9aeb07b450b4d73840e28126b3ca5703ea28222fbc22b1936152c6b387810a8a17da6b3c0811ace0fcc21085451a0a18d43398c7f1ab620d26b8c0ef1adf02840474d6d8c6e17ea6b5c3a90889083e145820e9ad3317417983df01dd32e64268cb90f0117de3b9828b0bed359e4268cb9907a222466982b5012a07642ab8cb90d0117de3c4876f056a07645c982f3171917be2f785f69acb0e5c21c4d63854e025c69ec42305d516f60698d3c89a716f42694d5b812a15146ad4d6198b215e26afc4df0b11357667e83749ab708c462642b98ad20ae42c24bd597aa19126acc39f0701355e18b841a9aab327c5ed4d45858635126a9c41d08693546276837c990b32145ed4d4f89ca16226a6c1b700aa01ca6a5c54518fd33ee15c8cfa9a9315942ab8585057e1e4a6a3c2bd1a8b0154074456d8ada166a6a1c4cb02e5350615b80e69893033415d8569189134fe242811098ff159c63f4d3d8ade09e268cc0571a320dca69dc05701c5343e0668d0e8bc7188c2f1493d812e24f269cc55707aa1a0268ecd1d01c5182e12c860b0cf134de64f84369a6b14dc2a44d33813a012a2e0c3ff011a1702698c56f0b4534be04f80c29a5b0ca41be4d2b807e027405f4d29993e10e2693c3dd07d202fa692c3e90181348e5fb80de884b0c9c2124beb873e2faa29ec1dd0a7934862ab8c529a3f026c5ff4d1d87a20dc268dc2b3019a33ca68cc40f01c5345e63d86270b07159426e8583079e0dd268ac02702c5344e16b80ee9a230ebc20d835b077d343e15d8cd89a1b0ea42f24d0b8126015c0588629996a18a2684cc9708350d0619380570c5218941a0467d810a19f468244b5896a000a682c421010a3412683c3d1016934162a283ba9a07157c16b85a2927b033449e4d0180460122212c057084933fe2b7859c99fb18ac2ee4cfb89be161a67cc32506cd312e62580ae99ef10342c14c73882216125eacc0718f631cc5ea46298bb618a42124ce9812a08c405a4ce789061362671c3550835028e05480a2997b31040744c8386ea331c2c34c698142003a629c5650b0930be1ef8bfe92930f54340858a8aa30d4c1be454b8aa211442a5493d8ad20acc5f3444b881e0dc2001c003089519f662580b08cd70ff42e04667812633a2331cc070c8a05b232ec0a900520faa051c0a3001d10962128ce68cb3107c6294423884631a22ebc4230bad09de08082768ca30fdc64144a7883a129a2e7c4290b9d19361048ce28c83108c65e410988f2042230dc0f9185d10ee096893c863704cc4a440e78852039a0b6c4230875044e07c811281f703ec0b6431186220c6a18ec31106390dc6212837087770eb41dd4439884610e22c2c4270b0903ae21480ea81c710a407140e9885203a22c3c4270b0d160e21385828b17109c2c54377884a0dda1bac42506e90dbe212836e86e710941b9460b8c36182a2fec61b0bf918f6326863c8c3b19ac30e45cb8cc6172a1eac66707a917e633385f88c7719f431d46038cfa180a306c60d0cb918fe30686588c471834311444b8ca2112a209c63f082518f632084128c7718f420943d58c760f5208ac0f9022933d623e854899e7025c072c42901c933c61fb8435884610d21dec3fd077933be0678ced813603ba2c4c4270b11326e0818c9a88ef005c23b4c2381fe308a5ffc43117fd304e0818c1297fb126c5fe4bfb82022fea2cfc42f0b3d13d608184f482ef04040bb432586260c9229ec3b30a7901fe1da807e82df04040b7444588561112220c42b0881047e07f811e823b03fc08e411b81fe046a1e1c3af07850efe1d783be86ff10b41bf4333862a0cca0b9c10102e50e06216838086fb10b41be4383885a0e0a2d1c42f0b45166e217859a83c7040c0f141e1820607820efc10303bd2f460818bd081e710c407940ed886203b2077c43101dd03c621880f08b3b10bc2ce45a1885e1682656c55b195905c60808170981f0404607443f880210fa1d5c42b08020eac2204cdf8802337a07ac43101e933ae20e8c4c97b310c45ec4ce9810a02ca673c0e3081e0dc2672c005011d16fe2df864e98bf10bc16b8c5e99c7080c1058ad299c318142ec4cdf88560e942204cdd81362f8221bc423086d336e1ce836699b310a404980e48cf719ec1744cd78c1e0bb2312c6670c49335665b80ae8bbf333c05a45d38ba6199c30982ea8ba3177c2e882e699a7)) (q (ReplayFast.packedGroup 6 0x34540244cff859233fa03bc07717b1122624485489aa714fc64ec3ff1939321e144816b04b5316e6688cb70c692e4620880e6971703341438ca4874310041d08c5a96f701541558c8701d12d0e1418ccc96630a3c0df82f096470abc61f841118d5022e045800e84a30404007424f811e037a126c24d16722e441288ba6849b093c598824d1645093e129824f17152c6622a845b095a315255bcab71632061c0bc8b4296332dec0c08b1880ff026403f4d2587ba3492199c41717ee0fac22d83329a8f19fc30282588483113c1204d1388020e842204d0b87be1102052c3db088101de0528077001d158609785608ab315142ac467d87e619f232cc5450cb132961558ca49697080c5a54b5f82f22d7a682c0971a8d31e62b28c7899f7029c689410987e6341207bc0f7021133ae04d8c9099b70fec1df4b17847a027c58b4bbd89ba2ef42c34bdd9956039a5d9c387064e0dba593c0d701d90b96189846308a62c9a170c2e505be0b845204b3d967a2dbc0bd8bb28bf715142fd4bc79b0e19da5e2c313062e336a5aac3fb19412c9e2a48ca095e715d420d495b87e21bca4a3cbc516da13fc5e3493398d227cc0f389ce8877053c08641279266049c21d8aab026e251a49ec2bb11eb1614478c3d301c909c6138841a91df23b45938187161d23b60bc818116a923ae2028313062a12ac5ee48e1885e0ec418a82578abe095a46ac3ff15e5234618b83151aa1049e499895b1586049c57e47e982a2305212bc09f07d5095612b841104a915fe0e1872c8aef15dc204857e8e5b133c28747278e4e1fa402a872c8e4f016c02b8726919310242088c6c917f22fc46488ef030a2342464c17b11c122fe47a88d502fe23b218dc8bf1192062c457427d8206040413e40f981f20c6a470c17911c123a6227810c916f22bc45b81791165233e45788c9030e22da08ec4970239205e0668cd882af12040ab810c8fbf1f7c47888d5024a23a23efc7df119e04d447547df8256048c46e4791896e03ea24dc49b0239046e015811a823f205c02b8730804f009c08f478d8aae24f23c5c42f08621e2c21784310f221e3415d87de8f2310bc21882a105461e423ecc14b004e126c08f478b8faa1e2c15787d899d30fbc6a94cb98c7e17aa658c02300c1308e24d8c2296af100c62e4b4b83f607fc5734561804212440cb81c90ac2044a4f2cb4b13ca08145644b4b83de07b44e4466380ae0e3c33180e69643138c2c34b1788060302566cb1703fe07a45664b1795b207cc5c144eb938228640ff8a6e865b13ac196837c89af0d4c1cf84d706460d9a586c3f502d92bde2b48cfa95e702341df4941820203fc0818af716422bcc0ca8b0c926b06743624933926a04e40978141126524d649a813d0252250249acb4b12692ad655a8b2f15c605e45ae4ab5962e05ec0c28ab4962f2b0c0bf8b16969f17343274aeb969e2d5c0f581e716fe36345634ab7956e2bac0be8ac4990b06044de4b4b82662a925a4ca6503ce282a580c14f02152ab65568b01169605e45664b0182fa060455d4aad96462c340c38aac95ef2c040c7819d15ed2c065a4818d160131a66348c85159e080c4e34c85840207fc4f54c69970a27941058ac898c70fec62e4c5581fe03f40b24bd597aa10da626c0811ab52ef6206836e972714e44dbc4830a9120a62a48487077d1a7e2a483c28d3706bc0b58b108ce72f6430480a5001d18e62b385788c6b0fdc21b430b852e0c2a2fec0d701e117de6428cf2848311742a640838106342c0f981ef1411020e4d88a57040a2812028c051047617dc41e80831ab6213414581d904820a6c1798d88848318240ef8a5706022982041c051047609042fb80830a9635e441e869b0f7a084442682970bfa0af441345fd8bfa0b2444482218aae08822fec9b714e2082454142118516318a107cce104b101462fb8d5b00a102862a284a680a31a6c20e83ef0bee090411d822b0a8a152c02880851a0a18e431a85fd0ce602846758834814308ac1458567041e27e4108857d05fe278c0c387ee80a31514115876f0ee6014414580a105e60bec5de40a18ee61dbc0ec80a105621d9a34dc0830bee090411d822b107e1e0c44183f3010a152c2a28d050c7217f46c9829713f20a5440040a197b22e4c05081de8c7b0284648460981422f62303c0cf01bd15660428c4c8aa7029463444b589c625da214c5a90851125643c84e1105110a662e83dd07be32c210ec2cf0b39086e0428d76810736442fb8d691ab6090411d822b010621343c087bd043610fc62e886b07da1d2468d80350bb632d4674421b8b5232e2041c2410bee020c6c840879aba03aa041c54b0a8a08ac6ad8d6918aa01461d684950d3e1a6c3b9875303b203341598429084215142b3828b04b2181c30486030bf21804620863d0cda083c106821b043a03ac2be80870106154c2ac8051004211d425a4d91847620f4120876f010a17dc6b4822b1b2135be1ac841a9ad3033c06f83011ad1356e069829701bd342e4da81ed1351315604289be989b10846264be9864e342a2fdcc55077517de1208d5b047617dc41a876f107a0fcc21085451a0a18d43398c7e8bef356c12080810bee21346bb87728bef07642b385f70a9608ec6ad8c9b048202041158d6f092a0a2c2fd87810f7a03341598be904b2220c30385a9196a) (ReplayFast.packedGroup 6 0x3ec089820703da27aa0f7c5f303de2b9c0fb8aca83df07bc1048ace8be7271c4e581f1139d044e07d89e703ea27e207dc20b040a07cc5c640018bd617cc089800101f52a1653f8a8505ea294a5f1c23317c535d61198d749cab016c04b80e8998b0fe46624e5381022c5a728c02300c5326e4d98c9b14a9312e0428c4b021134ce0608d3301791976217855f0cb92fb61578b9103662fb2727c08d1ab527b64f681ff03e62e1a4f6c9f503ce27b2726c9c103e62982725c00500c52d3e5a780709c9319dc64f8ce89c8f026c6574e45819a025c15980ea9b3311a4248833d0a0e12822f3c46d0bce03e25cec38f1a3103562d58d6a80ff011c00788e701aa01fa5c2cb9d159e2e340fc8b84973b366457381e7173936660f28d989c8710c40678d5686e7189c63d837299b30abc2b2858709ca3362720c2370ab138fe2d48c629c7b08f46654c4799de181c1798c469c770df41c0832f00bd0086010819702252b5e55e8ad7025e2a9a4e4c9c903ee2b6a71cc0cf01e138de18082489c430b745eb44c9899205d24fec9fd174a07fc5774d5f855a357a647c2a5191d33de16380771ab5331e2af85a286e70dd41b983cf19ed038e1c78db10c8a3884071458b81d2039c1e883d3081e10441bb8cc70b1538d62b7859a8bcf179c30e83109c670cec18849f394de29041818a6293df27bc4f9820713912f8e14e8be298a317ec1e38c509c630a441578e2f846e0baa716c5a9061138ae11682e690f3170443c4db18c4e301c6d840e3887205b420380e29a33107c21c444b80ae301c313844b0536168426d8d189c530aac40a43c5855e0e3c22586450789389e003805e9c4b107c6ac455d846e2d0a29ec55d0a7910961c584249c47070c3fa4d85879e162a5c8c2c3172124f60668c7b180e15a449e4d458a8a213267ec05700aa208a5c8cc07172235121e2c057071e36140b6840b080e0f140738cfd06e1038e1e480e2972301545c84e21881610e2071c05701c60dca70fc05b0e69154627685509c3b0a9c155880e9ba337443274e1b871e112a70cc3931619385e04080a09b0b0e3c21c844b0c89358e1168d629ac330fc17584111ac21842211cc0718f6161c2c4841111e10f36157860f0c2e108c63d8c9f1b0a0f3270ac5650522384e1168c3a9c170a547054d4598f6301c16183cd1a8902c665b80b09c2309741134dd39b1a374c0884e0f8aca15ea660ccc1016938361da83b303c137a61498de8977b16241e78bbc9c0b016c7024cbd993e36ea5f3cbe7164131061fb82331ac52f9e342805b1979232664f8c410c6a102c66c42c187ee024c160855717aa23242058be69c17133c2bd4c5b87ee316a694cd290d0938261618b208897189c603805701d2039c1e8844a9c0f024c0744dc387ee36ea2a8c42d06a60e7c6e185509c0b0aac0744833856e20ca701c56f01a610bc13d8277181a0f8c6984e01850a38026abc3b11aad38060d682ec9bff107c2bd44d789da135a24cc49909e137f620f86689bf713b42db48078542201a6ebc1d316fd35662b384cf1bad1f1e0df81c50f8d135e1a98d58865b0ebc2168353073e0cb426b4df9871e015c68ec627180e10442068d1c877b19ac32d83bc9bef0d8c1ae837c9beb0c446f9c61d0ca936c602b8d199a320f441ba4d41819a35021cdc353073634b226bc4d71b6137c62af82cd0b4135461a9839f1aa1350602a8d409bdf107431a409d813a003a6f6c081078509f6069827c9bd706045174de983820bb26f3c5d705d934de69b86169bcb025c15380e8900f0a9c40342df85be0b8c5214de385c229c26f0c103020209d25fec55f05a634c41148bfd04fd038e31685e101c5322e2af82d3191634c26efc2b318d9377622b84d89bb710842fd4dd988c213626e5c2951b95375e146857a9b4f10846d34c6d883e31b26eac5290b6d316e20f8c5a84b7338412d4643854e025c32148e991d205ca403c2ab100d374e19183c29ba318641764dcf875211026e6c293037e0bb26e5c4cf0aed3726015805e81cb32ac0724dc799ca01226e2c40316ae11041d485ae9b870f8420d4dc1873a02942a84dbf873a11026dec32316a936ee20f84369b6f30e46db85b68ef316946b547158e2a0e441ca87788e2b1c4c1c487148e5b136c0e0872c8cc7033415086629b7313b46da482b8c320a441784821905613b44104db78b62146c6dac55f05a634c26d9c1c705e136c61a7841a9b5f08245364dad87f60f026d5c1c1051e0bc26d4c5c700e5369e04285fa9b4b05e457444ad88f612b2337c611082219ba406c2ab054e20325bdc1b316f5368e22a84650a9127964f28ad3170207cc4f7460b8c1631fa579c45308c6152256ac46308be0c5c5794493892612b2481c10715a9116e22a845b01fe03f4256816291cf008c02f48ab91ce22ac0f989029b4300d4498441387aa104a2e4c5c900e5367e22784510ae9367603d81e29b3706145764d9983da2b6a5f2c16702c2125c5f24d9781a615bc13d422387ba0f7c111434b8a6e15d2195c32b00860d2a6cac44f08ba15221b8c05706e1364e53589bd015a24b26c8cb9d040a2b6a6c4c0931a752b3656689f1139a079c4f44d8787b2106a6bcc32b069935de1e883769ad3120c2a34829966e2c6c0c28ab88b3f20a41e042c98592167a68acd1502cd205e15b88169a2b))) (q (q (ReplayFast.packedGroup 6 0x26aa310c491140625c450e80fd005605146c68a4114a2080c0f58111135e28fc229807b001d187606e89a88bcf0c0c6c744a38946247c0a1891c8947052c0a789fe893f048423984a288ef280c0a984719b1a290406e8a51040626ba236c91d124605344928d8d01ba24bc101891a820b11cc010817d0306004c2668e6514860414090814f02a2050c4938a771442005419d84911cb211b2223c33b002a179a082c4cd0026042c7324021802628040108a2d020a28bc0c48c11145104160108a2d08e228c40098a010216054c0a68921020a36ba010c0131402042c0098a011b1a008424f8a2e804304842388a31002628040108d8d0fd22c040a18a3b146a248450d8491063a36ba010c013140211c4518847300420cd40908a291b1a28ec0888481146a142422386550c3a36bc00b8c2888e3004c2628a008043004c500802108ee05342388a2f145a363424fc1fd147511c66c68a3b01ba11c223bc01302162802238cd4d135900860098a01021628a40c48a2f01ba004c5008021124226b40828a311ba6305a082c013140228a46c68a3b08e2041431086571a9a04840a28155143628d4248833b0a121282082c011002628046c68a3b08e230a419d85d5146900860098a0102ae28d42348105145214240c48a2f1b1a28ec0858121028e286c248849f0ca619542f4861d004225bc0118049193a037460b89ad08ee28c2082c01316022802009c4cd1bd6061c0c08a290026248408281ed85fe05640e64105820a399c26681ed03fe32120f6c4cd01ba37aa009c181099a37ac0098e691b5d004e0c38181145213346f582ff0026056c0f64013830237d42668187030228a46f582ff1166004c27c8a3d0a9616dc23ac0dd19b5004e2668e01020a22cc706833b027a061c0c08a291bd60bfc00984750622188432b84a10922286c0a481cc916706042668deb1b5e06040c38a29116613347198deb03e639a451582ff1cd6036c6154e6b84ce0a62734c10503fe399a706ce0d1419399e5038181145939965008a1303062822719c8b10302231a706ca89030228c2642cc851359380651a8181152d37ae700818b1bd5380651b817f14f137d651d8207041628bc6d7c0dd1359128e6fa84a29a9b080c5164a71840629022f1c3f31b4d108e15784228b07178434385dd0c56015c2c140f78bc603da05ac3c701692916522830314e1340e67d84191a0534ce2a983ea99af08f42af8226927b0abc49e828719ad34265c885c71a993386193838b06e9320e2718c8299ab10346d74bf58b9a18641778073045600c45fa4cc983660bb2623c08d07fe311a03fc02300fd321e66780ae98ff06ec6644c1b8586039a5afc1b105cd2c665a784388bf710841f885fa93472d5c02285ae923331fc3368677180e327c62b88ff879236ea47ecce1190d23ee0668c6c8c372d7c323421f820603fc10f446d88da38ca2f6c0d70ade0b5413d44498bd217b460484490c3522d648c833b1345201e14f8e008f4b335421b468d810236b232ec28705261fd22dcc00700c5163624884b70b710a2e1d981e284a30acc145404596ae16a40228d8f19e50116128804516ae16a42d2833288b702046ed43338e8621840db881884a3011412882df836a071c39a4251808a2d5c2d2815f8e9a06cc41740b9837e1a32022ccf306b2011406c842f1b22201c5ab85a90cba22d406e8e610b2215bc67782df047e1e94730404588063644403881116ae16a473085a5101219746798d2b017202fc060804502be08fc2c6839d17fe16a41ac8333148a0944069879c84a3037c60d8299192e0ed4706825104fd0cce21785950b261644199841b07c2116a2c6ccf3073a018a22dc58d06c623ec47f84fb11f902e632e8d91100e20445ab85a50132337c22d80b91631306e21783591a1122d645a841a900f152c52847e18a8a1ef23d2ca450f3b201c3cf87a5053e1e723cfc29d054a1e7a32ec10b08062d5c2d4865d183603745ab84030cba16a460d808d0a96294452182071405197666f865c84af10bc12b465d80961f8404084031a662d5c2d48243116a19723f0cd91135e2d5c2d4854b14a2398405d8a41046a15143f04ddd889a3772731c24119cd39862a2885c9b2333cc1b088d49023151437948098a8a221224cc8110f420acc404409d87d6130c24c4099813202726c7c52d03a52d7e252810895cb100c6e749ef93de363c5af8b1093df2afc572817d156119364f7864d1b21397e1038ac89cbb07c45c24e5b9cb607ac1008aca9cb72b4c0fa8b80858b01ec5e882c503c513d6166855f181613d42ce4087864e0e2c02b808687730e446d8431d802211ac19d83b9063a39666f984a29caf09940f14b2781362c9a65eccbd0ced351e2b482b503b2351c6694c878ace321a72acd3705d938be20f8de387ee10dc32786191c5d36be1e7837699c7338c2334be3854a0b9c61e8e548c17107c1fb8d3717c50a2e2b381d90516182a679c403088131ce1488e2a879b183c1e685d718f60f1c6394c3b85a233ba619c2d919dd2e360538bd8959f08cc61d49eb97762ba40c08b368ba30abc2118cd685c308b42e88cf285bf378c17082df14c516e62dc861a8be70d941e14209841226d453e820314c5082610489b303fa26fa104c1fb1b5d07be19c831083db30cc51e411383e607dc50b40fb83de) (ReplayFast.packedGroup 6 0x124030803500ae244a1c4c6eb09ea1c0c66f86e9071210ac125845f08c60ec4383857515aa390c06386ab012611b434a44f581aa021a265c6510d990e1e1c7869481e300242d380f083c7136c6f840f1859e018c078400d88c6003411e82cd03c6302a1bac23d09e90d065968b15030a2aca0e2c54d01f5021e37283410dfe1bac043896d0de62f6c3228c7b038a1c1c2b482a316421b320e2c6e506821bfc3758087038a1a844b686f317b619146038c990d56182c62f86d2838b25b437986ff083a0fbc20283750e0623ac35d8695038a0e3c21a864f071e0e1c33186aa870f033c04d8cef01da0a6c0298bf486eb1bfc18b83b1062a0e34674864518f6180c38388e10da60dd435580cf0136165c6774375853a17da1a0ccdf010f0e1c04387030dd61bfc374838d161a107c3238c591ab21b02043c42b04960ec40438341019e2b521a0c3870e06021c37286eb0dd21c1c35583270712180c26e86830c560dd402b8694810f1ba41c386e50012021c721806317fe38e41ef859118b9021e02286eb1242256c35086ab0d2a32642ee85cb01260334150838b006a015c043834100e6140c38143878dca1bac00483870dd224f42658061008a1a84490895b0012011402483130d2a1aac1c580350126015c1d488b50681132e2d28009099524f6231824b08be15d472186c10d2a1c1c35581bf1279132e62e83df09950e1e1c386e89357016436643878dfe1bac1c383f50dca1b040b6864f0c32201c366496f966e2d940be8bba92db0ff417249339b1a2d52490c3fb05c9247e65f88408bc3015c2b483910bc124760668d888c3b187463481eb03ea272248dc3b115a922ce5c288b31cbe396a459cb8503fa396a43fcd2919a51a1e0ff8a548d032b245a38179163917862f086870bba18ac26e82bb1b0a0dd2333c5751c85195e11686328c070a8c32942598bae195c17583c91b761914323860304b1195e20f82870ace0a840668c3f18ae1764302825998b209640f58c8c8cab025469c8cd28ca715a426e85868bef03342fb462f86260c5c1b346298856034c6ab462387e60a446d346218aca196230fc43101ae355a30ecc69126607a40f98ada8997018c5ff43e79bd63992110c2bf04410f8e3a787c300ae21fa134c3e707c6132c0b782690835144620f8e491a950b2e16788310596203c30f8cd30c3e1444300c4210c39144641382cf1062187c165880f0aae334c34086010a22311c3b345118596203c14d85108c3f0b1c40a461d989e352a306cdbb078e314a2f4c29513dd07866bf817308ba07822f3ccd30d02180415a85570a2117266aa86848b8b08cc3b045c381262dea245c093091504960928b528b7708dc5f64511812a076464444b980a62c62251c23d1a5d127e20185ab18b9123e1ee8c5c891708dc5bd4471872211c223bcc7b0c4e13741c88bbc88e7337c3fd4471855e13742c180570b1511b619384dd00ae357469d4399846e199a1b4c05707160c9c0498629198909861168be2818b031413f424f857e0ad43f3421d94aa32cc53141ef8a8a021408482311ad907b601a832700b20e2c03985bb06e9073e582813915f1069611b8c4a833f2bec4c7819f162106861da83af082e093a078c0f301e20fa420c821c820b015c6d88da8815b00d42e48cc4807b32dc6ba402188f6144426c401784c2098c61640159c760192009c4cd002602b473280210532005450680db115e22b400b82671855005e00980ad099a399400b8e6701ba26a40f48a048043004c05684cd1cca00840be803d140502b600b8015015a13145338d8d1516037410189b8815b00540108183098a29ca00bc015004205f40c18013099a005c7328a73148605340874017802e0444085848b17e1005e0568a03141a005c1b08a0e802f005c0f6405d8922041200bc50705fe11a419e805d12da069400b89ff029228541cc81d28293123c25086530bd2068407c40178292005a0d2c1210266005c4ff405d8062014c027801d00d2073c50a81a506d612e40f7805c839f24744b6833d06d227fc0a482ff039e0e6628e8a1886d312440998105894232e460440ad820a02b20f7c60d0b89041660884c5148d0056010817d0026041400a81ef015a30442ea8a4a815b280c50882ff02b602b40e741ef802a004c0f78e6714220da44d481e9140a309c1bcc203142d0da606e810483df005408285d501ba363454c8a69040626ea056c52914310056082802102fa004c00a833b01ba02b40f7810b029a054c49141ef940607b60f6891c82370ffc65040ad802a0cec010817d002602b44d4891b160226ba056c013004202b400a8105066e283c0be8a030bce2862056c015067600840be8d8d015a29c40568b0104062492056ca51160224ba00ac02102fa004c00a80ad0216280a056c0150216004c0828015039a00f61818a18802f37240e68cbf023500560828021002600f400a80170c3a02b40be814f08d902b60be8477124500f6082802102fa004c24f8491007a280c50e814508e100f624f8491020a1954009802102fa041424f81ef0922128c00e812108e627fc0a48e670622188c2e1803d015a18720f7c48f092211cc31084a30cae25b44ff8a150056018c1b48379141e141c0f7861f0c5e0e642198a19060614742db4657892219560a68143143e363451280dd0406)) (q (ReplayFast.packedGroup 6 0x760e38dd0802308dc178400381260abc2b28e310a82150c11b860f0c22184c6358c3f180e108c62c8cb5078e155406480cb1c0e383c6608cd10966007400880028d6f0b0c02d8c828ca70aec329413f99ee0a5c1638de081ef03dc09f46b581fa03fc62a8349024e1a2435a83930d6d048e6128122936b1154232854901f703f408180fa8eaf08dc11a87568f4b0fdc3d249ab82f22cd2471ca3b142e05e452843418682238c0bf89aa91c726d4570449989322e1c56882011731235e1058b4c9143228446b81f711c5236646c88a303ee23920b4c169155926e6550820b1381126624c8add03ea2e920b4c56b03d205a20cdcb33033626124dac34102f62b024d5cb2d02f22d6a4bbc977135605fc0c28a289357280c0bd8a0092ef28245178179148520a641489771b4a2d924bbcd7302f62b1a1bec315062e0df4006497392e62b4c592817916a125ce4b98b0f030a2aba4b9c17f02f62af24b8caa3154a05ec554496d92da2bd40bc8afa92db06140bf8af082d314d40b488eb91d62712476c19715e915ae476856a92b7004c535456b8ad62af20dec107037a2af247ec013127a23f4526493d802628da47ec17914250ade15b883091e3051c08548b5916a0442477cd8d194123b64778aaf02fa2b62475c53502fa273223ec9ed08fa2742107c569019a0aec1078d0e9167132420d416982d205e445948e18416277c0bc89d491a327f4468820104062742468c9f504162b7245ac44f02e9096e066825b1a3522ce2b581ff13a6168e0c089e08ad723b4587453593b2274c0c389c2858b2a5c5448337152109ee069827a843b0e5c5a78bd2840b15ac29a85a283e308140f882c51b02114408682068413318c5ab808e83e307c41048a5703f207f45028c2114bd08260f381eb03ca29f46108a0883e3298c52a821d03e23084536420584123084102450f8cbe143a29dc2750a7609ea102c20514c628240ff89b4840b22cc5038205136522ce0fc81fb1351081e65d88b3040e07f450348b394da07e450b487f872e2f1a32dcb9b15be21fc10081ff1752196c4fb487f97362b7c0f38b889067151455047d9806a24a23d5c5af08891e9e1658cec8f3f0e74222479d8ade09fa3c8c2ed0c1e185c306cc7b193e1832383c4fd0a0a2932312cc9b140e07d4536449983ce07ac57742bd93fe282c10c8a0485631e7424c862505620af43d5462590661e9a2e2c5c50fdd17be06682a10bae0baa2cec23516bd0cfe1fc8625196a341c19f41c9839224ac4b98067149107260e4806b00da244a0e4c92300d225c201dc5a30a3a167200fc01f01f20cf4008803a809f05f40338191009e17bc0e4427384e636742c1453d97562cdc0ce8b0a88ff2eac5c78253166d11f656e81e915a101ee03d8df086eb03346ef430d88fe11f4650407b847a14f41ba8c0b061a01ec3ec80bc8dd70ff42cf46d387f6167a35dc3ff0b3d1a1e2a2883c8cc704cc5ae428b876a0a2a328c39d06a633e2326c8f118a5190e2a28a6c897712ec6734027828e009a237c3e507ae030a0aac155182904a62378129092212822a6c3b3075e11f42a646298a8a1ffa30fc3d71b0d18261488c6489df113422784ee8c070ebc20d405f8012017a2fec7b7006a1d4a245c789091620c22fbc093006a19f22f0c2370f09165e2e1881a84e719341398b4b139608044fc45838b06396c5c24591800a017a2c1ce5d116509ce3268b4b03f207f44e7427184e609c22b8c2cb19dd0f3615783cc89331e7424c443987f210e2185c2c7061514f604f8cd68a230a9c3cf413f88f204fa027c17d009d008625d802089eb234400644cb978a003225cc1b3035e1fe208cc21f02310c7e2b78bfc839f10846a5413f80320c7a09dc0cd1a8204d615b88fc8263033420f82871bcd04ae0e3864305de102c30b8c9f1ac904962b8853c809f06440278790824704940918ad7025604c45614125824a073c09a813b15f904965538aa5027e2aaa091c1230252049225ac43108360f94077446d83e61a1a1f4cbe107d2329a0efc60903be296222cc2c317cd10e61c58be887630f7c172438d8102181a1c4c4e3055a16221c3c3910b050dce0098a4c81e3327c5ce40e7854a324a030c05b18350036030800d0dba18a42b787070d2a1bac22f845900121b3403184f700b212d2030c6950dd626ac004806301ce1aac34a80610d421bfc375838f001a1b7420f8cf10c8a03c426d861f0ade0dcc38340f18bfa25dc36682d509c61c1a073c6eb001a1b7437f869501c6039c043c0d3085e15bc6ab40618d2a003436e86eb0626021c35580610dfe0e3c46a86f319d219146d88e1b01e21b4c15e86cc81e3136c6da80e78e0e138c36640618d2a021c355800900c21b34375805708be1164022870709ee12d2043c00d0dba00240318b26801b021c37580e70dfe107c00683870d5632fc369869501e20e3c43f8706870f039c37f86eb019a0e1c3508c6d056e1b321c3c31311aa0e1c28886f2801b1bac07386ff0e060e3420f808704960ec400686ab0862033c56a86c1059e1a540e184b91c7100361c6841f049610e462486450e0e301c68d86d3001a132c35040e7810e092c375845f08c60ec42158389093e011438187070aea2b5472180c70d2a1aac02b85e10576039a1c4c0870dd600243508cdf0dd20e2421486ab0d2a) (q (ReplayFast.packedGroup 6 0xb7414c828119be02b46da874d0bc22cc43088c590f0a024426684bb0aee0d7c40440919662184c65a860f1b6a136c048831f04ca0c5c1f1c03510dd02461ef8091088233141c287b51b622192056c2dd0e9e1e1c3e187ab07c621c40df823701260e14056458f81a60d4c1ce8dbf1b821eac2c7861e896b0abc25a4407880e382a2c2c2dd0b0919a626e83910afd188e2058e0a8ba30b7403785858b0216ba25ac74108162732245c73d199a1c821acc1d314810b562b780d305aa0dfc1ac84b4874301bc2d741178126045a0d9c3a90996144c1be406f80de16ac0d9838995ca1dda0d9c06f0b561694052c863075202942f2885c814b159414085e280df2b942d280a500de0eac43987510f1200d40d98922814b2b94166806f07120ea405240b58c4621aa052c56500de16ac14080b5159e17942a58299014a31c434340b58bca159405a43898e2e0ea42f287810a9615144dd8a50859b34342b282cd07120e8431187bc87430a042b282af0c46273471886f10dda17421c4c2810ea61e042108755055e19e430c8dcd0ec10b362b28717016b188c3a440a5952a2944036892e80df16942d5852d00de33cc2f2885d10c6159414085e30eed01be052851d0a5a14a42d285ab075633cc03787510f1221cc01a892b1b820e0a037c06f07560dfc05a8cf3059a0a040298565053606a4174860f0c2631ec65a8c790b0a0f4c1c48cc505320b4441c43898c1e31ec3138735071237043a340b599e61dec1bf87670e2e0a6c0d48281016a0ba4166c29905a2388205ac60f0c4e0b346e0877e80df33cc02981a900ca0e8403787510f121f144398035016901be0d48281110e122c33482ed0c2a172c037468d8d1a02ba1bfcd0b17b1029629685250a3a16ac1bf85fd014a01643fc844107ae10ac4ba86c784ee004a2fecc2f0881137e5c8860f103d0dfe29681a90b4a33cc1bf83ab08820f7c5ff848b8cd217f42458281110e0bb43078611180e31ec5c88c590d8e1b2c3b3864d0816137a334c2810e6a1c5c34987510d1e1c84156809305da03942e8c6110816316426fc0030cd10dfe2968cf30a3a06a42d280a508820f7c5ff82811256244c05a834306fd02d614084df016a20c43c48055055632ac70340b58502221c176860f172202d43b344df85021c5c3a880b5846e024c15782ed0c2632d405a438390e622041c58750816b02d4591437f8e8e1d4439085d106d6244a052c0a507050c5e009892c831b13dc5d8896306762eb209ec18d032a2caa09bc315062e0dfa044c0891a4504a609b84de80d304a455f8955027a2d72033c06700d225522cdc99b02fa26120cfc035124d01a60348b5a8337066c0cf456d987205da164cc0d059205ba2a9c02b00c513de27b8baf067a258227bc33706722592269c4c9159607a44e544c983ce07fc4f344b78eae08e43bb449d8b3638d4264406980d2263a0ddc7c7097206ec3e4444d889a113c5f584f688f310c469943118aa62ffa07ac55301e9066e0cd8985031a260a0cdc19111d9019e033896300d6245a05cc0b90dc1011e672804683270f6c1ee849d0ad904e60978942826f066c0c98191133904a6094893902822b8a094c139026e259200cc47900320c446f9812880cf01b40338996800312dc0c684d3000103e607c8cb913a51dd6242843a8eab1514334439987e60e623a0c0030cd2330c718411f846a1f8a01bc7110eea00dc3aa405980b2047c02a805b0e81016638f87af00b21e821b4c74310ae0da442d4117819a045a03ec07d08350d7e1af8b5491d70aec522435f86be17922d1c451186114d6475853502f2168a4fec013137927e60098a7893ef15942f149f5989e34824f7c1070376280a4f6c4c51b1a046a421c2bf1a411cfe161806109c6353a391c231108500e61ff803889270674588403989260f02019c0330e4600e439f4033806a00cc3ed49e18aca159c42949df85f60bf45a849d982f234fc504467b89de1942199c1b51abe0ab433d4131854204c2134cbfb04d1057e0af833293ab248467b49d38266366206bc56f01ad12ee28984ba84d309a40b9414982660522249c5390d750c3618684929267131449949d199fa0d0e3d180590f750b3627182cc836706cc418411785420392025c343009502a605481170449273e1a780c508cd1c6e156871a82570a9c09549cd812608dc61f45f98bf2184a37bc2ad0ded130e03e84c281e303c430b49c9869e338a1bfc37f0019270e1fc837a85470ab41518814937706fc3b04887855a0abc3d14875855606b472a4825854a332240fc2ad19910e2615684e30712335459046f783661e42064c2330191143e1c884dd08ee143a1d1c4ed0745135e02984d71095057e16f815e8aab155441a82a51029174e2e981b3037e1faa2e9c735035a1cba2d0c55f0ade0b4c01d4555853e0a7440745438b6e168226fc98f19522c4206bc2d501ae09fa21ecbf31b7508665c08b0304322e6a170c2a705c110666ba8ccf191d0dee11985d31ae901ce01a838b00e50b3602c8ce081e70b5c053855f085e0e9467d8d0301e6105c20c837b186e10f41f5407b859a01ea24ac4950a8621d426f881e892b1254443454389c613744124541850e38ba00ec01d1ac912ce37b86f5001d108e1518e2e85530a443c840cb816e20a2064c2a907ee0bac56784091a6d) (ReplayFast.packedGroup 6 0x1d40828388804b02940558075020a01bc2d780ad015e337c0248d0100520094600855f17ae0da2057c0ad012601d4082806f006219f442e40ad80de02ac1868075020a1ec2052c5a500ea04140524075859a01140568717050201bc0188075015a0b7c3978237034a0bc418f87490c2614fc65a868c815b02b403a8345059a0114107835707c502b603a8345041e04140378031050208dc6d98613196a02bc0408085063215740498cc506e2163c0564075841e1d341668045041e1e1410782cd008a01bc01885e11896200c03a83850bca22121a2c2cd008a01bc186ccdf00110b3608285af041f2b9468685a5041e01bc4448031034a1e2215bc1050b5d08e604f823f0181083e2c081050b5e2b942c08105041e16ba03ac237037e2cc430a85cb00e9083e166806f00120eac2c24025804a00a46014009841e0024024420f8092001c011831082cf158c13f416187223112082c161020a0a5c18082f7050216ac2d4888f10a2101c3c28cbf13ee1f040b3888512662d2410742239082394c6ed41619b22152c2d5810510120bdc67782970b52059c5414105820a0a5c2d585a906020c0c17b806f08560a044f082230f12178c44483fb1266337c0b0422399de1f146c88751100a070c42988890a96151415b8b68820b0bdc1818301020a0a5c03782810b5616a42158cdf061a08e411183fb12660582111c5ab0b521e0442683450bce088c41e430d97b200940244239876e27dc24b4105852e0a04679838519de100c6df81051b2221343a488770ffe1ef40e184cf0576143a082c4031b7e108411c84cf020a383c39e87ad109619b402b8d16820b3564336867518f6198418681050e410c3657b8653104508e62b28473070e394c2fd4161875e01340248d15004a0c32082c6690f750246213865480df08e4048806f10c21d0c66f8857072a05843fc81c30742163c4d185af10b62f5c3bb8c711b6a00d43d884db02090e8611c8298870f1e6c1afc7f50f1a1fba11cc2f707422e340378161052e0c0c2d4838719be08e43a6886f02ce1f6211cc2f700de058414b83030b520e1c66f82390ea221cc40280350386248a11cc28105ee0a5c2d4806f02c208ac181838707422e3411184750bca0e144f08cdf04721c843a28747064e1adc39a423982c201bc17b8297060616a41c3828104560e845c68239044611d44998cdf07a21e6c245835f0f1d0f46251803507a223ac42444a39252248c15d8e2288eb27841a285e311110d164fb8749109a21dc1a287bc874301bc0b082f7052e0c0c2d48387045606f466f87230742101e23a8840874308ac14083a1046208e449988390e761fbc3e9803506bf070c2678be506be25721d0c23113ee20f21c3c22b037a0e841fd8dbf09462e343c287170f121d843bf84070afe0e1a251c7850e2e1e243b987610ede1dfc2bf82b5070d0e861d08b8d092d088e2158dbf1b820f5c1ee83df0446089c2618c34892f152c3c28781080e15fc2a28b688743152c3c287890ee61dbc3c0857f0a8a0ad45b441bd81ba02f20b0c161012201bc430809102c21d0c037809102c206f402283a101a615bc21580dd092e0fec68844978ff2133c1408e610a961ddc2bb86770c6e1fe40e184cf0856337c24b83b90212215224bc363122235ba1d0c1610531098e1318d10870f133c2874345870e24720dec3a102c301bc17b829706060c042d4834502c206f448f8475911e21442f38784837b01bc17b8303060216a40b0829714ca059e447885105761f020b0c297092e24840b08cbf02ce368c3394167926636b4040862482c30a5c24b816112660d1414084a3037a059c3a84161926617940b08474837b06f40b384a50e4a240c39741bd8f3606f43c744a582ce1292251c40714c9125e1a28496880f101c3a944978502152c536894d0a8a059c3c04345817a02342a58403052e128c67786430f7a20f4444878d1099059e4f983d1124905860b38161068a125c602457f8e2e070c3b044a585761cf21e8c1c307a1122e3db80350e41101e3c482bb0ee5039626781c11bd20394205866e87c70d0c3a943d1806a11ca1dcc395006a074c4ac409181220b7403785af05aa0a62048c2dd00de268c04843438ee62e2c3b3433f8ec21dfc1c8834286331ef43358cdb0f6e0c6401a8395067d0dc6424866b10990c7e6d58cc31b9502b618f866b0ffe02b443b431f87a21fea048c2dd00de024418f829906af1c5c66f82dd0b5e163c3b087150ea61dfc1a1c0ad1b5638846da84db0afe0ee432f431f80de02441408237063e122c11b8cdf038e0bc43088613094a32d40848357068617942a587e11afa1eca1a1c237038e0bc430a85cb19be0e743dd87b7068601ca1abc2370aba024c6628848863f0b742d782810b1e0c7c390823701261cbc2ac83710e92168c4db835e863f08dc66f842b038e0bc430884a502120f8c3de85e5070a15bc06987bd0f36180c1ab831e87c7184c65a82370126331423983d1815a219a1b8c2371b560c7c3088385094a17940848748863f0b742678dab14d6185412286610e5a36d2056c0570722183c30880ad180e347462c83d10c4634ea056c0570c1e18443138d1d18b2101c1b8409185ba01bc4d1806f100601bc0488841045a0b741228cdf0e9a1e141f1892481230b7414c80d30ba201bc638858f00de))))) (q (q (q (ReplayFast.packedGroup 6 0xafc12782e709b60c7a15fc55700ae0fbc20e838f0fce0afc1a142c7858e1fba1afc35f06e3015c20e83ad0ec10d7e1af8057083a1cbc320836f8c8a2e443f5435f8e5e1e6c02b841d07de0e4c21a864518f6033c640857110861fba0f7ce1700af20041b787f906f620140f7879b09161d8402b8b171ab60d7a02bc80106de1fe42458761093e200c20181ef0f360dc43ff842106f6201424d872f08e6020431483bb0c62189c6df87fd00ae1374670448b900207bc3cd83710ffe1cbc2fb847283df0dc43ff880106de1fe436086bf019e110c6408cf70ec21fbc0f787f486e320041b787f90d7e0dec4028d910ec20dc43cd80cf190227543f785e70fe90dc6397880106de1fe42398d910ec200d41b888030bca0e141bd848b1009126e400847307e20fe43ff8d910ec10dbe397836f100212dc572876086df200423984a505ba20044d1876110060dec24d87ab070a0dbc1ce87fc86df0abc2b2836e896f126c25285bb0fd50dbe26e83270b0e3364341840f0c560dba252c291094a12dc3cd44c387da376a25bc80108e60cd4004876108e600940cf872e894b0a4424d880108e636443ff83f10aca00943cd845b88b6181a24dc37b100911de2018dcf13450dee40084770ff2126c0228761046e01143b0879b06f600945a187f509470b4c701437b808a1714239876107f200943cd87ef16860a9c3fa80d301be0204148837a8937011401282d5019e317c23980df01021fd43f7865d053a270c3b04477900238fc2d48476892f15a41418e12858f18046694251819a09420f0c2c70c7a078208bc287022d122e68487ea88ef152c3148aa088eb107c14385ee88e337ec2d8444b9c1213942c5443d9c2a1fe21eac1a907aa0f8a209c96f02f606245a2440993d610245768183157110260bf818b1689101e046860686330c645b68b7509fa2dda18cc3190a0e14045bc431986322dba1f1c9470a0a142c5e543d58a0614345e4433f867e26ca1e8c37302f624f21e6c3cd030a062c52643cd9406062450943b78a8a04121d8cb6315ce05bc4d543599a862fec20d41fb898a23ba0fcc3f7083e02c41ac81fb040602d20f2c9e503f207ec0f289c68237043c610811a875b186c31a43ab864e0e2c35b43a181fa368c30e42318462313405943898a8a220a021c0431af10e1e0128e2c86e316ac631436d99220ec409f436997a20c32198c331065e13c21acc3f7012616fc31a40b187ee024c058863486af02dc1b34345940a07a4503434389c631f2159c2b3173d0cfe10089a885a30b446f0431f8b92162210bca6f14c2085c513431989f62dc2186c3dd0ab6167a0f0c1e10a75047624d811d0a5d0b9e3f9839b0fe10b361f48c0d0bd90ade09084b683f307e426442b385ee277a12dc0250b6d000e1488002841f0e1435a40c58ae603120f6c20111c104ce4b6897082470484091401f8266007a09ac2af0269078e0098a8082130abc08441a587e2025c2ab83ad084e06944a441b78cda183433b41a5812e0eb406683f1064e0f5420985db06da391209ac2ed0213183c1e68c0718f6102c20488f4820b0fbc05a40f385561f9a077c3ef050202ba076c2b304b502d620f843c815f107c65e8638815b0b5c67740858ba604c203ac41f10fe3892039c0cd026a205a038c013153d01be0388d04804b00945ab806e80e330f4715406f80de03540388717004a318c4a68749052e0a04210874d0e7a1cbc0848567010901c6012806f088a0e741c28c63052e035421f828100e210a403987850f021dec3bf87530ee61d84210854500ae159c267857d0cda301c3138e4519c2078c3b74073885200946318c5d07ba01cc03a4085899e35ea039c085012602b401a867d10ee01cc3ff40ad90ce21ac2258631021102162a587e109161ef449780851b8e26fa039c1c300e501d62148c63110a1f0443e810510dd01c603780d5004a31741ef8c63052e02b4038802518c6152c1408aa10fc218a40e18a851a8a04ec15d883080e30a0406780ef05360b2c0db8a8480df01bc3a1806f0e2e02bc038806f00ea1cf42ae872080eb01bc0128c3901da01d2057c02518ba0fec222807101e601bc03ac54b129a0692038c06f050203b43a489f70ea101be038877700ea01c405780b500de1d4c19f8342816b009421f844518ba033c079839d07be03bc5ff877b0536014c3bf81c705021d9c2708ce10c5a186471082e8815f01d403880af016a01bc3bf40b58ea611c43c440af80ea01c4012844518ba033c1ce83df01de1dfc140829b038e0bb414d860f08ee1e2203ac071004a11141d4878480e302bc038802500ea00d403780ed0a9639844b58cb100b2269a03ac02500e902be0128c5d07f60c3403880af006a152c730896a815f00940388075887e215a038c0b500e202bc140806f03da1eec03a87a283db024c11b803507f2177c6d940ed804a318a05ac025087e02bc4a280b5038e13e414c8c39048a0d6205ac025087e318c05a887280e3009418680af1b42009462e83df019e03bc14d80ed00a611141c281c7087e0a044a282e70c2a172c03841a5848a38845d2407380ae0e2c2258072820b021421c40b58aca02d2039c5c700e502be0128445075231741fd80ad9012362a03ac1b709c207b2037c79f004b0094082807500de01143bb40a580523002037c2b7004a) (ReplayFast.packedGroup 6 0xc142a48582808f015c0808103026e0a5423080fd08aa011c05d80b1017211fc56581811832093205dc00d0202040c13a846508c203f400580ff08aa03cc36280bb060a196c08c86cf042a086205dc10101fe14f2023c057020203f4414810101fa015c2f4845508c20d8c1a0835d06ca136445f8103026e09d4232851f0b4e26dc2ba80fb04e60364107860301760144023413780ae119408080fd020607bc2f4813705f626dc2c14137826e015a0f7c05705fa04de14a81368367015c230810101fa11542f480d509b104de02b810101fa040c5748b8f166e20a40f3817905f20aca079c101020609d407f8b89163e24d457f40b98162015c1448101020609d407e82530cb60c145d540b180ae0a2408080fd02062c7c55881e7164a0c1423f4087804a181a03ac60f0c2e301c64f88ff01d1017e669867f0c0a0ad402b828903b2017c12a80c702d61e9a02fc2891a8d003600689210dfe107c17283fd0dd20c4c46a86a115e60f0c04080750dca021c355805f0161021e00682e507be117c231836d195e199a03ac00d06262bcc1e1808112421bfc20f82e507fa1ba446a86a1046e1e9402fc0350d290036006845f08a6132c26c81b31ad50036366805f00ae00340d781ad0d1500360068087073e18bc4088074810f204402f85b708c6114c2a380570172375a03ac05f08c6114c2a3807503e22dfa03ac5b10a4613d202fc6ff00be015c03a85ad08be114c26c84630a8e04dc079407580be015c0438074826f133c38140758e061bcc34a80750db903ce4088bce80bf003418a8d51001a10b41cf813706fa18bc02f81ef0a2603ca110c535155a07dc55b42118c9e08dc41541fb83162b1a0f8c5270a2a0df20f7c00d06260c545f585151bed03de1e889f881e7033c185891a817b2aec56281f7138901d61f78074817302e40e181c10d150286209896f1636060c5be407b802629e451789d91485015e079807b00ae07bc3fc80f7013e08f471e87ff0a9618a40508aa114da020417b81ff1a4a02f411388f1142d03de0f787f901e603dc0fd81f11c8e20120fdc07b03de1fe414b87f483e307ec3cd41ef83de1fbc07b880500ae07c43ff807b05ba0a640798c3b0a9615142198c391b6e36d42db84710a3a019454a8a5112f201ac393871883e307bc16e807b0532034c079808d075e03dc01c88050fde10bc16982770f3907be02b822d03de0fb41e483ef07ea1ffc0798c9d0a7e023416e807b0502015c14c841f01a607e40f8843104c633ba0fcc2a71ac107c607985c10f3107be02b807b0502358c11680f31b76193c30c82eb05360a94677879281e701ec07982990ec203dc0f781f9100a1afc36081fb03e21e6a0fcc0f30fe907be07987f5197e015c1fb8dbb0c8a301c0fc879a81e71d8403d8281052e1fe411b805707ee36ec32786190ba60bc2073c0d318e9038e20f891880f71cbc03d80cf01e631d43ff854500ae01ec07980cf18ea1ffc1c684a680f701ec0f780e71b6a136c61c805708661e6c11080e308e21ff2073c7ef0f3601ec073876101a6015c63a87ff17b6191460382108443039c3b080d300ae393c3ff8c770141084668287ea80f71e6c03d87f503f708443f7407b81e61fd402b807b072e07ec68c407b83de200c03d82210ff101ee2d3807a8443021402b40f38ec2039e0f780f30946039a0fdc645180e35043f540f381e607ec3fa40f381e61fe416380e683f7015c1fb8dbb0c8a301c0fcc8170fd503ce3fa80f30a82015a09fc64b1b7503ce09f82a101e504fe14d80e7027e0a7c5c68792827f039c07b87f718be1e5a073c13f0fde039c02b83f71b7604fc06987ef0ff2192465a8c771ae9039e3fc805707ee36ec305864f06861f9c30c80e6827f04fc0f7879b0d7e1b040f8c2cf0ce507be07b8804827f04fc3f7805706ea1fd209fc05707ee1fbc6dd8649196a025402b83f7046103de07b81ef0ffe015c09f808d0e5e1d841fb836f1b7504fe07b81ef0ffe015c20f8c49027e32744f680390a7e020c1408c670ff2393c3fa413f81ee015c20f8c490aca04fc0f8828101be034c3fa413f8aca03dc0f787ff00ae14fc332813e83e3015c05a83f70ec1078608482af05d5077e7268a18827f1fec3978761006a07e207bc79b01ee1fe40f0813f03be0b9c02b870b0eb21d7414186f683bf04fc07b87f903c2015c61d870b0eb20ab425c82a8827f0784067843103de1ffc09f81df03e21d6c1ff808d04c6101a0f8c0f70879077e07b87f903c233bc70a875a827f03dc3fc81e10b020b64677875b092e1d7207bc1e103de1ffc02b8c47197e1a5c385875b027e155c127875d0eb20ae40ec868503be327c70c875f07fa0c841de81fb14b6298450282f705f603dc09081f083c3033c18f8cbf04420a5c0f04221863e32fc02b83f706be1f9c11087ec86bf0c7c65f85e70fdd0d0e39584b90fcd0c7e3fc80570e5e0a4437b87ea85cf07bc3ff8c710532101a0f7c1ef0ff2188402b42bf87de107421b8649196a0e620f7c1ef06be1fea0f7c2bf06e208f404f840503de0302163ccbf0f350afe173805707de10745ea82bf063e191463d8d4905cd0afe15f8ceb063e191463d82e710860b1c3ac431f97b6015a173c05717b61ca415f86450c361d6c67587e517221e52163c61b1bde015a15fc35f00ae1fbc2ab82c70e56)) (q (ReplayFast.packedGroup 6 0x310438b422f804a08bc70a888c845f009415380970502039444582dd192e0a64069855110f620b40d6826084570234688402d875e022c115802d045d088e1d7841f00ae10c41408dc30c8e3164363857a841f354c3a441e58a7e32743f041a5834a07945b3817b167107960c48234834b2e9c595817d16b104ee24285f081830c641ea850907c50246612810d090214c203ac4c506cd0156155805500ea3322039c74d111601cc04887010f82083c3c2409199be21bc66f803501820e741fc80ab00ae009438087c1111e21f410f891f00120c9c428828d11220242060c057004a111422083df0e021f0410f8bd910a20b2c17e816f051a1a6a039c0c1111601cc220840110de04ec42881a51ab621f40408438834b17940f240c1911601cc679878480e701cc445409981320302039c057111e01cc4288d5b010206943c283a510de10e41ce887c834b15946c88885052a17ec111407380e61e140d28223874a21ba0d2cd91110a015c146856507e2088c2108403057615940d28dbf10f904ee02b813b105d01ce02b8073105d09d64d085951329098e2db8c3884a70a3c715406f854a01ba127c4210a8a0abc2b28c5081371f0404d824d934616da04dc09b195e001c10785ac847b07dc556423b916208ec0bd817911bd08ee479817f11a5036606c8c2c846b060c58942318026284a044c3cd14f228240c38a42801b00340444193801a064a117c00d08f108ae006831081eb003407a4229801a2722113c00d139d087e0068cf68133003404c407f801a01fa10cc00d0659085e0068c8a80ef003403b408b801a022a051c00d014508560068d22841f003422141f1801a2fda0f7c00d069d07b60068bf883cf0034233400f801a003a0f2cdc109de17c4328416984be09740b441cb88aa37620e2c3e700ad06ce0d981c503fe0de20e2ca6d0416281a0dbc1b708da0d120dbc9b11366079c4d441b3867e26fa0d5c7570fb9059e012838880fb02dc69f816700fa339c06e80570356280c52081ed03fe278a0d5c057035605e40d981ed165106ce0bc81ff03da276a0d5c057140e26a410188e280fb12f42278d3f06ba059c2d18057052e03742a488b700fa18720b3cd3f0b46059c6b483030932234414b8d9c8353003433941678b460d9406e89b7078501f6145807c82c7050c086413f83ee29b208cc119027e2e0c0fb8ba0827f046410181e9172904664fd89e903d627c2081c29701ad03fe0f98a5c81e7080c55b40e381ba187206bcc0f01b622ca058c07100ad005e0098a90800f005c00386e2801727d46fe400780160374003400b801602c438282ad0d9102c600580f3083e001c14080fd0206378c06b83c701620fbc07186f48163159430480b118d5038e00584650d761a8a06bc41f0502119407e80ff020610dc72a864f03521864175822b046a187429f8cf518ca058c35e400b801603cc003828108ca038c06b85670cb21aa408c813f0d761bba09fc13f046e1a7209fc2eb027e183c1e483c707ee17fc5ef869881af002c35481010206035c36d40e38b020a6c0d980e30d4e048c07dc2a50d89038e14e829f03561a92005c007050203cc23280fd08aa040c071800b0a9e187411580fb02ce0a6c15586c50367040408180d30f39059e31986ee81f703f4081816701f61c120b3c10102060a6c15786f50dbe19640698166801706cc1578705020603f407980e3001506ce08180fd01e6038c003828101f61c14005c00b0db503ee0848c6705d602c629f822b0c39002e2b7842f01a6180c1ad846508aa1a7a003c9b508ca03f422a8103000e02342a78d70800f03cc00386db0d3a0a4407e810307ee359c057400781e6001c6f0829b020203f4148800a800f09f42b180fb1bc20a6c00386ad05a21b5411680070d5a0a4432c82eb0dea185c2038c9f1b861a8a003c291000e1964115823701621bd404686a2835f06b402d807505d9002e0db841f1c1e1e4426681a9008d001e20f800b000e0bac31986110c2e175c2598c59119210442bc8d530d4506ae08c86c281c711d407181eb0402281209bca1914c207d455041238dbe046436740f381e61bea08cc55f01fe040c16b80a7045103ee2b7827c81e7009423280fd08aa040c2a48d7081770a5402b40b986c61102058c0fd0206079426940478bd2015a00bc461008e005c1808455060603f407f80b109b2147c0b181230d7102c6023801706020c0c02b810101fa040c2b58aad01ba07a429a4017802e02c4023846508aa02ec0288549017203742f940bb808e040c06e83a0802f02ec02b80fd01fe040c00b80f3020e0af2079c017017602c402386af1282076414b86b2802f02ec058804700ae0bcc00b86af01e606bc34440f3808e0bcc058810315d5005e08080fd01fe040c083822f0fbe15ac3408abd11b607640d580170d8902ee02380bb05e603f408180dd08f902ee36880b100ae087c11d80fd0d7227bc34840b9808e015c08080fd02062ab455b81f701ba14d2058c00d008e015c232846101fa002c22a810305ea0bfc08c80b10172136442084cf172e2e8c0f38aec81730034230800b05ea115423282ff0232015c0e586b1020e1b0c02b810101fa0a5c367816b140102c602382ff01fe040c10b404788ca03f400584550206011c0588c6304120712058c0470366119407e84550206) (q (ReplayFast.packedGroup 6 0x1d2200ac01b0012015c14986930d1e005425a872080371de40048750802b0ea4679871700131de406a8dc500361ddc05d801b19be1de400a80d51b8a0094004819f10ad006e6b58dcf07ae0054012842b00ae033c0df8293148614941ac89f8802b00cc1d48cf31ad60ea41a98025002a0e0428e851317d6015c60684c50bd100561d4803700920d4c00a8e270b221474289851700562fac00d84c502c900de1d4840117de0ca40de88e7069900ce1d48cf3003635ac2d580650ef200944e8804700ae070401b84ab012201a4149886310b61ddc3d88033103101a627c89851332263c28e8525133a266c268818112f6053c0a180690292260a048c1bf09722062034c91703062452026c4ab029e13141a44047808e0a4419a89d100ca265c1c1838b1046137c3dd404790c6216c3d888190aca0eaa01bc857103621cc3db829309bd00ce2b2809308b1006e6e78401009a0f6c06a83a9004a1de42228057039a070401b80470a2637dc055851f003631c4048803300d102ae012824717ae25ca048c1cd009a01940e48724806f043c0868c25089a024200dc05701aa073401283a91b9e10040e084450ef201341ed83d709f210ac0238ab5068213541b285131bee00dc04385fd06fe036472580630b7200ac16c834b003604cc0938213092204542f5863f015604a419b833d129e05fc49d41298fae0a1c3ed40ab89ee0ec423584a0806f0734026806503ae04a403484f70f9500ce02680ab049206ac1478033006d075e149828d108d0706215827707ae373a0dec39b0a2e10fa0d5c937030a254a015c02b001d02ae15b81aa814b070c19a80ab073a0ee4024c049004602920b0c1610b8e301c3138424820f009421785b1115502f605e810713ba07d44f1410783e6235a062c9b9143102ce05982ff00ae004c062803b0216041c092c2650249041e085810701ae0a2c0dcc8ad113a07cc45c4107915e2304083878a8077015c01d801302cf0a5c0b741598a961aec46a8537185500ee02b803b00250496063826b018a036c00381731a86113c22b845d0c06089c2a788ad113a082c46540c7915e227c0f988ba8167015c009811f018d00ee06280b3007606dc08fc1110227113c0b940c584be05ba01dc159029a303406d8025022609a40b98d4302de2fec01d844f08ba187c2a483c10b6223340624113804a044c64b8cc70a86349c1224113804a047a062c0c50482227c08988ba823f16d40ef40c780ae004c0db80b384ca05ba037c22d0f51004610189fc8007004400180cd05420a042b3841f04b10046012882d000603341408ca50e95000e0128125018e047c00181250166059c06380d300ae01bc01282810fc6041c008888d05a604d441681d7055616742fc820c8023015c0928025018e1f8c0dc800302ce0a04157856500220ba20b3c53f193a059a09acdb5181a1e72063c06f0166000c11f813505ba009461c8db508e2136c02b8125050220b443d82ab035a031a09ac0b3024a01bc00182dd004a0a042d88ccb0a96059c09a888d11060abc1278bbf03d209745cc41358a96059c5d2412580de000c02b8125035a06e409a823f0fa104d600180b300de04d406e8d24826b027c09a8ccb0a9606bc47881bc835f03740d941359c220892092c281026a0494059805700de000c16e8025035e07042d88db50b42144c6068372838302cc0378281026a30e4140875100aa20c20d7c2dd049a30e444741258166015c037800305ba0a0427c81c1026a093461c8125047e332c2a588331111049616e81d514a5031e02d82ed17ba183c2078c070c4e35dc702406f80de009441f806f0502031a084c3ff0455031e39d8055101d02ce39e80c70502015440a40118c1e18446038c7b18b231bc3264003846a000c0088109045e0aac059882682131e04059c01100ae0a041f7841d10ea188415f81af0ed100460b380250f0620b444182ab0b9d000e11a80250022000c155882c800708d40f081090022000c01280110f05000e00380250502024c11b89cd05d6102c20886110c26316465a85790dfa1be429f8003024a0984446821707da0c8c6f680b284c303741e041e1802201bc012883e8213004403780250502222c084876d0126015c40680e482130094008878300ae0094008888b05ba0a0404985b718720394157888c802300440848281046e08bc15581e1106100460848dc30c8a189c11b8c5b010208bc155829b085e15bc0088e1d1b6a36e426d84e71046034c301817306a209fc5d981dd0dd6206a008c1090502370c3278619002201bc13082df1081098616e802504c5042602b81af0f120abc0848dcd0e2d06be16e805700de1dbc01282811b6a30e423887670efe0aac0d74235804a213c3b98e29045f0a041fb8093046e34f20fccc410ee501be0378056818f0094427406f850208bc15385d304a60b8430786170816301c64f8de503f2031c00e806f0c8220bc0298cfd0746206a063c2dd03f2325c11a822f0ba60a04170840b018e08b421782a71caa18cc1f6822b0e9107e611a822f0502174c17084110816025c116826103f219641074261846a08bc15385d304a6183c6038de500a6185c64f828105c21044205810900de386c320826110d2196443c426197de207211ac22f054e174c1298617193e0a0411a806f1b861d9a11ac22f0502) (ReplayFast.packedGroup 6 0x12e29f8c9d020900a607580250b6216dc05a80290a963984025805701a616846da8db900d2144c132805900ca26344c8817d1349012e01285b1016a00a4730885d0096009442f404b81de211a014c09f075e023446a8ccb07fe095c11f80bf0052012a05ac0eb004a16c42db80f305321ec4012885f07de15bc06984210a8a0a043a18437016a19146fc855110b503ce21780f301a615bc084885c81e7009442f841f10ba327429f88470f62094441b40eb804a16c406dccdd0531035e52a813f1365033613288b4817b1ef4001885c8023004454e40bb8502310a017c5a9005d01f602b807d017603742ea80cd0c3a02f423d80d702b6088206bc0cd022602f2066c5d501ba036c03e80bb004a33d42a680cd0532041c2d885b702ca145c6da820502d2056412240bd8baa037403e80bb0c3a056c2ea80bb01ba187406d807d000e009405e80f3099a061c45088d901ae16c42db8cad0a2e085c1f480ea81af037406b816d047a14d2079c5d50176037430e80db00fa001c0128299020e16c42db8cad0a2e147c10b83e9033a03ae121824509523274113810504be2ada071c0d30451033603e80251ba901f62ea807d052e0c0405d80e31b2a05d40a440bb984e02ec18082970516033445a80dd01e6035a066c0bb00fa01cc1808057184e033205dc05702c6056c0aa80eb184e096c28b851f0532099412e8db507d22adc6988245017604120b6c0d7156d056e294815b03a9058e0b687e902c505b602b8c27004a0a6413285b70a3e03362ea80cc82c7309c0d7410583ca000c73040f381e6241c47281ff115103ce079820104162292079c8a304062372075c0250b61033606e856b01e614d203ec3010a3e01f2061c29904ca23f2023c2c3008d02c61498742814f284c06e80b280ff01cc6c7402f80be00bc02b802505920f9c6318051021500be247802f00be113c0588cff02e9017e1b18444805f001c0048025061e017c01781630fd2064c62e402f80fe017c21d808f085210bc62e844503a219c40a1802f03e235ba03fc599070d017e02f8057004a11141b1840880bf33fc0bb849c807318ac1bb4037861201cc183400b80161c5c03f80370c11002e01c800b1c2a1c3a005c5650016101c32c874880730b74219800b0b0216c401c873d050e29fa01ccc3b0e2d002e01c800b18e2017c390400b80720a5c005818b014e030c39b870f0c421594111874881871d0c0c5800b0502032438b40a7814e002c0c582810e3e1c740648708814f002c0c580030e220b0439b400b801600e40c5828100fe029c61d803718c9029e0c5828100fe002c20f8c610e75002e02f8039052e062c140871f187633bc03f87370536002a03fc53f0185017e01c829700061d0a01cc18b0502109c01c873d0ad2017c15d80cd1a8e107c47d870f00fe19b433b8c0718f6327c629858707a60f1c1e584db01d605b431d805306d60e141a883810e71017e01c873b0e7a0a042f38cd31a8e19fc2058c5900be1c2403fc28102fe18e202fc73d03b20ad41408cd30cfe181412a805702d6179c01c870d0b02017c61940398e7a067c01c82810316108c3a14039831615a414080390e92253408240398316107c62487170e420ffc0538007011a347c01c823900fe02fa0cfccbf033e1d2471e818b0e7a1c8415d88fb0e2d067e2b2818b05020eda0c5c0250e9505fe0e7820e818732744a6408f87ca0f5c6088b01018605fc60883b303420a5c1458489011e067c69f8118811f0ebc1da808e82ff2c0460883af076a11bc0478c1108de1fa469f83af02fe305c0c5819f121224144868893067625120cfc03b0215000623484910001010e021800e82ff13140bf419d914e24440fb89008317105c06f417f81fa0ed41eb810b02221204195800e80eb34fc03a4165890634d461640e584de09b4616407b81ca01ea0a4c073021b23f402b407380ae05241818073016e0432039c2fd00ae0c0c03985a702920c141f385a31b2e26dc139407382920c14181807300ae07140b9816f01a62fec6a1831b0c060904103410d87ce0c6c13b80b9918e22b40c588bc80e701cc29285ac80e716ac2d480730172344c1ce8dc10bca19ea05ccddd0bea3702039c5ab00e616a40a482fd0606015c66f819d1c72059405b80b906c604341fd8e63005613cc0cf81a902fe26744cf8545092906a64c0897f0a0225f20cfc98b131214044c3419d80ca16e40d4416586060bf40a4842b00ae38e41f382770056226c44b818b1131052602b811f0216053c69f831706060c1417e811f021634fc0a4814300ae05940cf818312b6288c02b8183098a078c0ce844703fa36345e0419f9a7e015c181811f13f1059608f8d3f127a015a0a4c15100ae24f402b89f900ae060c54b4135805625d2099ca3314ea05fc5074073886616a4039402f87b60f7c017412980262a5a093c077010d04560b78408821f350c138816e821b377425640e581ee03940c2817b1a7e2802072ca2902fe34fc50140d989262d6201ec3f7007a370a06aca7f153e062c50c40bb8ab60da2055cc8705dd01a61698134800305f4000404985260392023c05b09c6112a01bc2af0e3500ce0128d70805727443a38e1f0e41006e5c8881a802b2e2c40d40098012005406a8742802b002402b83a900360a4c2b28015010e17946e780810986)))) (q (q (ReplayFast.packedGroup 6 0x35e00186068107000c04140d5800616f2066c00303d9032e0018a72818f000c5da40c580062d82061c00314f502fe0018ae8817b000c50440bb8006037a05ac00304f102ce0018a7c815f000c5ad40a98006290a053c003124d02860018a62813f000c59b409180062c4203dc00316c901e60c3806e805300a4033406b80060452033c00300ae0a5453f4065831207ea031c00314e901760018132809f000c03d40278006032a00fc01f004e0ce44a8817b12bd009e5b5817b1675007e5b9817b167d0006606800300fa165428d8517012213b403c800909f201bc0008b5d16b611a400f85531ca2029c57d80f912a9007e0018b1116b22d6c090898f03461cd4033814715f601741c5839310410006001807d0b2a146c037801f000205f403181a5165a066405740018006007c03e85950a36145c2d3809109d201e427c8001004e0514033806500d609d44c9818f009d01ae0c8873480cb000c4c28b2b164a0664027c2e30e6100060018001165e261457a8b2d00d61582000c003033604840378001160e0194027898280cb02bc0594001800600045d8899900d6112460f4001800201ba00fc0030122048427684f900de154c728801f128602d4000894a803f000c276807d0a2e01e42a980650b2a146c07e806f00ae05f40d28b2f15ea2cb40ca807700da007c4eb4091800601e404880570b4e23a4050409189da024404f8c231ca202a400180bb028204e205dc003016a04b45858517161102d600189670a2e2592054c00316ca2bec4aa85170cc5027e001809109d201e404f85170a36290c02f80a90e6a06c43a140b38006260c01389168153000c09780670152009c4c140a9800601ac53a409f80060244274807916ca268404f80a9177214645db80af80d61cd2054c003028204bc4b3802716150246048807c813f000c0cb819116162cdc2b6811c812313b42748079001201bc28b851b0b2a027c6118e5111d21f4400184b10e4a029c09e8090814f000c06c8afa813f000c392806711d2009c0cd87c90f9a1f3c1c78b5b132e2c1c5d88b2d037e1632048c06d160d02260018a2080fb000c53f40798076015a039c003059901c601485ae80df000c53c406980060ecc11d81010982079a031c0030b36263a02fc00314ed01660018111089e05cc03d4051800603da026c00312ed010e00180a08077000c0268009009600bc0e685290a5a00cc080817302de350c5fd844f01a60d5c30f85b1085e380c01d8603076a010c192404d8052012e00180d4806f000c204403380060f9a017c0030111009615282528007000c06e802480270cec5a040038532037400189c10026152c0408003005e34fc06240138102000c00983c3098a0312009c3af0102015c0698013000600cc1df83d902ca01c2019cd8d075e034c14b8487183a34d40838c2a805f015c001801300e1009602b8013000601c469f84eb05fe004c0018a3d143205e4529401382ce00940098298804b03746c68167024a0a62009c11f0006099409b400588ee015c00281110052004c01280d4802700a402f401189821362002c02900ae00cc008802f090a113c003842b041200141da807902e611146b7839d1b3e018c10f8013026900460178025006624cc228800716ae31741ee8011010e356c085821500a202a416d8036806700cc025848308a236f40148b57004a0042019c04b090600ca025c029009a318c0128b570342152c2468009009501361b08444809700a4631843f00ae009421584af00a200dc08783e6807709c4459402b962a060c5ad4029805201cc02b8003016e047c044402980e6015c001807a8023255c6c180de800703740018301002234fc0d98b93036d0046001830100e6015c00881b3036e23f446785391cae0ed408140119b1a00ac06680130021000e00180dd0052015c6c6802b019a004c69f80118022256a015c0d7005626fc0f48a5e805707ac10189b08053000c69f80030076054c0a280dd024201f402b8d8d023e13144fe801302520c5c5118a9d1512124418e400380ae00a400180250532034c06e804d005622bc456804b00520374026802b115a22bc14c80d30186099c616402b81ba0a640698003004a00ac06381b9009716c41228c9705a609dc13f402b80b205e406e82990052097413280c3009600aa02cc0dd053200a450189af03e6082c51f8a5104ba030c025c4bb009500ee02b803b00520374085804d836606dc5c980c2805728ec10589ac8053015c06e802b0052096c28e8299009700942d8854b061a34c2015c02b0096042c0d7403b80060922015c25b0a4a000c015803b048a096c14c80250b4216c2025c25b0532000c01285b10b42091201dc0dd0076029c53581ff137900ae12d852d0a3a1494014800300fa13145808143029a013406e80b315362a041628a231b26069c3b240298532097406e80290056097c001804b016638dc566404b805600ec11880ff13f900ae0858d8d029a00ec08c40298a4a074a001c0250b62036c012802900061efc0148059009600942d885b7000601bc02b80d31b6a16846dc80690a2601940ee80c309121c84048802b132101be025800305021eb405783ef07ea02f42e087b680b3107c02580250b6216dc00180590f520ac43d680bb1986323202cc56f01a6015c001806f0aa21c843dd80f11661) (ReplayFast.packedGroup 6 0x8e4278023000200f43b88dc30c9e18644128812807b213c31982a504361d8a011c023109a1444319884e8047347c02b800d004600ea018c2a7012a012402b401d807a00c400e80a0807b028405180e1007a026c03d403d81461e14018888b0142035c62f8081007900c604280a3010e0204050800100ee0a6c02b8237037e0a3c01d80310155002e00581268147028405480a30141025e04b805e802b0d1c00a40ad89560052020c041002901de003807681471f0400080050f0a028c2e1882e8153033c03d40a789f2033a051c5e10141007e00f803a813f061450640979422061452540918106350c1ab407f979a25a419d8bc280530d24014402b8056036a01ec03d108101a608684bd097e115c2278069116e106a03eca91152613fc524406d82e6043201dc06d01fe01b401d807d008d00ee036807f016e00ec07f407f80fe025c048407f817a01b40378181013e01fc037818100da020c04f80030a5203fa04bc08300da149c290800280fb054403e409181fe01b6036805986c60162036c00100c6029c03680a880eb105403a408b874e0052042c0050f0901f603e8361074e0054053805f0676032a03ec09d000500e601c850b09fa031201cc0af09fe031a016c06301960cdc02f40038692000c00a40298676005200ec291016601f200dc08d07fe34ac079400f88020052005c08707f6318c2c9802c800303dc0008009000a1c5c00587510036003c39e802905ae0072014c00f0e7a0004002871700121a4407b8127003b1c8407c8116801f002c3a8801b0abe0004002871700121a4407b8c711b6a0b4c39080df01aa024c72084c703b61d24051800f0662300a00dc73b00ae000407b800900360004005875100121d3407b82d5012e1c82005c001000a1c5c004874d01ee015c005873b0466155c39a80290665002e02b8001001203dc0058c71003703fc39e816f01221cd2005c00100121d3400d874709ba002c390401b8b0200041ce801c801700e439a400180ae1d2c07b802900021cec005873d0c16159c38b801b01d61d241f780ee8037002c39e856700021cec014874b01ee1c8468d80ed026217640be8c591bfd002e07b874b0052000439d800b0ea2006c38b80e70e920fbc66e8d630e41006e07b874b0052000439d8dc30c9e186400d8734801703240054001805202c43a680850e7a0004045807c810b021407b874b1b86193c30c88070e69021601480b10e9a1d2c07b871700161d4405687210002021439e4001987200046da40b189f2033c03d80f681230a140b581ad012100a601480b0814b00a40524101805206ea07cc02902bd03de014874281b300a442c40d180522112067c0290b6d02ee0148846817300a43ea40b580521b5a059c0290b6902860148860813b020c02b40278a3e009a045c0290b61020e2628365006602e406c827680e702ec04180d101a6304a030c2910a8a02ca02dc04f00b30164017404f816e013a02ac5d50219011e01481cc8073011c2088038808b337c00a403980b6011c030873f081a17741e78038804b0d4c6968014803b00a400487aa8003144c000401b854a325200ac01b1092041400e800910da005420f828710360a7c6f1877a802b00543db801b10920274075804510da159c082865910d500560828025002a1d12012c8490037022c082805500e621b402b801b1b76193c30c80a10f7220740d68025020e20ec61d877c8143041402a807310da107c02b82930036040a039c05510da041420f8057052601cc3db808b10ea206a045c05510da0fdc1f7877b01ce21aa00ec01d10dd015600e800910dd014e10e8053019d007602a87b7003a02d40398848803b03dc05a801d10da01140508105050e022a050c1010209022e00e886d016a022c0508029008a091200ec10501f203dc14e841f0c160a1c00e871301d6042c3a481cf198631ca07cc0550f6d03de045883880ab1d1405a80f900aa21b4022877a80ab015407b810480ab02d407c808b0ed60114436810500aa202a07cc105011620e41198596816b02d402b40f7845a04aa05ac02909f2041414984cf00de03e401483630f55022e045809d803621ca045c08b18be1eda045c10501ee01143bd808b1092042408b408b81ee01143bd8093020a1b9c2af842f09f215bc6da80d305a602d40ee893f0ab221ac1d783fb0da6022c05183eb065e027202ac29100a9042e084810481ef00a443684f9020a16dc61c8849021204c204bc097054e012200dc0290036160408285af00f5006e07b8581020a002400d40f78052160407b85af00fa0414143884881ef00a42c08105001216c407b88488213071c0da8732820f08446e141058052215a081c8751039006e436887302061edc3a283c510ce041400d8644820b034c3738bdb043221aa081c87310da0a44081877b019231c441c410390da30ec0758cef107221ac14d8656820308cc3bd40ff8052074a07cc5b300f903de143807c8003147400040f582ea0432067c0cf01e9033606980cc817f00a4121407b852201f203cc2911c5d0196013807b00ca01e405f406580ca366a03dc07b00ca2df2001c003031900ae001802a81e7000c10a40b9800602e2006c003001903c6001827a81df000c22d40e78006039a075c003080d037e0018d9681bb000c1a040db80062cf206cc0030635)) (q (ReplayFast.packedGroup 5 0x34002800f0106004400b836706aa175403640118baa0192006c005001e008c01787e900ae024401b400b803a015a002c057000a003c006801100120a54606800a801b003402a804702a200ca006c001072a0e441cb800f00420094006804702ba011401d829301b1003623d803f007a00c401a835d06ca00041ca800f0026003402080690c3e01d4025815707c20052002c00f0002015c0e1800911f223dc02780dd005603f42408039007a0012008c47b0021013e02b80010386003c00488f711f209da007c00f00ad00160718004809b092c07a404b81ca0012013c24b00d50076013801c802313e40084049849605c2020c0f1000900fe27c81ca807b13e46ee403989f2168a01ac4f9194500c60f78004805f14a400e40298a660072011c5210039005e28f801c8027034c002400f80b203fc293852d0096016407f8083011614ac2968527011e2c0401d807f0306003c00980170676242c13b4017912a09da009c90f04ed003e59d801312a100360668004801700e403740078882001c1ca800e801313e407f40078012001c02e8056800f00240038057002e1dd43f48365151e24ac0148a86800f292400380568013230c4628276800f013c004800d00a230340058007003702b400e40098012018c0c4817b152202dc51940098012006c0418023031200b40ab803a80470b145448157067224b200dc0090036121400e801102761414061817b1471006e0048365003600b40bd8023016e28c2011c337016e28d200dc1570a3e24c419c8a8c8013013401784c106ca002404b802d066e027a006c0010202015a005c07d0e0e293c2858a9a8013009c6514007818214c400e4005800e02ec00680050db620d4011823300361eb4004808700160074040884d102a0fcc20c401b8176001c41a801b0176001c41a80090045006e00e80310009001e00d884f00120074003800c8037001400d87ad012602ec1fb800d000e36ec00e8645180e20541558e0509ae03a200dcc5f001b001405d800d109e370c32786190002015c6e682a310a5003602480bb09f201c403d4007800e1eb405d84f9015200040e38005012613e4022803502c2212c0528056800f000471180010426160409182d7024e213c02980058ee6001c002884e800f1dcc003801b0a960034030884c801b003401e8056801b02d400d800d01a1006e00d8c9d011a046c039400d816a00045ed864f0b9a003402b8041007e0e4c63f80b88093002400e403d852a00ea011c291004600f40758773109e084c2aa8078807b1eb401e81f9109d00f61098023000e02341ff801b017e0262011c22d109e008c36c80fb0c65) (q (ReplayFast.packedGroup 2 0x16c0048295008e003c04180010006053c0a58001017a017c04480190195000603380050016000400780068017029c002c005001e0034005801700ae020c1b383550baa0132005c00d00220034007809d0016015c0248157003e006c6124011801e00a402b8c0d00850036011802f0fd2009c02b400580ae) (ReplayFast.packedGroup 0 0x570002003c0418295005a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18827 : (runProg 6 (evenMask 217) (s18827,get4 s18827 0) p18827).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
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
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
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
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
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
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h60 h62 h64 h70 h78 h80 h87 h90 h102 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u69 := (R u102 (R u78 (R u70 Z282 70) 78) 102)
  have u72 := (R u102 (R u78 (R u70 Z288 70) 78) 102)
  have u66 := (R u102 (R u78 (R u70 Z291 70) 78) 102)
  have u86 := (R u102 (R u78 (R u70 Z293 70) 78) 102)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u102 (R u78 Z2364 78) 102) 109)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s18827 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z5500 u60 60) u86 86) u124 124),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u26 Z1322 26),(R (R Z7294 u16 16) u80 80),(R u26 Z1322 26),(R u26 Z1322 26)⟩,(R u107 Z2273 107),Z3575⟩,⟨⟨Z459,(R (R Z5851 u60 60) u124 124),Z459,Z459⟩,⟨Z1519,(R (R Z7373 u16 16) u80 80),Z1519,Z1519⟩,(R u113 Z2552 113),Z3883⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6518,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1664,Z7514,Z1664,Z1664⟩,Z2846,(R (R Z4710 u60 60) u124 124)⟩,⟨⟨Z1102,Z7079,Z1102,Z1102⟩,⟨Z2046,Z7688,Z2046,Z2046⟩,Z3211,(R (R Z5044 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5567 u87 87),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1408,(R (R Z7311 u16 16) u80 80),Z1408,Z1408⟩,(R u62 (R u45 Z2335 45) 62),Z3639⟩,⟨⟨(R u107 Z551 107),Z6174,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1575,(R (R (R Z7397 u16 16) u64 64) u80 80),Z1575,Z1575⟩,Z2651,(R (R Z4112 u60 60) u124 124)⟩,⟨⟨Z989,(R (R Z6766 u16 16) u80 80),Z989,Z989⟩,⟨(R u102 Z1768 102),Z7580,(R u102 Z1768 102),(R u102 Z1768 102)⟩,Z2879,(R (R (R Z4781 u60 60) u72 72) u124 124)⟩,⟨⟨Z1161,(R Z7144 u64 64),Z1161,Z1161⟩,⟨Z2080,Z7764,Z2080,Z2080⟩,Z3262,(R Z5225 u87 87)⟩⟩,⟨⟨⟨Z176,(R (R Z5702 u60 60) u124 124),Z176,Z176⟩,⟨Z1456,(R (R Z7333 u16 16) u80 80),Z1456,Z1456⟩,(R (R Z2483 u80 80) u110 110),Z3739⟩,⟨⟨(R Z614 u80 80),(R (R Z6264 u16 16) u80 80),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1591,Z7428,Z1591,Z1591⟩,(R u113 Z2714 113),(R (R (R Z4360 u60 60) u86 86) u124 124)⟩,⟨⟨Z1008,Z6794,Z1008,Z1008⟩,⟨Z1862,(R Z7626 u64 64),Z1862,Z1862⟩,(R u62 (R u26 Z2953 26) 62),(R Z4861 u72 72)⟩,⟨⟨Z1216,(R (R (R Z7187 u16 16) u64 64) u80 80),Z1216,Z1216⟩,⟨(R Z2204 u110 110),Z7828,(R Z2204 u110 110),(R Z2204 u110 110)⟩,Z3351,(R (R Z5307 u60 60) u124 124)⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),(R (R Z5783 u60 60) u124 124),(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨Z1495,(R (R (R Z7352 u16 16) u64 64) u80 80),Z1495,Z1495⟩,(R u113 Z2517 113),Z3829⟩,⟨⟨Z724,Z6316,Z724,Z724⟩,⟨Z1627,Z7455,Z1627,Z1627⟩,Z2797,Z4576⟩,⟨⟨Z1036,Z6849,Z1036,Z1036⟩,⟨(R u102 (R u70 Z1982 70) 102),Z7657,(R u102 (R u70 Z1982 70) 102),(R u102 (R u70 Z1982 70) 102)⟩,(R u107 Z3045 107),(R (R (R Z4963 u60 60) u86 86) u124 124)⟩,⟨⟨(R Z1304 u90 90),Z7234,(R Z1304 u90 90),(R Z1304 u90 90)⟩,(R u107 Z2232 107),Z3467,(R (R Z5405 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5522 u87 87),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u26 Z1326 26),(R (R Z7298 u16 16) u80 80),(R u26 Z1326 26),(R u26 Z1326 26)⟩,(R u45 Z2300 45),Z3595⟩,⟨⟨(R u78 Z486 78),(R (R Z5861 u60 60) u124 124),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u26 Z1524 26),(R (R Z7379 u16 16) u80 80),(R u26 Z1524 26),(R u26 Z1524 26)⟩,(R u113 Z2557 113),(R Z3986 u72 72)⟩,⟨⟨Z906,Z6638,Z906,Z906⟩,⟨(R Z1674 u80 80),Z7534,(R Z1674 u80 80),(R Z1674 u80 80)⟩,Z2853,(R Z4734 u72 72)⟩,⟨⟨Z1110,Z7102,Z1110,Z1110⟩,⟨Z2055,Z7697,Z2055,Z2055⟩,(R Z3236 u64 64),(R (R Z5055 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5576 u87 87),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1412,(R (R Z7320 u16 16) u80 80),Z1412,Z1412⟩,(R u45 (R u43 Z2395 43) 45),Z3683⟩,⟨⟨(R u107 Z558 107),Z6228,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1579,Z7402,Z1579,Z1579⟩,Z2661,(R (R Z4242 u60 60) u124 124)⟩,⟨⟨Z993,(R (R Z6771 u16 16) u80 80),Z993,Z993⟩,⟨(R u107 Z1815 107),Z7595,(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2884,(R (R Z4801 u72 72) u86 86)⟩,⟨⟨Z1201,(R (R Z7173 u16 16) u80 80),Z1201,Z1201⟩,⟨(R u102 Z2089 102),Z7774,(R u102 Z2089 102),(R u102 Z2089 102)⟩,Z3300,(R (R Z5255 u60 60) u124 124)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u72 72),(R (R Z5722 u60 60) u124 124),(R (R Z189 u66 66) u72 72),(R (R Z189 u66 66) u72 72)⟩,⟨(R (R Z1465 u90 90) u124 124),(R (R Z7337 u16 16) u80 80),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,(R u49 Z2495 49),Z3760⟩,⟨⟨(R u45 Z631 45),(R (R Z6280 u16 16) u80 80),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1602,Z7434,Z1602,Z1602⟩,(R u113 Z2725 113),(R (R (R Z4410 u60 60) u87 87) u124 124)⟩,⟨⟨Z1020,Z6806,Z1020,Z1020⟩,⟨Z1886,Z7635,Z1886,Z1886⟩,(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z4891 u60 60) u72 72) u124 124)⟩,⟨⟨Z1224,Z7192,Z1224,Z1224⟩,⟨(R u43 Z2214 43),Z7837,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3394,(R Z5330 u87 87)⟩⟩,⟨⟨⟨Z360,Z5801,Z360,Z360⟩,⟨Z1500,(R (R Z7357 u16 16) u80 80),Z1500,Z1500⟩,(R u49 Z2523 49),Z3866⟩,⟨⟨(R Z749 u16 16),Z6356,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1647 u64 64),(R Z7460 u64 64),(R Z1647 u64 64),(R Z1647 u64 64)⟩,Z2818,(R (R Z4612 u60 60) u124 124)⟩,⟨⟨Z1042,(R Z6880 u64 64),Z1042,Z1042⟩,⟨Z1996,Z7665,Z1996,Z1996⟩,(R u45 Z3121 45),(R Z4978 u87 87)⟩,⟨⟨(R u26 Z1310 26),Z7244,(R u26 Z1310 26),(R u26 Z1310 26)⟩,(R u107 Z2240 107),Z3501,(R (R Z5424 u86 86) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z5532 u87 87),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u26 Z1333 26),(R (R Z7302 u16 16) u80 80),(R u26 Z1333 26),(R u26 Z1333 26)⟩,(R u45 Z2311 45),Z3615⟩,⟨⟨Z512,Z5993,Z512,Z512⟩,⟨(R u62 (R u26 Z1532 26) 62),(R (R Z7384 u16 16) u80 80),(R u62 (R u26 Z1532 26) 62),(R u62 (R u26 Z1532 26) 62)⟩,(R u49 Z2579 49),(R (R (R Z4038 u60 60) u72 72) u124 124)⟩,⟨⟨(R (R (R Z934 u66 66) u86 86) u90 90),Z6694,(R (R (R Z934 u66 66) u86 86) u90 90),(R (R (R Z934 u66 66) u86 86) u90 90)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z7569,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2867,(R Z4741 u72 72)⟩,⟨⟨Z1151,Z7116,Z1151,Z1151⟩,⟨Z2059,Z7708,Z2059,Z2059⟩,Z3241,Z5207⟩⟩,⟨⟨⟨Z141,(R (R (R Z5585 u60 60) u87 87) u124 124),Z141,Z141⟩,⟨(R u26 Z1416 26),(R (R Z7325 u16 16) u80 80),(R u26 Z1416 26),(R u26 Z1416 26)⟩,(R u109 (R u107 Z2421 107) 109),Z3707⟩,⟨⟨(R Z587 u16 16),(R (R Z6242 u16 16) u80 80),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1583,Z7414,Z1583,Z1583⟩,(R Z2680 u124 124),Z4266⟩,⟨⟨Z998,(R (R (R Z6778 u16 16) u64 64) u80 80),Z998,Z998⟩,⟨(R u107 Z1830 107),Z7601,(R u107 Z1830 107),(R u107 Z1830 107)⟩,Z2889,(R (R Z4816 u72 72) u87 87)⟩,⟨⟨Z1206,(R (R Z7177 u16 16) u80 80),Z1206,Z1206⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7782,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R (R Z3313 u124 124) u126 126),(R (R Z5274 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z5747 u60 60) u124 124),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1471,(R (R Z7341 u16 16) u80 80),Z1471,Z1471⟩,(R u113 Z2508 113),Z3773⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z6300,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1610,(R Z7443 u64 64),Z1610,Z1610⟩,(R u62 Z2752 62),(R (R Z4502 u60 60) u124 124)⟩,⟨⟨Z1028,(R Z6817 u64 64),Z1028,Z1028⟩,⟨Z1890,Z7643,Z1890,Z1890⟩,(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z4902 u60 60) u72 72) u124 124)⟩,⟨⟨(R (R (R Z1250 u72 72) u86 86) u87 87),(R Z7201 u64 64),(R (R (R Z1250 u72 72) u86 86) u87 87),(R (R (R Z1250 u72 72) u86 86) u87 87)⟩,(R u43 Z2223 43),Z3433,(R (R (R Z5337 u60 60) u87 87) u124 124)⟩⟩,⟨⟨⟨(R (R Z377 u6 6) u16 16),Z5813,(R (R Z377 u6 6) u16 16),(R (R Z377 u6 6) u16 16)⟩,⟨Z1506,(R (R Z7362 u16 16) u80 80),Z1506,Z1506⟩,(R u49 Z2527 49),Z3875⟩,⟨⟨(R Z774 u80 80),Z6456,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1651 u16 16) u64 64),Z7489,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,(R Z2836 u87 87),(R (R Z4683 u60 60) u124 124)⟩,⟨⟨(R (R Z1090 u86 86) u87 87),(R (R Z7056 u16 16) u80 80),(R (R Z1090 u86 86) u87 87),(R (R Z1090 u86 86) u87 87)⟩,⟨Z2018,Z7675,Z2018,Z2018⟩,(R u109 Z3150 109),Z5006⟩,⟨⟨(R u26 Z1314 26),Z7253,(R u26 Z1314 26),(R u26 Z1314 26)⟩,(R u43 Z2244 43),Z3521,(R Z5455 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R (R Z5548 u60 60) u87 87) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1371,(R (R (R Z7306 u16 16) u64 64) u80 80),Z1371,Z1371⟩,(R u109 Z2327 109),Z3619⟩,⟨⟨(R u107 Z542 107),Z6134,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R (R Z1567 u86 86) u90 90) u126 126),(R (R Z7390 u16 16) u80 80),(R (R (R Z1567 u86 86) u90 90) u126 126),(R (R (R Z1567 u86 86) u90 90) u126 126)⟩,(R u113 Z2613 113),Z4074⟩,⟨⟨Z982,Z6742,Z982,Z982⟩,⟨Z1731,Z7576,Z1731,Z1731⟩,Z2872,(R (R Z4769 u72 72) u86 86)⟩,⟨⟨Z1156,Z7140,Z1156,Z1156⟩,⟨(R Z2070 u38 38),(R Z7732 u64 64),(R Z2070 u38 38),(R Z2070 u38 38)⟩,Z3252,(R Z5213 u86 86)⟩⟩,⟨⟨⟨Z161,(R (R Z5677 u60 60) u124 124),Z161,Z161⟩,⟨(R u26 Z1427 26),(R (R Z7329 u16 16) u80 80),(R u26 Z1427 26),(R u26 Z1427 26)⟩,(R (R Z2459 u16 16) u64 64),Z3715⟩,⟨⟨Z599,(R (R Z6250 u16 16) u80 80),Z599,Z599⟩,⟨Z1587,(R Z7422 u64 64),Z1587,Z1587⟩,(R u49 Z2694 49),(R (R Z4302 u60 60) u124 124)⟩,⟨⟨Z1002,Z6784,Z1002,Z1002⟩,⟨Z1850,Z7608,Z1850,Z1850⟩,(R u113 Z2928 113),(R Z4842 u72 72)⟩,⟨⟨Z1212,(R (R Z7181 u16 16) u80 80),Z1212,Z1212⟩,⟨Z2175,(R Z7790 u64 64),Z2175,Z2175⟩,Z3322,Z5284⟩⟩,⟨⟨⟨Z310,Z5769,Z310,Z310⟩,⟨Z1489,(R (R Z7345 u16 16) u80 80),Z1489,Z1489⟩,(R u113 Z2513 113),Z3800⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z6308,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨(R Z1620 u87 87),Z7449,(R Z1620 u87 87),(R Z1620 u87 87)⟩,(R (R Z2782 u86 86) u126 126),Z4530⟩,⟨⟨Z1032,Z6823,Z1032,Z1032⟩,⟨(R u102 (R u70 Z1973 70) 102),Z7652,(R u102 (R u70 Z1973 70) 102),(R u102 (R u70 Z1973 70) 102)⟩,(R u43 Z3019 43),(R (R Z4952 u86 86) u87 87)⟩,⟨⟨(R u26 Z1255 26),Z7223,(R u26 Z1255 26),(R u26 Z1255 26)⟩,(R u107 Z2227 107),Z3462,Z5372⟩⟩,⟨⟨⟨(R u65 Z437 65),Z5842,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1515,(R (R Z7366 u16 16) u80 80),Z1515,Z1515⟩,(R u49 Z2532 49),Z3879⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6472,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1656,Z7502,Z1656,Z1656⟩,Z2840,(R (R Z4697 u60 60) u124 124)⟩,⟨⟨Z1096,(R (R Z7066 u16 16) u80 80),Z1096,Z1096⟩,⟨Z2032,Z7682,Z2032,Z2032⟩,(R (R u62 Z3181 62) u64 64),Z5022⟩,⟨⟨(R u26 Z1318 26),Z7263,(R u26 Z1318 26),(R u26 Z1318 26)⟩,(R u43 Z2251 43),Z3566,(R (R (R Z5470 u60 60) u86 86) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5503 u60 60) u86 86) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u26 Z1323 26),(R (R Z7295 u16 16) u80 80),(R u26 Z1323 26),(R u26 Z1323 26)⟩,(R u107 Z2275 107),Z3589⟩,⟨⟨(R u26 Z469 26),(R (R Z5854 u60 60) u124 124),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R u26 Z1520 26),(R (R Z7375 u16 16) u80 80),(R u26 Z1520 26),(R u26 Z1520 26)⟩,(R u113 Z2553 113),Z3884⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z6532 u64 64),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1666,Z7522,Z1666,Z1666⟩,Z2847,(R (R Z4712 u60 60) u124 124)⟩,⟨⟨Z1104,Z7086,Z1104,Z1104⟩,⟨Z2047,Z7693,Z2047,Z2047⟩,(R Z3232 u64 64),(R (R Z5048 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z5569 u60 60) u87 87) u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1409,(R (R Z7316 u16 16) u80 80),Z1409,Z1409⟩,(R u45 (R u43 Z2383 43) 45),Z3641⟩,⟨⟨(R u107 Z554 107),Z6176,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1576,Z7398,Z1576,Z1576⟩,(R Z2652 u60 60),Z4118⟩,⟨⟨Z990,(R (R Z6767 u16 16) u80 80),Z990,Z990⟩,⟨(R u102 Z1774 102),Z7584,(R u102 Z1774 102),(R u102 Z1774 102)⟩,Z2880,(R Z4789 u72 72)⟩,⟨⟨Z1162,Z7152,Z1162,Z1162⟩,⟨Z2081,(R Z7765 u64 64),Z2081,Z2081⟩,Z3263,(R (R (R Z5232 u60 60) u87 87) u124 124)⟩⟩,⟨⟨⟨Z177,(R (R Z5706 u60 60) u124 124),Z177,Z177⟩,⟨(R (R Z1461 u90 90) u124 124),(R (R Z7334 u16 16) u80 80),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,(R (R Z2484 u80 80) u110 110),Z3756⟩,⟨⟨(R Z616 u80 80),(R (R Z6270 u16 16) u80 80),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1592,Z7429,Z1592,Z1592⟩,(R u113 Z2718 113),(R Z4374 u87 87)⟩,⟨⟨Z1016,Z6797,Z1016,Z1016⟩,⟨Z1867,Z7628,Z1867,Z1867⟩,(R u62 (R u26 Z2964 26) 62),(R (R (R Z4865 u60 60) u72 72) u124 124)⟩,⟨⟨Z1217,Z7189,Z1217,Z1217⟩,⟨(R Z2206 u110 110),(R Z7829 u64 64),(R Z2206 u110 110),(R Z2206 u110 110)⟩,Z3359,Z5309⟩⟩,⟨⟨⟨(R (R (R Z349 u69 69) u72 72) u87 87),(R (R Z5787 u60 60) u124 124),(R (R (R Z349 u69 69) u72 72) u87 87),(R (R (R Z349 u69 69) u72 72) u87 87)⟩,⟨Z1496,(R (R Z7353 u16 16) u80 80),Z1496,Z1496⟩,(R u113 Z2518 113),Z3830⟩,⟨⟨(R Z746 u16 16),Z6342,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1630,Z7456,Z1630,Z1630⟩,Z2807,(R (R Z4578 u60 60) u124 124)⟩,⟨⟨Z1037,Z6850,Z1037,Z1037⟩,⟨(R u102 (R u70 Z1985 70) 102),Z7658,(R u102 (R u70 Z1985 70) 102),(R u102 (R u70 Z1985 70) 102)⟩,Z3105,(R Z4968 u87 87)⟩,⟨⟨(R Z1305 u90 90),Z7236,(R Z1305 u90 90),(R Z1305 u90 90)⟩,(R u107 Z2233 107),Z3496,(R (R Z5409 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5523 u87 87),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u26 Z1327 26),(R (R Z7299 u16 16) u80 80),(R u26 Z1327 26),(R u26 Z1327 26)⟩,(R u45 Z2301 45),Z3596⟩,⟨⟨(R u78 Z492 78),(R (R Z5863 u60 60) u124 124),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u62 (R u26 Z1526 26) 62),(R (R Z7381 u16 16) u80 80),(R u62 (R u26 Z1526 26) 62),(R u62 (R u26 Z1526 26) 62)⟩,(R u113 Z2558 113),(R Z4012 u72 72)⟩,⟨⟨(R (R (R Z930 u66 66) u86 86) u90 90),(R Z6652 u64 64),(R (R (R Z930 u66 66) u86 86) u90 90),(R (R (R Z930 u66 66) u86 86) u90 90)⟩,⟨(R Z1675 u80 80),(R Z7538 u64 64),(R Z1675 u80 80),(R Z1675 u80 80)⟩,Z2856,(R (R Z4736 u72 72) u86 86)⟩,⟨⟨Z1113,Z7104,Z1113,Z1113⟩,⟨Z2056,Z7701,Z2056,Z2056⟩,Z3237,Z5197⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5577 u87 87),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1413,(R (R Z7321 u16 16) u80 80),Z1413,Z1413⟩,(R u109 (R u107 Z2409 107) 109),Z3684⟩,⟨⟨Z565,(R Z6232 u64 64),Z565,Z565⟩,⟨Z1580,Z7406,Z1580,Z1580⟩,Z2673,(R (R Z4244 u60 60) u124 124)⟩,⟨⟨Z994,(R (R Z6773 u16 16) u80 80),Z994,Z994⟩,⟨(R u107 Z1819 107),Z7597,(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2885,(R (R Z4802 u72 72) u86 86)⟩,⟨⟨Z1202,(R (R Z7174 u16 16) u80 80),Z1202,Z1202⟩,⟨Z2092,(R Z7775 u64 64),Z2092,Z2092⟩,Z3310,Z5258⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),(R (R Z5735 u60 60) u124 124),(R (R Z190 u66 66) u72 72),(R (R Z190 u66 66) u72 72)⟩,⟨Z1466,(R (R Z7338 u16 16) u80 80),Z1466,Z1466⟩,(R u49 Z2505 49),Z3762⟩,⟨⟨(R u45 Z633 45),(R (R Z6286 u16 16) u80 80),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1604,Z7435,Z1604,Z1604⟩,(R u113 Z2726 113),(R (R (R Z4411 u60 60) u87 87) u124 124)⟩,⟨⟨Z1021,Z6809,Z1021,Z1021⟩,⟨Z1887,Z7639,Z1887,Z1887⟩,(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z4895 u60 60) u72 72) u124 124)⟩,⟨⟨Z1245,Z7193,Z1245,Z1245⟩,⟨(R u43 Z2217 43),Z7843,(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z3395,(R Z5331 u87 87)⟩⟩,⟨⟨⟨Z363,(R (R Z5804 u60 60) u124 124),Z363,Z363⟩,⟨Z1501,(R (R Z7358 u16 16) u80 80),Z1501,Z1501⟩,(R u49 Z2524 49),Z3868⟩,⟨⟨Z750,Z6364,Z750,Z750⟩,⟨(R (R Z1648 u16 16) u64 64),Z7484,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,Z2819,(R (R Z4664 u60 60) u124 124)⟩,⟨⟨Z1044,(R Z6883 u64 64),Z1044,Z1044⟩,⟨Z2006,(R Z7672 u64 64),Z2006,Z2006⟩,(R u109 Z3143 109),Z4993⟩,⟨⟨(R u26 Z1311 26),Z7246,(R u26 Z1311 26),(R u26 Z1311 26)⟩,(R u107 Z2241 107),Z3506,(R (R (R (R Z5428 u60 60) u86 86) u87 87) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z5536 u87 87),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1360,(R (R Z7303 u16 16) u80 80),Z1360,Z1360⟩,(R u45 Z2312 45),Z3616⟩,⟨⟨(R u43 Z519 43),Z6014,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u62 Z1534 62),(R (R Z7385 u16 16) u80 80),(R u62 Z1534 62),(R u62 Z1534 62)⟩,(R u113 Z2603 113),(R (R (R Z4039 u60 60) u72 72) u124 124)⟩,⟨⟨Z959,(R (R Z6732 u16 16) u80 80),Z959,Z959⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7570,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2868,(R Z4742 u72 72)⟩,⟨⟨Z1152,Z7128,Z1152,Z1152⟩,⟨Z2067,Z7710,Z2067,Z2067⟩,Z3244,(R (R Z5208 u86 86) u87 87)⟩⟩,⟨⟨⟨Z158,Z5653,Z158,Z158⟩,⟨Z1419,(R (R Z7326 u16 16) u80 80),Z1419,Z1419⟩,Z2435,Z3708⟩,⟨⟨(R Z588 u16 16),(R (R Z6244 u16 16) u80 80),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1584,Z7417,Z1584,Z1584⟩,(R u49 Z2682 49),Z4270⟩,⟨⟨Z999,Z6779,Z999,Z999⟩,⟨Z1833,Z7602,Z1833,Z1833⟩,Z2890,(R (R Z4817 u72 72) u87 87)⟩,⟨⟨Z1209,(R (R Z7178 u16 16) u80 80),Z1209,Z1209⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7783,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R Z3314 u126 126),Z5279⟩⟩,⟨⟨⟨Z300,(R (R Z5751 u60 60) u124 124),Z300,Z300⟩,⟨Z1477,(R (R (R Z7342 u16 16) u64 64) u80 80),Z1477,Z1477⟩,(R u113 Z2509 113),Z3793⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z6302,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1611,Z7444,Z1611,Z1611⟩,(R Z2757 u38 38),(R (R Z4504 u60 60) u124 124)⟩,⟨⟨Z1029,Z6819,Z1029,Z1029⟩,⟨(R u109 (R u102 Z1918 102) 109),Z7647,(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,(R u43 Z3015 43),(R (R Z4934 u60 60) u124 124)⟩,⟨⟨(R (R (R Z1251 u72 72) u86 86) u87 87),Z7215,(R (R (R Z1251 u72 72) u86 86) u87 87),(R (R (R Z1251 u72 72) u86 86) u87 87)⟩,(R u43 Z2224 43),Z3434,(R (R Z5360 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z378 u16 16),(R (R Z5815 u60 60) u124 124),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1507,(R (R Z7363 u16 16) u80 80),Z1507,Z1507⟩,(R u49 Z2528 49),Z3876⟩,⟨⟨(R Z775 u80 80),Z6458,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1652,Z7490,Z1652,Z1652⟩,(R Z2837 u87 87),(R (R Z4684 u60 60) u124 124)⟩,⟨⟨(R (R (R Z1091 u69 69) u86 86) u87 87),(R (R Z7062 u16 16) u80 80),(R (R (R Z1091 u69 69) u86 86) u87 87),(R (R (R Z1091 u69 69) u86 86) u87 87)⟩,⟨Z2020,(R Z7677 u64 64),Z2020,Z2020⟩,(R u109 Z3151 109),(R (R Z5009 u60 60) u124 124)⟩,⟨⟨(R u26 Z1315 26),Z7255,(R u26 Z1315 26),(R u26 Z1315 26)⟩,(R u43 Z2246 43),Z3525,(R Z5457 u86 86)⟩⟩⟩,⟨⟨⟨⟨Z88,(R (R (R Z5556 u60 60) u87 87) u124 124),Z88,Z88⟩,⟨Z1381,(R (R Z7307 u16 16) u80 80),Z1381,Z1381⟩,(R (R u109 Z2328 109) u110 110),Z3620⟩,⟨⟨(R u107 Z545 107),Z6154,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1572,(R (R Z7392 u16 16) u80 80),Z1572,Z1572⟩,(R u113 Z2614 113),(R (R Z4109 u60 60) u124 124)⟩,⟨⟨(R Z983 u87 87),(R (R Z6748 u16 16) u80 80),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R Z1754 u38 38),(R Z7577 u64 64),(R Z1754 u38 38),(R Z1754 u38 38)⟩,Z2874,(R (R Z4770 u72 72) u87 87)⟩,⟨⟨Z1158,Z7141,Z1158,Z1158⟩,⟨(R u102 Z2076 102),Z7733,(R u102 Z2076 102),(R u102 Z2076 102)⟩,Z3258,(R (R (R Z5219 u60 60) u86 86) u124 124)⟩⟩,⟨⟨⟨Z164,Z5679,Z164,Z164⟩,⟨Z1444,(R (R Z7330 u16 16) u80 80),Z1444,Z1444⟩,(R (R Z2460 u16 16) u64 64),Z3719⟩,⟨⟨Z605,(R (R Z6252 u16 16) u80 80),Z605,Z605⟩,⟨Z1588,Z7423,Z1588,Z1588⟩,(R u113 Z2708 113),(R (R Z4304 u60 60) u124 124)⟩,⟨⟨Z1004,Z6786,Z1004,Z1004⟩,⟨Z1853,(R Z7617 u64 64),Z1853,Z1853⟩,(R u113 Z2937 113),(R (R (R Z4846 u60 60) u72 72) u124 124)⟩,⟨⟨Z1213,(R (R Z7183 u16 16) u80 80),Z1213,Z1213⟩,⟨Z2178,(R Z7793 u64 64),Z2178,Z2178⟩,Z3325,(R (R Z5295 u60 60) u124 124)⟩⟩,⟨⟨⟨Z320,(R (R Z5771 u60 60) u124 124),Z320,Z320⟩,⟨Z1490,(R (R Z7346 u16 16) u80 80),Z1490,Z1490⟩,(R u113 Z2514 113),Z3817⟩,⟨⟨(R u78 (R u70 Z705 70) 78),Z6310,(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨(R Z1624 u87 87),Z7451,(R Z1624 u87 87),(R Z1624 u87 87)⟩,Z2787,(R (R Z4542 u60 60) u124 124)⟩,⟨⟨Z1033,Z6824,Z1033,Z1033⟩,⟨(R u102 (R u70 Z1976 70) 102),Z7654,(R u102 (R u70 Z1976 70) 102),(R u102 (R u70 Z1976 70) 102)⟩,(R u107 Z3037 107),(R Z4954 u86 86)⟩,⟨⟨Z1292,Z7225,Z1292,Z1292⟩,(R u107 Z2228 107),Z3463,Z5373⟩⟩,⟨⟨⟨(R u65 Z440 65),(R (R Z5844 u60 60) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1516,(R (R Z7367 u16 16) u80 80),Z1516,Z1516⟩,(R u113 Z2549 113),Z3880⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6474,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1658,Z7503,Z1658,Z1658⟩,Z2841,(R (R Z4698 u60 60) u124 124)⟩,⟨⟨Z1097,Z7073,Z1097,Z1097⟩,⟨Z2041,Z7683,Z2041,Z2041⟩,(R (R u62 Z3182 62) u64 64),(R (R Z5026 u60 60) u124 124)⟩,⟨⟨(R u26 Z1319 26),Z7288,(R u26 Z1319 26),(R u26 Z1319 26)⟩,(R u107 Z2269 107),Z3569,(R (R (R Z5478 u60 60) u86 86) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5507 u60 60) u86 86) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u26 Z1324 26),(R (R Z7296 u16 16) u80 80),(R u26 Z1324 26),(R u26 Z1324 26)⟩,(R u107 Z2277 107),Z3591⟩,⟨⟨(R u26 Z475 26),(R (R Z5857 u60 60) u124 124),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1521,(R (R (R Z7376 u16 16) u64 64) u80 80),Z1521,Z1521⟩,(R u113 Z2555 113),Z3885⟩,⟨⟨Z883,Z6554,Z883,Z883⟩,⟨Z1669,Z7526,Z1669,Z1669⟩,Z2850,(R (R Z4726 u60 60) u124 124)⟩,⟨⟨Z1106,Z7098,Z1106,Z1106⟩,⟨Z2049,Z7695,Z2049,Z2049⟩,(R Z3234 u64 64),(R (R Z5051 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5573 u87 87),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1410,(R (R Z7318 u16 16) u80 80),Z1410,Z1410⟩,(R u45 (R u43 Z2393 43) 45),Z3654⟩,⟨⟨(R u107 Z556 107),Z6196,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1577,Z7399,Z1577,Z1577⟩,(R Z2653 u60 60),(R Z4198 u87 87)⟩,⟨⟨Z991,(R (R Z6769 u16 16) u80 80),Z991,Z991⟩,⟨(R Z1781 u66 66),Z7588,(R Z1781 u66 66),(R Z1781 u66 66)⟩,Z2881,(R (R (R Z4796 u60 60) u72 72) u124 124)⟩,⟨⟨Z1164,Z7168,Z1164,Z1164⟩,⟨(R u102 Z2086 102),(R Z7768 u64 64),(R u102 Z2086 102),(R u102 Z2086 102)⟩,Z3298,Z5247⟩⟩,⟨⟨⟨Z187,Z5711,Z187,Z187⟩,⟨(R (R Z1462 u90 90) u124 124),(R (R Z7335 u16 16) u80 80),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,(R (R Z2485 u80 80) u110 110),Z3758⟩,⟨⟨(R Z617 u80 80),(R (R Z6272 u16 16) u80 80),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1599,Z7432,Z1599,Z1599⟩,(R u113 Z2719 113),(R Z4378 u87 87)⟩,⟨⟨Z1017,Z6798,Z1017,Z1017⟩,⟨Z1875,(R Z7629 u64 64),Z1875,Z1875⟩,(R u62 (R u26 Z2965 26) 62),(R (R (R Z4873 u60 60) u72 72) u124 124)⟩,⟨⟨Z1218,Z7190,Z1218,Z1218⟩,⟨(R u43 Z2212 43),Z7833,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3390,(R (R Z5311 u60 60) u124 124)⟩⟩,⟨⟨⟨(R (R (R Z350 u69 69) u72 72) u87 87),Z5798,(R (R (R Z350 u69 69) u72 72) u87 87),(R (R (R Z350 u69 69) u72 72) u87 87)⟩,⟨Z1497,(R (R Z7354 u16 16) u80 80),Z1497,Z1497⟩,(R u113 Z2519 113),Z3854⟩,⟨⟨(R Z747 u16 16),Z6344,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1636,Z7457,Z1636,Z1636⟩,Z2810,(R (R Z4580 u60 60) u124 124)⟩,⟨⟨Z1038,Z6851,Z1038,Z1038⟩,⟨(R u102 (R u70 Z1988 70) 102),(R Z7659 u64 64),(R u102 (R u70 Z1988 70) 102),(R u102 (R u70 Z1988 70) 102)⟩,(R u62 (R u45 Z3108 45) 62),(R Z4970 u87 87)⟩,⟨⟨(R u26 Z1308 26),Z7238,(R u26 Z1308 26),(R u26 Z1308 26)⟩,(R u107 Z2234 107),Z3498,(R (R Z5419 u86 86) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5527 u87 87),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u26 Z1329 26),(R (R Z7300 u16 16) u80 80),(R u26 Z1329 26),(R u26 Z1329 26)⟩,(R u45 Z2309 45),Z3613⟩,⟨⟨(R u78 Z498 78),(R (R Z5867 u60 60) u124 124),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u62 Z1528 62),(R (R (R Z7382 u16 16) u64 64) u80 80),(R u62 Z1528 62),(R u62 Z1528 62)⟩,Z2574,(R Z4036 u72 72)⟩,⟨⟨(R (R Z931 u86 86) u90 90),Z6674,(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨(R Z1676 u80 80),Z7567,(R Z1676 u80 80),(R Z1676 u80 80)⟩,Z2859,(R (R Z4737 u72 72) u87 87)⟩,⟨⟨Z1149,Z7105,Z1149,Z1149⟩,⟨Z2057,Z7703,Z2057,Z2057⟩,Z3238,Z5198⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z5578 u60 60) u87 87) u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u26 Z1414 26),(R (R Z7322 u16 16) u80 80),(R u26 Z1414 26),(R u26 Z1414 26)⟩,(R u109 (R u107 Z2419 107) 109),Z3688⟩,⟨⟨Z579,(R (R Z6234 u16 16) u80 80),Z579,Z579⟩,⟨Z1581,Z7412,Z1581,Z1581⟩,(R Z2675 u124 124),Z4250⟩,⟨⟨Z995,(R (R Z6775 u16 16) u80 80),Z995,Z995⟩,⟨(R u107 Z1827 107),Z7599,(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2886,(R (R Z4806 u72 72) u86 86)⟩,⟨⟨Z1203,(R (R Z7175 u16 16) u80 80),Z1203,Z1203⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7776,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R (R Z3311 u124 124) u126 126),(R (R Z5265 u60 60) u124 124)⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u72 72),(R (R Z5740 u60 60) u124 124),(R (R Z193 u66 66) u72 72),(R (R Z193 u66 66) u72 72)⟩,⟨Z1467,(R (R Z7339 u16 16) u80 80),Z1467,Z1467⟩,(R u113 Z2506 113),Z3763⟩,⟨⟨(R u45 Z634 45),(R (R (R Z6290 u16 16) u64 64) u80 80),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1605,Z7440,Z1605,Z1605⟩,Z2734,(R (R (R Z4412 u60 60) u87 87) u124 124)⟩,⟨⟨Z1026,Z6810,Z1026,Z1026⟩,⟨Z1888,Z7641,Z1888,Z1888⟩,(R (R Z2996 u90 90) u124 124),(R (R (R Z4898 u60 60) u72 72) u124 124)⟩,⟨⟨(R (R (R Z1248 u72 72) u86 86) u87 87),Z7198,(R (R (R Z1248 u72 72) u86 86) u87 87),(R (R (R Z1248 u72 72) u86 86) u87 87)⟩,⟨(R u43 Z2221 43),(R Z7845 u64 64),(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z3399,(R Z5333 u87 87)⟩⟩,⟨⟨⟨Z372,(R (R Z5808 u60 60) u124 124),Z372,Z372⟩,⟨Z1504,(R (R Z7360 u16 16) u80 80),Z1504,Z1504⟩,(R u49 Z2525 49),Z3873⟩,⟨⟨(R Z772 u80 80),Z6404,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z7485 u64 64),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,Z2821,(R (R Z4681 u60 60) u124 124)⟩,⟨⟨Z1065,(R (R Z7053 u16 16) u80 80),Z1065,Z1065⟩,⟨Z2012,Z7673,Z2012,Z2012⟩,(R u109 Z3145 109),Z4997⟩,⟨⟨(R u26 Z1312 26),(R Z7247 u64 64),(R u26 Z1312 26),(R u26 Z1312 26)⟩,Z2242,Z3517,(R Z5443 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R (R Z5539 u60 60) u87 87) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1361,(R (R Z7304 u16 16) u80 80),Z1361,Z1361⟩,(R u109 Z2319 109),Z3617⟩,⟨⟨(R u43 Z522 43),(R Z6028 u64 64),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u62 (R u26 Z1537 26) 62),(R (R Z7386 u16 16) u80 80),(R u62 (R u26 Z1537 26) 62),(R u62 (R u26 Z1537 26) 62)⟩,(R u113 Z2604 113),(R (R (R Z4040 u60 60) u72 72) u124 124)⟩,⟨⟨Z960,Z6735,Z960,Z960⟩,⟨(R u113 (R u65 Z1720 65) 113),Z7572,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2870,(R Z4744 u72 72)⟩,⟨⟨Z1153,Z7137,Z1153,Z1153⟩,⟨Z2068,Z7728,Z2068,Z2068⟩,Z3246,(R Z5210 u86 86)⟩⟩,⟨⟨⟨Z159,(R (R Z5660 u60 60) u124 124),Z159,Z159⟩,⟨(R u26 Z1424 26),(R (R Z7327 u16 16) u80 80),(R u26 Z1424 26),(R u26 Z1424 26)⟩,(R Z2457 u16 16),Z3710⟩,⟨⟨(R Z590 u16 16),(R (R Z6246 u16 16) u80 80),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1585,Z7418,Z1585,Z1585⟩,(R u49 Z2687 49),Z4278⟩,⟨⟨Z1000,Z6781,Z1000,Z1000⟩,⟨Z1837,Z7603,Z1837,Z1837⟩,(R u113 Z2921 113),(R (R (R (R Z4823 u60 60) u72 72) u87 87) u124 124)⟩,⟨⟨Z1210,(R (R Z7179 u16 16) u80 80),Z1210,Z1210⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7784,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R Z3315 u124 124),Z5281⟩⟩,⟨⟨⟨Z308,Z5755,Z308,Z308⟩,⟨Z1487,(R (R Z7343 u16 16) u80 80),Z1487,Z1487⟩,(R u113 Z2510 113),Z3794⟩,⟨⟨(R u109 Z657 109),Z6304,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1614,Z7445,Z1614,Z1614⟩,(R u102 Z2763 102),Z4510⟩,⟨⟨Z1030,Z6820,Z1030,Z1030⟩,⟨(R u109 (R u102 Z1924 102) 109),Z7648,(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,(R u43 Z3016 43),Z4942⟩,⟨⟨(R (R Z1253 u72 72) u86 86),Z7217,(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,(R u43 Z2225 43),Z3439,Z5363⟩⟩,⟨⟨⟨(R (R Z379 u6 6) u16 16),Z5839,(R (R Z379 u6 6) u16 16),(R (R Z379 u6 6) u16 16)⟩,⟨Z1513,(R (R Z7364 u16 16) u80 80),Z1513,Z1513⟩,(R u49 Z2529 49),Z3877⟩,⟨⟨Z776,Z6460,Z776,Z776⟩,⟨Z1653,Z7492,Z1653,Z1653⟩,(R Z2838 u87 87),Z4690⟩,⟨⟨(R (R Z1093 u69 69) u86 86),(R (R Z7064 u16 16) u80 80),(R (R Z1093 u69 69) u86 86),(R (R Z1093 u69 69) u86 86)⟩,⟨Z2021,Z7678,Z2021,Z2021⟩,(R Z3153 u126 126),Z5012⟩,⟨⟨(R u26 Z1316 26),(R Z7256 u64 64),(R u26 Z1316 26),(R u26 Z1316 26)⟩,(R u43 Z2247 43),Z3545,(R (R (R Z5461 u60 60) u86 86) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z5558 u87 87),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1383,(R (R Z7308 u16 16) u80 80),Z1383,Z1383⟩,(R u45 Z2330 45),Z3633⟩,⟨⟨(R u107 Z547 107),(R (R Z6170 u16 16) u80 80),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1573,(R (R Z7393 u16 16) u80 80),Z1573,Z1573⟩,Z2626,(R (R Z4110 u60 60) u124 124)⟩,⟨⟨(R Z984 u87 87),(R (R Z6764 u16 16) u80 80),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1755,Z7578,Z1755,Z1755⟩,Z2875,(R Z4772 u72 72)⟩,⟨⟨Z1159,Z7142,Z1159,Z1159⟩,⟨(R u102 Z2077 102),Z7739,(R u102 Z2077 102),(R u102 Z2077 102)⟩,Z3260,(R Z5223 u87 87)⟩⟩,⟨⟨⟨Z165,(R (R Z5695 u60 60) u124 124),Z165,Z165⟩,⟨Z1445,(R (R (R Z7331 u16 16) u64 64) u80 80),Z1445,Z1445⟩,Z2478,Z3733⟩,⟨⟨(R Z612 u80 80),(R (R Z6258 u16 16) u80 80),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1589,Z7424,Z1589,Z1589⟩,(R u113 Z2712 113),Z4310⟩,⟨⟨Z1005,Z6788,Z1005,Z1005⟩,⟨Z1856,Z7619,Z1856,Z1856⟩,Z2942,(R (R (R Z4856 u60 60) u72 72) u124 124)⟩,⟨⟨Z1214,(R (R Z7184 u16 16) u80 80),Z1214,Z1214⟩,⟨(R Z2202 u110 110),(R Z7796 u64 64),(R Z2202 u110 110),(R Z2202 u110 110)⟩,Z3328,(R (R Z5300 u60 60) u124 124)⟩⟩,⟨⟨⟨Z323,(R (R Z5776 u60 60) u124 124),Z323,Z323⟩,⟨Z1493,(R (R Z7349 u16 16) u80 80),Z1493,Z1493⟩,(R u113 Z2515 113),Z3825⟩,⟨⟨(R u78 (R u70 Z714 70) 78),Z6312,(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨Z1625,(R Z7452 u64 64),Z1625,Z1625⟩,Z2795,(R (R Z4544 u60 60) u124 124)⟩,⟨⟨Z1034,Z6825,Z1034,Z1034⟩,⟨(R u102 (R u70 Z1979 70) 102),Z7655,(R u102 (R u70 Z1979 70) 102),(R u102 (R u70 Z1979 70) 102)⟩,(R u107 Z3041 107),(R Z4955 u86 86)⟩,⟨⟨Z1293,Z7227,Z1293,Z1293⟩,(R u107 Z2229 107),Z3464,(R (R Z5379 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z449 65),(R (R Z5847 u60 60) u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1517,(R (R Z7368 u16 16) u80 80),Z1517,Z1517⟩,(R u113 Z2550 113),Z3881⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6478,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1660,Z7507,Z1660,Z1660⟩,Z2843,(R (R Z4699 u60 60) u124 124)⟩,⟨⟨Z1099,Z7076,Z1099,Z1099⟩,⟨Z2043,(R Z7684 u64 64),Z2043,Z2043⟩,(R u62 Z3183 62),Z5028⟩,⟨⟨(R u26 Z1320 26),(R Z7292 u64 64),(R u26 Z1320 26),(R u26 Z1320 26)⟩,(R u107 Z2270 107),Z3570,(R (R (R Z5491 u60 60) u86 86) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z5521 u87 87),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u26 Z1325 26),(R (R Z7297 u16 16) u80 80),(R u26 Z1325 26),(R u26 Z1325 26)⟩,(R u45 Z2299 45),Z3593⟩,⟨⟨(R u26 Z479 26),Z5859,(R u26 Z479 26),(R u26 Z479 26)⟩,⟨(R u62 Z1523 62),(R (R Z7377 u16 16) u80 80),(R u62 Z1523 62),(R u62 Z1523 62)⟩,(R u113 Z2556 113),Z3886⟩,⟨⟨(R u26 Z894 26),Z6564,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R Z1672 u80 80),Z7533,(R Z1672 u80 80),(R Z1672 u80 80)⟩,Z2852,(R (R Z4728 u60 60) u124 124)⟩,⟨⟨Z1108,Z7101,Z1108,Z1108⟩,⟨Z2054,(R Z7696 u64 64),Z2054,Z2054⟩,(R Z3235 u64 64),Z5053⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z5574 u60 60) u87 87) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1411,(R (R (R Z7319 u16 16) u64 64) u80 80),Z1411,Z1411⟩,(R u45 (R u43 Z2394 43) 45),Z3680⟩,⟨⟨(R u107 Z557 107),Z6218,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1578,Z7401,Z1578,Z1578⟩,(R Z2654 u60 60),Z4210⟩,⟨⟨Z992,(R (R Z6770 u16 16) u80 80),Z992,Z992⟩,⟨(R u43 Z1789 43),Z7593,(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2882,(R (R (R Z4799 u72 72) u86 86) u87 87)⟩,⟨⟨Z1166,(R Z7172 u64 64),Z1166,Z1166⟩,⟨(R u102 Z2087 102),Z7772,(R u102 Z2087 102),(R u102 Z2087 102)⟩,Z3299,Z5248⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u72 72),(R (R Z5714 u60 60) u124 124),(R (R Z188 u66 66) u72 72),(R (R Z188 u66 66) u72 72)⟩,⟨(R Z1464 u124 124),(R (R Z7336 u16 16) u80 80),(R Z1464 u124 124),(R Z1464 u124 124)⟩,(R u49 Z2490 49),Z3759⟩,⟨⟨Z618,(R (R Z6278 u16 16) u80 80),Z618,Z618⟩,⟨Z1601,(R Z7433 u64 64),Z1601,Z1601⟩,(R u113 Z2720 113),(R (R (R Z4409 u60 60) u87 87) u124 124)⟩,⟨⟨Z1018,Z6801,Z1018,Z1018⟩,⟨Z1885,Z7633,Z1885,Z1885⟩,(R (R Z2993 u124 124) u126 126),(R (R (R Z4886 u60 60) u72 72) u124 124)⟩,⟨⟨Z1221,Z7191,Z1221,Z1221⟩,⟨(R u43 Z2213 43),Z7834,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3392,(R (R (R Z5324 u60 60) u86 86) u124 124)⟩⟩,⟨⟨⟨Z359,(R (R Z5799 u60 60) u124 124),Z359,Z359⟩,⟨Z1499,(R (R Z7355 u16 16) u80 80),Z1499,Z1499⟩,(R u113 Z2521 113),Z3861⟩,⟨⟨(R Z748 u16 16),(R Z6348 u64 64),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1646 u16 16),Z7459,(R Z1646 u16 16),(R Z1646 u16 16)⟩,Z2815,(R (R Z4610 u60 60) u124 124)⟩,⟨⟨Z1041,(R Z6855 u64 64),Z1041,Z1041⟩,⟨(R (R u102 Z1990 102) u110 110),Z7663,(R (R u102 Z1990 102) u110 110),(R (R u102 Z1990 102) u110 110)⟩,(R u62 (R u45 Z3115 45) 62),(R (R (R Z4976 u60 60) u87 87) u124 124)⟩,⟨⟨(R u26 Z1309 26),Z7239,(R u26 Z1309 26),(R u26 Z1309 26)⟩,(R u107 Z2236 107),Z3500,(R (R Z5420 u86 86) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R Z5529 u60 60) u87 87) u124 124),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R u26 Z1330 26),(R (R Z7301 u16 16) u80 80),(R u26 Z1330 26),(R u26 Z1330 26)⟩,(R u45 Z2310 45),Z3614⟩,⟨⟨(R (R Z509 u66 66) u90 90),(R (R Z5870 u60 60) u124 124),(R (R Z509 u66 66) u90 90),(R (R Z509 u66 66) u90 90)⟩,⟨(R u26 Z1530 26),(R (R Z7383 u16 16) u80 80),(R u26 Z1530 26),(R u26 Z1530 26)⟩,(R u49 Z2576 49),(R (R (R Z4037 u60 60) u72 72) u124 124)⟩,⟨⟨(R (R Z932 u66 66) u86 86),(R Z6688 u64 64),(R (R Z932 u66 66) u86 86),(R (R Z932 u66 66) u86 86)⟩,⟨(R Z1677 u80 80),Z7568,(R Z1677 u80 80),(R Z1677 u80 80)⟩,(R Z2864 u64 64),(R Z4739 u72 72)⟩,⟨⟨Z1150,Z7109,Z1150,Z1150⟩,⟨Z2058,(R Z7704 u64 64),Z2058,Z2058⟩,Z3239,(R (R Z5205 u60 60) u124 124)⟩⟩,⟨⟨⟨Z139,(R (R (R Z5581 u60 60) u87 87) u124 124),Z139,Z139⟩,⟨(R u26 Z1415 26),(R (R Z7323 u16 16) u80 80),(R u26 Z1415 26),(R u26 Z1415 26)⟩,(R u109 (R u107 Z2420 107) 109),Z3691⟩,⟨⟨(R Z586 u16 16),(R (R Z6236 u16 16) u80 80),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1582,Z7413,Z1582,Z1582⟩,(R Z2679 u124 124),(R Z4258 u87 87)⟩,⟨⟨Z996,(R (R Z6777 u16 16) u80 80),Z996,Z996⟩,⟨(R u107 Z1828 107),Z7600,(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2888,(R (R (R (R Z4810 u60 60) u72 72) u86 86) u124 124)⟩,⟨⟨Z1204,(R (R Z7176 u16 16) u80 80),Z1204,Z1204⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7777,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R (R Z3312 u124 124) u126 126),Z5270⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z5744 u60 60) u124 124),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1468,(R (R Z7340 u16 16) u80 80),Z1468,Z1468⟩,(R u113 Z2507 113),Z3764⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z6296,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1608,Z7442,Z1608,Z1608⟩,(R u62 Z2749 62),Z4470⟩,⟨⟨Z1027,Z6811,Z1027,Z1027⟩,⟨Z1889,(R Z7642 u64 64),Z1889,Z1889⟩,(R (R Z2997 u90 90) u126 126),(R Z4900 u72 72)⟩,⟨⟨(R (R Z1249 u86 86) u87 87),Z7200,(R (R Z1249 u86 86) u87 87),(R (R Z1249 u86 86) u87 87)⟩,⟨(R u43 Z2222 43),(R Z7851 u64 64),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3432,(R Z5335 u87 87)⟩⟩,⟨⟨⟨(R (R Z374 u6 6) u16 16),(R (R Z5811 u60 60) u124 124),(R (R Z374 u6 6) u16 16),(R (R Z374 u6 6) u16 16)⟩,⟨Z1505,(R (R (R Z7361 u16 16) u64 64) u80 80),Z1505,Z1505⟩,(R u49 Z2526 49),Z3874⟩,⟨⟨(R Z773 u80 80),Z6416,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z7488 u64 64),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R Z2835 u87 87),(R (R Z4682 u60 60) u124 124)⟩,⟨⟨(R (R (R Z1089 u69 69) u86 86) u87 87),(R (R Z7055 u16 16) u80 80),(R (R (R Z1089 u69 69) u86 86) u87 87),(R (R (R Z1089 u69 69) u86 86) u87 87)⟩,⟨Z2017,Z7674,Z2017,Z2017⟩,(R u109 Z3147 109),(R (R Z4999 u60 60) u124 124)⟩,⟨⟨(R u26 Z1313 26),Z7248,(R u26 Z1313 26),(R u26 Z1313 26)⟩,(R u43 Z2243 43),Z3519,(R (R (R Z5451 u60 60) u86 86) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z5544 u87 87),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1362,(R (R Z7305 u16 16) u80 80),Z1362,Z1362⟩,(R u109 Z2324 109),Z3618⟩,⟨⟨(R u43 Z531 43),Z6110,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u78 Z1548 78),(R (R Z7388 u16 16) u80 80),(R u78 Z1548 78),(R u78 Z1548 78)⟩,(R u113 Z2605 113),(R Z4064 u86 86)⟩,⟨⟨Z970,Z6739,Z970,Z970⟩,⟨(R u113 (R u65 Z1723 65) 113),Z7573,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2871,(R (R (R Z4748 u60 60) u72 72) u124 124)⟩,⟨⟨Z1154,Z7139,Z1154,Z1154⟩,⟨Z2069,(R Z7729 u64 64),Z2069,Z2069⟩,Z3250,(R Z5211 u86 86)⟩⟩,⟨⟨⟨Z160,(R (R Z5669 u60 60) u124 124),Z160,Z160⟩,⟨(R u26 Z1425 26),(R (R Z7328 u16 16) u80 80),(R u26 Z1425 26),(R u26 Z1425 26)⟩,(R (R Z2458 u16 16) u64 64),Z3713⟩,⟨⟨(R Z591 u16 16),(R (R Z6248 u16 16) u80 80),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1586,Z7421,Z1586,Z1586⟩,(R u49 Z2688 49),Z4294⟩,⟨⟨Z1001,Z6783,Z1001,Z1001⟩,⟨Z1849,(R Z7604 u64 64),Z1849,Z1849⟩,(R u113 Z2924 113),(R Z4839 u72 72)⟩,⟨⟨Z1211,(R (R Z7180 u16 16) u80 80),Z1211,Z1211⟩,⟨Z2155,(R Z7786 u64 64),Z2155,Z2155⟩,(R (R Z3316 u124 124) u126 126),(R (R Z5282 u60 60) u124 124)⟩⟩,⟨⟨⟨Z309,(R (R Z5758 u60 60) u124 124),Z309,Z309⟩,⟨Z1488,(R (R Z7344 u16 16) u80 80),Z1488,Z1488⟩,(R u113 Z2511 113),Z3799⟩,⟨⟨(R u109 Z660 109),Z6306,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1617,Z7448,Z1617,Z1617⟩,(R u102 Z2772 102),Z4514⟩,⟨⟨Z1031,Z6821,Z1031,Z1031⟩,⟨(R u102 Z1972 102),(R Z7651 u64 64),(R u102 Z1972 102),(R u102 Z1972 102)⟩,(R u43 Z3018 43),(R (R Z4949 u60 60) u124 124)⟩,⟨⟨Z1254,Z7218,Z1254,Z1254⟩,(R u107 Z2226 107),Z3460,Z5364⟩⟩,⟨⟨⟨(R u65 Z434 65),(R (R Z5840 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1514,(R (R Z7365 u16 16) u80 80),Z1514,Z1514⟩,(R u49 Z2530 49),Z3878⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6470,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1655,Z7501,Z1655,Z1655⟩,(R Z2839 u87 87),Z4692⟩,⟨⟨(R (R Z1094 u69 69) u87 87),(R (R Z7065 u16 16) u80 80),(R (R Z1094 u69 69) u87 87),(R (R Z1094 u69 69) u87 87)⟩,⟨Z2022,Z7679,Z2022,Z2022⟩,(R (R u62 Z3180 62) u64 64),(R (R Z5018 u60 60) u124 124)⟩,⟨⟨(R u26 Z1317 26),Z7257,(R u26 Z1317 26),(R u26 Z1317 26)⟩,(R u43 Z2249 43),Z3546,(R Z5463 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z5566 u87 87),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1407,(R (R Z7310 u16 16) u80 80),Z1407,Z1407⟩,(R u62 (R u45 Z2332 45) 62),Z3635⟩,⟨⟨(R u107 Z548 107),(R (R Z6172 u16 16) u80 80),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1574,(R (R (R Z7394 u16 16) u64 64) u80 80),Z1574,Z1574⟩,(R Z2650 u60 60),(R (R Z4111 u60 60) u124 124)⟩,⟨⟨(R Z985 u87 87),(R (R Z6765 u16 16) u80 80),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R Z1756 u38 38),Z7579,(R Z1756 u38 38),(R Z1756 u38 38)⟩,Z2877,(R Z4774 u72 72)⟩,⟨⟨Z1160,Z7143,Z1160,Z1160⟩,⟨(R u102 Z2078 102),(R Z7740 u64 64),(R u102 Z2078 102),(R u102 Z2078 102)⟩,Z3261,(R Z5224 u87 87)⟩⟩,⟨⟨⟨Z175,(R (R Z5699 u60 60) u124 124),Z175,Z175⟩,⟨Z1447,(R (R Z7332 u16 16) u80 80),Z1447,Z1447⟩,(R Z2482 u110 110),Z3737⟩,⟨⟨(R Z613 u80 80),(R (R Z6260 u16 16) u80 80),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1590,Z7425,Z1590,Z1590⟩,(R u113 Z2713 113),(R (R (R Z4358 u60 60) u86 86) u124 124)⟩,⟨⟨Z1007,Z6793,Z1007,Z1007⟩,⟨Z1859,(R Z7622 u64 64),Z1859,Z1859⟩,Z2946,(R Z4859 u72 72)⟩,⟨⟨Z1215,(R (R Z7186 u16 16) u80 80),Z1215,Z1215⟩,⟨(R Z2203 u110 110),(R Z7817 u64 64),(R Z2203 u110 110),(R Z2203 u110 110)⟩,Z3339,(R (R Z5304 u60 60) u124 124)⟩⟩,⟨⟨⟨(R (R (R Z347 u69 69) u72 72) u87 87),(R (R Z5780 u60 60) u124 124),(R (R (R Z347 u69 69) u72 72) u87 87),(R (R (R Z347 u69 69) u72 72) u87 87)⟩,⟨Z1494,(R (R Z7351 u16 16) u80 80),Z1494,Z1494⟩,(R u113 Z2516 113),Z3826⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u110 110),Z6314,(R (R (R u78 Z720 78) u80 80) u110 110),(R (R (R u78 Z720 78) u80 80) u110 110)⟩,⟨Z1626,Z7453,Z1626,Z1626⟩,Z2796,Z4550⟩,⟨⟨Z1035,(R Z6828 u64 64),Z1035,Z1035⟩,⟨(R u102 Z1981 102),Z7656,(R u102 Z1981 102),(R u102 Z1981 102)⟩,(R u107 Z3044 107),(R Z4957 u86 86)⟩,⟨⟨(R Z1301 u90 90),Z7228,(R Z1301 u90 90),(R Z1301 u90 90)⟩,(R u107 Z2230 107),Z3465,Z5381⟩⟩,⟨⟨⟨Z455,Z5849,Z455,Z455⟩,⟨Z1518,(R (R (R Z7369 u16 16) u64 64) u80 80),Z1518,Z1518⟩,(R u113 Z2551 113),Z3882⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6482,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1662,Z7513,Z1662,Z1662⟩,Z2844,(R (R Z4700 u60 60) u124 124)⟩,⟨⟨Z1100,Z7077,Z1100,Z1100⟩,⟨Z2044,(R Z7687 u64 64),Z2044,Z2044⟩,(R (R u62 Z3184 62) u64 64),(R (R Z5039 u60 60) u124 124)⟩,⟨⟨(R u26 Z1321 26),(R (R Z7293 u16 16) u80 80),(R u26 Z1321 26),(R u26 Z1321 26)⟩,(R u107 Z2272 107),Z3572,(R (R (R Z5496 u60 60) u86 86) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18827 ok18827)
