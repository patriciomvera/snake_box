import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s25975 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 900827138058944536) (lf 57349) (lf 57349)) (node (lf 88859811120685952352403462) (lf 864774696439644184) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 106115624272048) (lf 6493893499862860808200) (lf 106115624272048) (lf 106115624272048)) (node (lf 61030076637231) (lf 1098968476816998436) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 92919001325703) (lf 136352529481848) (lf 92919001325703) (lf 92919001325703)) (node (lf 95119232770189) (lf 94569274900520) (lf 95119232770189) (lf 95119232770189)) (node (lf 42336231399437) (lf 129751768203276) (lf 42336231399437) (lf 42336231399437)) (node (lf 136355885498596) (lf 8560172052492199690288) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 927828394254614662) (lf 1117005970372755534) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 12416606357) (lf 100060658843694) (lf 12416606357) (lf 12416606357)) (node (lf 1630359) (lf 765690006005432334) (lf 1630359) (lf 1630359)) (node (lf 141303889133760) (lf 9003074071839315427408) (lf 141303889133760) (lf 141303889133760))) (node (node (lf 972861642219094152) (lf 900825488254632000) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 16711622825) (lf 950357387037261832) (lf 16711622825) (lf 16711622825)) (node (lf 15638257831) (lf 134152230699056) (lf 15638257831) (lf 15638257831)) (lf 3309923))) (node (node (node (lf 1597587) (lf 927848736225869854) (lf 1597587) (lf 1597587)) (node (lf 31338833174537) (lf 7084306415907579953182) (lf 31338833174537) (lf 31338833174537)) (node (lf 125357748953282) (lf 738665109706276872) (lf 125357748953282) (lf 125357748953282)) (node (lf 62129856946257) (lf 8560081975002093977638) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1138699) (lf 900819991971561526) (lf 1138699) (lf 1138699)) (node (lf 61026184060971) (lf 8855256902879259574312) (lf 61026184060971) (lf 61026184060971)) (node (lf 495439944778072078) (lf 792710504258076684) (lf 495439944778072078) (lf 495439944778072078)) (node (lf 66528306077753) (lf 8707800049377184710706) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 936845489248239752) (lf 94568604368926) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 65424767508531) (lf 7084387493895012302902) (lf 65424767508531) (lf 65424767508531)) (node (lf 2056403) (lf 114359142055956) (lf 2056403) (lf 2056403)) (lf 3293453)) (node (node (lf 10671579275) (lf 774706007527112728) (lf 10671579275) (lf 10671579275)) (node (lf 4501284810151336165402) (lf 116009483075620) (lf 4501284810151336165402) (lf 4501284810151336165402)) (node (lf 136904835915977) (lf 13959299132) (lf 136904835915977) (lf 136904835915977)) (lf 3252619))) (node (node (node (lf 11074117765) (lf 900827139132686376) (lf 11074117765) (lf 11074117765)) (node (lf 97318121824393) (lf 1080950779504082974) (lf 97318121824393) (lf 97318121824393)) (node (lf 57729796874309) (lf 6789194527430081380360) (lf 57729796874309) (lf 57729796874309)) (node (lf 132507192074449) (lf 1153025969352065062) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1207006482449645572) (lf 1080966172667043898) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 62126769446959) (lf 1080956277062467624) (lf 62126769446959) (lf 62126769446959)) (node (lf 62127843418185) (lf 140746884087820) (lf 62127843418185) (lf 62127843418185)) (node (lf 9187586568371679461560) (lf 1153049060304551992) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1253525) (lf 92368641032232) (lf 1253525) (lf 1253525)) (node (lf 7010591510958326464662) (lf 9150666024534118629430) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1892547) (lf 127554355527716) (lf 1892547) (lf 1892547)) (lf 3227943)) (node (node (lf 34086941016078) (lf 8855193843688383250456) (lf 34086941016078) (lf 34086941016078)) (node (lf 35738356211759) (lf 140751649767472) (lf 35738356211759) (lf 35738356211759)) (node (lf 9150666052578913616040) (lf 130855843250256) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 100065222246435))) (node (node (node (lf 11208417415) (lf 102266124656698) (lf 11208417415) (lf 11208417415)) (node (lf 1400875) (lf 7600923336363444011038) (lf 1400875) (lf 1400875)) (node (lf 119311039013001) (lf 1153035862943596552) (lf 119311039013001) (lf 119311039013001)) (node (lf 9445818464106941382832) (lf 1153029268155433002) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 43433863667727) (lf 1116998268757762112) (lf 43433863667727) (lf 43433863667727)) (node (lf 1080961228892078224) (lf 102266124730426) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 7852302357) (lf 101164599672846) (lf 7852302357) (lf 7852302357)) (node (lf 7785513020) (lf 140753326932028) (lf 7785513020) (lf 7785513020))) (node (node (lf 12282224791) (lf 113259361976366) (lf 12282224791) (lf 12282224791)) (node (lf 66524279021593) (lf 7600959383852160712768) (lf 66524279021593) (lf 66524279021593)) (node (lf 6778560549) (lf 101166478721066) (lf 6778560549) (lf 6778560549)) (lf 3178809)) (node (node (lf 1315073083908046852) (lf 1080947480969199640) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 12819292319) (lf 130856044576828) (lf 12819292319) (lf 12819292319)) (node (lf 7584194667) (lf 6789194542823244169252) (lf 7584194667) (lf 7584194667)) (lf 113262785069134)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080971123154092056) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035927981128999074) (lf 900803493458673688) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 140750441873584) (lf 96766150443016) (lf 140750441873584) (lf 140750441873584)) (node (lf 13503521126143666798638) (lf 8707745998485074772004) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 92918464454789) (lf 109962102112302) (lf 92918464454789) (lf 92918464454789)) (node (lf 130304007577765) (lf 819747494782418984) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928551661581) (lf 6493992581253686394892) (lf 59928551661581) (lf 59928551661581)) (node (lf 8121147447) (lf 8707800048277673082928) (lf 8121147447) (lf 8121147447))) (node (node (lf 97316511015049) (lf 756688309945958424) (lf 97316511015049) (lf 97316511015049)) (node (lf 16443138197) (lf 864793387331960878) (lf 16443138197) (lf 16443138197)) (node (lf 14564270233) (lf 801718803024461838) (lf 14564270233) (lf 14564270233)) (node (lf 3252619) (lf 8781713156148537688168) (lf 3252619) (lf 3252619))) (node (node (lf 972878684850651272) (lf 1116998270368809024) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 136901614182553) (lf 1098994316682887176) (lf 136901614182553) (lf 136901614182553)) (node (lf 9076870068535266164902) (lf 114361155321906) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3228009))) (node (node (node (lf 2483101701) (lf 94569275613224) (lf 2483101701) (lf 2483101701)) (node (lf 26940786647049) (lf 94568603566110) (lf 26940786647049) (lf 26940786647049)) (node (lf 1630279) (lf 8781388844198808289288) (lf 1630279) (lf 1630279)) (node (lf 62129856716849) (lf 7010591501604692099110) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5033271307) (lf 107214598144054) (lf 5033271307) (lf 5033271307)) (node (lf 34637904994319) (lf 837761894768394280) (lf 34637904994319) (lf 34637904994319)) (node (lf 936862535504150670) (lf 1153018271025725452) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 66528238960696) (lf 882806686598266936) (lf 66528238960696) (lf 66528238960696))) (node (node (lf 10403094675) (lf 864777999537930270) (lf 10403094675) (lf 10403094675)) (node (lf 4353710855362368127014) (lf 9150422830154240180278) (lf 4353710855362368127014) (lf 4353710855362368127014)) (node (lf 2056347) (lf 7674638249566820237332) (lf 2056347) (lf 2056347)) (lf 3326223)) (node (node (lf 10403094669) (lf 7084261376612771282968) (lf 10403094669) (lf 10403094669)) (node (lf 855786745484361882) (lf 116009617293350) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 132506789388457) (lf 16375513148) (lf 132506789388457) (lf 132506789388457)) (lf 13086605347))) (node (node (node (lf 13221798021) (lf 1116985077504344104) (lf 13221798021) (lf 13221798021)) (node (lf 97318121808009) (lf 7379517371482252951582) (lf 97318121808009) (lf 97318121808009)) (node (lf 468418346611163204) (lf 7674638242969750470664) (lf 468418346611163204) (lf 468418346611163204)) (node (lf 132507191877809) (lf 1153049059096592422) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 95117487743115) (lf 1116999922454822970) (lf 95117487743115) (lf 95117487743115)) (node (lf 1369155863667154984) (lf 102266124582958) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 132505178595529) (lf 9002893890470824935436) (lf 132505178595529) (lf 132505178595529)) (node (lf 1007675) (lf 1044939574134423612) (lf 1007675) (lf 1007675))) (node (node (lf 3691192343) (lf 100067102031926) (lf 3691192343) (lf 3691192343)) (node (lf 9076653869361651826838) (lf 8855301948771138011194) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990851) (lf 93469628776486) (lf 1990851) (lf 1990851)) (lf 3195179)) (node (node (lf 104464276209814) (lf 837764098891923480) (lf 104464276209814) (lf 104464276209814)) (node (lf 34638576148511) (lf 1071972721737187378) (lf 34638576148511) (lf 34638576148511)) (node (lf 7315742763) (lf 130857453863016) (lf 7315742763) (lf 7315742763)) (lf 102264245534755))) (node (node (node (lf 22541666164743) (lf 105564659540032) (lf 22541666164743) (lf 22541666164743)) (node (lf 10994736881380117200906) (lf 7600959365160463040542) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8560226109437932765320) (lf 1153051256106614792) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 549504033510809650) (lf 7674647272159237783600) (lf 549504033510809650) (lf 549504033510809650))) (node (node (lf 9961593105864873598982) (lf 927851487487967304) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 11289668611578869858322) (lf 900825490133680192) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 974919) (lf 114358739402766) (lf 974919) (lf 974919)) (node (lf 17248936127) (lf 8560226103384309628990) (lf 17248936127) (lf 17248936127))) (node (node (lf 31337759301641) (lf 864791193677463606) (lf 31337759301641) (lf 31337759301641)) (node (lf 12416639145) (lf 1116998268757835840) (lf 12416639145) (lf 12416639145)) (node (lf 15638241445) (lf 130853293113386) (lf 15638241445) (lf 15638241445)) (lf 3244349)) (node (node (lf 11611218085) (lf 7379517368183718068248) (lf 11611218085) (lf 11611218085)) (node (lf 35738356260913) (lf 1098994320709419076) (lf 35738356260913) (lf 35738356260913)) (node (lf 132507057873069) (lf 8781442902787499622436) (lf 132507057873069) (lf 132507057873069)) (lf 136349106503747)))) (node (node (node (node (lf 1335429) (lf 107213927727134) (lf 1335429) (lf 1335429)) (node (lf 1384489) (lf 1080947480969445400) (lf 1384489) (lf 1384489)) (node (lf 614467) (lf 114358336749576) (lf 614467) (lf 614467)) (node (lf 16175194343) (lf 1153049058962374692) (lf 16175194343) (lf 16175194343))) (node (node (lf 110512261177481) (lf 113262784528430) (lf 110512261177481) (lf 110512261177481)) (node (lf 1062946280693907620) (lf 92364077383720) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 486431095920295948) (lf 8560027917512914272268) (lf 486431095920295948) (lf 486431095920295948)) (node (lf 2040055) (lf 8707908134668730171440) (lf 2040055) (lf 2040055))) (node (node (lf 114908697043081) (lf 837753103238774808) (lf 114908697043081) (lf 114908697043081)) (node (lf 16443023509) (lf 900825483422728238) (lf 16443023509) (lf 16443023509)) (node (lf 614427) (lf 1071934784022216718) (lf 614427) (lf 614427)) (node (lf 3326211) (lf 1153052362329145452) (lf 3326211) (lf 3326211))) (node (node (lf 3959676955) (lf 1117002668415320136) (lf 3959676955) (lf 3959676955)) (node (lf 34638710399019) (lf 116007872462860) (lf 34638710399019) (lf 34638710399019)) (node (lf 62129453998121) (lf 107764488110136) (lf 62129453998121) (lf 62129453998121)) (lf 3195245))) (node (node (node (lf 4630618117) (lf 107213658374184) (lf 4630618117) (lf 4630618117)) (node (lf 57727112224777) (lf 900814494077878302) (lf 57727112224777) (lf 57727112224777)) (node (lf 6912794631) (lf 6789149491433807593480) (lf 6912794631) (lf 6912794631)) (node (lf 62129454063665) (lf 1153022670817132582) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 9597722763) (lf 1116999922186387510) (lf 9597722763) (lf 9597722763)) (node (lf 61026049810471) (lf 864783492532666408) (lf 61026049810471) (lf 61026049810471)) (node (lf 1712209) (lf 8707691942095406694412) (lf 1712209) (lf 1712209)) (node (lf 141303956283609) (lf 1153025970560024632) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1220629) (lf 1080950781652107294) (lf 1220629) (lf 1220629)) (node (lf 101717107957927) (lf 8855301946572114755638) (lf 101717107957927) (lf 101717107957927)) (node (lf 106994141370981130044981282) (lf 8707800032884510294036) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178789)) (node (node (lf 14765211796) (lf 9150296712871999160344) (lf 14765211796) (lf 14765211796)) (node (lf 1126002723126591642) (lf 1098994318696153126) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 136905372803241) (lf 129755123646526) (lf 136905372803241) (lf 136905372803241)) (lf 89620802043934))) (node (node (node (lf 2617368583) (lf 11543273518) (lf 2617368583) (lf 2617368583)) (node (lf 128105521225897) (lf 7084387480700872769566) (lf 128105521225897) (lf 128105521225897)) (node (lf 110514274869385) (lf 8560117987306438590472) (lf 110514274869385) (lf 110514274869385)) (node (lf 141303419347153) (lf 8707664936990316838954) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 11611021453) (lf 900827140743299136) (lf 11611021453) (lf 11611021453)) (node (lf 106114751766673) (lf 864791195556511798) (lf 106114751766673) (lf 106114751766673)) (node (lf 131955422773448) (lf 8781713105571002810380) (lf 131955422773448) (lf 131955422773448)) (node (lf 16846315707) (lf 1071964470836232252) (lf 16846315707) (lf 16846315707))) (node (node (lf 3691175943) (lf 11543904332) (lf 3691175943) (lf 3691175943)) (node (lf 35737953558553) (lf 8855337977568157040698) (lf 35737953558553) (lf 35737953558553)) (node (lf 1876069) (lf 104464745218086) (lf 1876069) (lf 1876069)) (lf 3178801)) (node (node (lf 303139) (lf 927836091439497240) (lf 303139) (lf 303139)) (node (lf 106115691405471) (lf 1044951124375568440) (lf 106115691405471) (lf 106115691405471)) (node (lf 16846266603) (lf 17181818990) (lf 16846266603) (lf 16846266603)) (lf 105562780467235))) (node (node (node (lf 9740061028098481635332) (lf 11544059980) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 837764100167843978) (lf 1116979577060163614) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1663051) (lf 6493893502061884063756) (lf 1663051) (lf 1663051)) (node (lf 9224480056519836713138) (lf 1153022671488221232) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 113809185431687) (lf 1117002666804314147) (lf 113809185431687) (lf 113809185431687)) (node (lf 12550856883) (lf 1116998272247857216) (lf 12550856883) (lf 12550856883)) (node (lf 1777875) (lf 6493992582353198022670) (lf 1777875) (lf 1777875)) (node (lf 140754267586750) (lf 9002947964452679057476) (lf 140754267586750) (lf 140754267586750))) (node (node (lf 252215324504653832) (lf 1080963975791640630) (lf 252215324504653832) (lf 252215324504653832)) (node (lf 136902151184567) (lf 927851479636213832) (lf 136902151184567) (lf 136902151184567)) (node (lf 16443547845) (lf 101166881374256) (lf 16443547845) (lf 16443547845)) (lf 3178821)) (node (node (lf 15369314469) (lf 9150404799263056248856) (lf 15369314469) (lf 15369314469)) (node (lf 35738289143864) (lf 1071986467847127148) (lf 35738289143864) (lf 35738289143864)) (node (lf 131957302050988) (lf 8560118002699601379364) (lf 131957302050988) (lf 131957302050988)) (lf 107213927677976)))) (node (node (node (node (lf 1335431) (lf 878304192522305566) (lf 1335431) (lf 1335431)) (node (lf 57727112241189) (lf 774711505487986718) (lf 57727112241189) (lf 57727112241189)) (node (lf 1613893) (lf 17180983304) (lf 1613893) (lf 1613893)) (node (lf 16040911055) (lf 1153014974235623462) (lf 16040911055) (lf 16040911055))) (node (node (lf 7379454313395251101828) (lf 837769597188259894) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1062946280693858444) (lf 7084369471799921393704) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 61028197556295) (lf 6789149493632830849036) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577880247) (lf 1153052358302613552) (lf 16577880247) (lf 16577880247))) (node (node (lf 936828446616682632) (lf 927825095786348568) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 134152365310100) (lf 1116998268757737518) (lf 134152365310100) (lf 134152365310100)) (node (lf 1810635) (lf 8707745986390446866446) (lf 1810635) (lf 1810635)) (lf 3293449)) (node (node (lf 1269907) (lf 1080977169931173966) (lf 1269907) (lf 1269907)) (node (lf 67624059232307) (lf 14161362986) (lf 67624059232307) (lf 67624059232307)) (node (lf 108807751456828358694338600) (lf 134152767569976) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3211631))) (node (node (node (lf 9463472261) (lf 878301994170105896) (lf 9463472261) (lf 9463472261)) (node (lf 57728185999369) (lf 837756396002197534) (lf 57728185999369) (lf 57728185999369)) (node (lf 15503843527) (lf 1153012773199069192) (lf 15503843527) (lf 15503843527)) (node (lf 508966138500743216) (lf 1071947978161750054) (lf 508966138500743216) (lf 508966138500743216))) (node (node (lf 13624500363) (lf 900827140340645946) (lf 13624500363) (lf 13624500363)) (node (lf 61027123585039) (lf 900812289551695912) (lf 61027123585039) (lf 61027123585039)) (node (lf 5436465225) (lf 936825693676208140) (lf 5436465225) (lf 5436465225)) (node (lf 141303956054201) (lf 8560226100085774745656) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10268876947) (lf 819747500822282280) (lf 10268876947) (lf 10268876947)) (node (lf 135802102669479) (lf 8855337975369133785142) (lf 135802102669479) (lf 135802102669479)) (node (lf 1876163) (lf 11006345252) (lf 1876163) (lf 1876163)) (lf 3309861)) (node (node (lf 1302559) (lf 6862945483724127797272) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 950367285326413872) (lf 1564735) (lf 1564735)) (node (lf 9150666052579048063144) (lf 129755526299716) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 11544060048))) (node (node (node (lf 13355786375) (lf 100067101401142) (lf 13355786375) (lf 13355786375)) (node (lf 8560081976655523119240) (lf 8855274911780210950174) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 114912455598217) (lf 1044909887320457224) (lf 114912455598217) (lf 114912455598217)) (node (lf 141303419117745) (lf 1062942977796046890) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 25840603750411) (lf 1080969471201902627) (lf 25840603750411) (lf 25840603750411)) (node (lf 132504104607913) (lf 1080963977670688822) (lf 132504104607913) (lf 132504104607913)) (node (lf 131955422724240) (lf 666610814203101198) (lf 131955422724240) (lf 131955422724240)) (node (lf 7852630077) (lf 1071971067906097212) (lf 7852630077) (lf 7852630077))) (node (node (lf 12282175639) (lf 102264245534766) (lf 12282175639) (lf 12282175639)) (node (lf 66524279136281) (lf 8855364999165921312826) (lf 66524279136281) (lf 66524279136281)) (node (lf 7315693637) (lf 130853024677926) (lf 7315693637) (lf 7315693637)) (lf 3195187)) (node (node (lf 1351843) (lf 837753097467314200) (lf 1351843) (lf 1351843)) (node (lf 12953575583) (lf 116011630624828) (lf 12953575583) (lf 12953575583)) (node (lf 16846250155) (lf 747687702123823140) (lf 16846250155) (lf 16846250155)) (lf 109962102702152))) (node (node (node (lf 9740205152083657170948) (lf 131952938975299) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1053944578863022218) (lf 819749701456150568) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 15772278987) (lf 101164465455116) (lf 15772278987) (lf 15772278987)) (node (lf 991349) (lf 1071953475719888944) (lf 991349) (lf 991349))) (node (node (lf 711647915559436422) (lf 131948912148547) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 16308986035) (lf 1117024660526923888) (lf 16308986035) (lf 16308986035)) (node (lf 1728711) (lf 8707601871202370748430) (lf 1728711) (lf 1728711)) (node (lf 17249018097) (lf 8707908152260916215888) (lf 17249018097) (lf 17249018097))) (node (node (lf 101715094446217) (lf 102264245682234) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953526441) (lf 9150512912042392404040) (lf 12953526441) (lf 12953526441)) (node (lf 7449944167) (lf 114361021104176) (lf 7449944167) (lf 7449944167)) (lf 3293521)) (node (node (lf 30239724216359) (lf 7600896311467144855576) (lf 30239724216359) (lf 30239724216359)) (node (lf 106115691389105) (lf 7231754255613330292744) (lf 106115691389105) (lf 106115691389105)) (node (lf 62129856929871) (lf 936838887815741476) (lf 62129856929871) (lf 62129856929871)) (lf 837759151089598488))))) (node (node (node (node (node (lf 90117) (lf 107212584878104) (lf 90117) (lf 90117)) (node (lf 100616656707719) (lf 7600923333064909127704) (lf 100616656707719) (lf 100616656707719)) (node (lf 1153027620231119024) (lf 639585917903945736) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 13503521126143666995278) (lf 140748494700580) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 110511187370119) (lf 107214597963822) (lf 110511187370119) (lf 110511187370119)) (node (lf 130303739125925) (lf 927836092513239080) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928820162629) (lf 130851279847436) (lf 59928820162629) (lf 59928820162629)) (node (lf 2023543) (lf 8707746005082144538672) (lf 2023543) (lf 2023543))) (node (node (lf 79724190736521) (lf 1117024659922944112) (lf 79724190736521) (lf 79724190736521)) (node (lf 16443187379) (lf 927841584031383598) (lf 16443187379) (lf 16443187379)) (node (lf 2023575) (lf 792711603769704462) (lf 2023575) (lf 2023575)) (node (lf 3162371) (lf 1153051260938453072) (lf 3162371) (lf 3162371))) (node (node (lf 972878684850667668) (lf 105562780565568) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 16711622809) (lf 950360685572194312) (lf 16711622809) (lf 16711622809)) (node (lf 16040911015) (lf 17181311024) (lf 16040911015) (lf 16040911015)) (lf 3342691))) (node (node (node (lf 7158066364012550996100) (lf 1080953531370700830) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57728185999399) (lf 7600815249972386922526) (lf 57728185999399) (lf 57728185999399)) (node (lf 109964384813188) (lf 7231862342004387381256) (lf 109964384813188) (lf 109964384813188)) (node (lf 62129856946225) (lf 8781442903887011250214) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1006739467) (lf 900827140072210486) (lf 1006739467) (lf 1006739467)) (node (lf 34637904994343) (lf 9150404808059149271080) (lf 34637904994343) (lf 34637904994343)) (node (lf 495439944778039310) (lf 8560081960708442816524) (lf 495439944778039310) (lf 495439944778039310)) (node (lf 66528373276776) (lf 1153035865762168882) (lf 66528373276776) (lf 66528373276776))) (node (node (lf 1204243) (lf 86871082647582) (lf 1204243) (lf 1204243)) (node (lf 34638441930791) (lf 7379535399074901999670) (lf 34638441930791) (lf 34638441930791)) (node (lf 1728667) (lf 17181081620) (lf 1728667) (lf 1728667)) (lf 3162383)) (node (node (lf 12550660251) (lf 711652307095502872) (lf 12550660251) (lf 12550660251)) (node (lf 105015911276715) (lf 950356289538883622) (lf 105015911276715) (lf 105015911276715)) (node (lf 136904835915945) (lf 15570108476) (lf 136904835915945) (lf 136904835915945)) (lf 3187075))) (node (node (node (lf 13221601413) (lf 107213658619944) (lf 13221601413) (lf 13221601413)) (node (lf 128104984289447) (lf 1116979577059917854) (lf 128104984289447) (lf 128104984289447)) (node (lf 44535120437257) (lf 792708305234821128) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507192074417) (lf 8707745999584586399782) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 147339658502154) (lf 1080971125435793466) (lf 147339658502154) (lf 147339658502154)) (node (lf 62126769446953) (lf 1116985074618302504) (lf 62126769446953) (lf 62126769446953)) (node (lf 7583965261) (lf 7231979437793722482700) (lf 7583965261) (lf 7583965261)) (node (lf 9445854497302006923448) (lf 9003074058645175894072) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1220741) (lf 1080956279210246184) (lf 1220741) (lf 1220741)) (node (lf 9076653869361651925158) (lf 7379562422871689527354) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1990891) (lf 129753378816036) (lf 1990891) (lf 1990891)) (lf 3309863)) (node (node (lf 279240221072211982) (lf 9150341748868272947224) (lf 279240221072211982) (lf 279240221072211982)) (node (lf 35738356211743) (lf 950360688390766642) (lf 35738356211743) (lf 35738356211743)) (node (lf 1925227) (lf 134154378182736) (lf 1925227) (lf 1925227)) (lf 100066498052150))) (node (node (node (lf 13356032135) (lf 107214867365946) (lf 13356032135) (lf 13356032135)) (node (lf 10994520702000933650442) (lf 8855301933377975222302) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 128107132035209) (lf 8781695088973470040072) (lf 128107132035209) (lf 128107132035209)) (node (lf 9445818463007429755056) (lf 8707800044979138199594) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 9961448981879698046982) (lf 1116999922857476160) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1080969475564830864) (lf 927843789363068986) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 950340) (lf 9529950222) (lf 950340) (lf 950340)) (node (lf 17249034479) (lf 1099009158747635772) (lf 17249034479) (lf 17249034479))) (node (node (lf 12282159239) (lf 131951059927086) (lf 12282159239) (lf 12282159239)) (node (lf 11511308769138242404392) (lf 8855337980866691924032) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 15906709733) (lf 11408998442) (lf 15906709733) (lf 15906709733)) (lf 3211577)) (node (node (lf 1315106069458231330) (lf 1116976278525034520) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 864796144299327646) (lf 134154579509308) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 7584194661) (lf 792723698397610020) (lf 7584194661) (lf 7584194661)) (lf 131951059927107)))) (node (node (node (node (lf 1106053) (lf 1116999920173121560) (lf 1106053) (lf 1106053)) (node (lf 1035920284480454790) (lf 7600959361861928157208) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1597507) (lf 101164197019656) (lf 1597507) (lf 1597507)) (node (lf 13503521126143398363182) (lf 8781532974780047196196) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 110510650499205) (lf 109955995164718) (lf 110510650499205) (lf 110510650499205)) (node (lf 130304007577741) (lf 837761893560336424) (lf 130304007577741) (lf 130304007577741)) (node (lf 486432745389113412) (lf 738667308729532428) (lf 486432745389113412) (lf 486432745389113412)) (node (lf 7986896951) (lf 8781587024572645507120) (lf 7986896951) (lf 7986896951))) (node (node (lf 114908697059465) (lf 94568201715736) (lf 114908697059465) (lf 114908697059465)) (node (lf 12416491669) (lf 900822184887795758) (lf 12416491669) (lf 12416491669)) (node (lf 16711884953) (lf 882783596854083598) (lf 16711884953) (lf 16711884953)) (node (lf 3260675) (lf 9003074085033454960744) (lf 3260675) (lf 3260675))) (node (node (lf 1269787) (lf 109960827076680) (lf 1269787) (lf 1269787)) (node (lf 9150449853405433495704) (lf 950350790235832332) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 1908841) (lf 17181327410) (lf 1908841) (lf 1908841)) (lf 3309929))) (node (node (node (lf 4630585349) (lf 107213927809064) (lf 4630585349) (lf 4630585349)) (node (lf 57727649128485) (lf 819749700785061918) (lf 57727649128485) (lf 57727649128485)) (node (lf 5302198343) (lf 1153011673687425032) (lf 5302198343) (lf 5302198343)) (node (lf 62129722695761) (lf 7231952430489609371686) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 2885804043) (lf 927848737836482614) (lf 2885804043) (lf 2885804043)) (node (lf 61026184060943) (lf 8855274917277769089064) (lf 61026184060943) (lf 61026184060943)) (node (lf 1071971074416656526) (lf 828739301277106188) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 141303956300009) (lf 936849882932019256) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 12013707411) (lf 900806796556959774) (lf 12013707411) (lf 12013707411)) (node (lf 4353710855362368126998) (lf 7379562420672666271798) (lf 4353710855362368126998) (lf 4353710855362368126998)) (node (lf 1126020867216195738) (lf 882786895388966932) (lf 1126020867216195738) (lf 1126020867216195738)) (lf 3178773)) (node (node (lf 14832279693) (lf 7379409281792660979736) (lf 14832279693) (lf 14832279693)) (node (lf 1126004372998078634) (lf 950367284655325222) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 136904835899593) (lf 2097212) (lf 136904835899593) (lf 136904835899593)) (lf 89620399390744))) (node (node (node (lf 1105927) (lf 1116999921246863400) (lf 1105927) (lf 1105927)) (node (lf 128104984289445) (lf 819741998700740638) (lf 128104984289445) (lf 128104984289445)) (node (lf 360328107062231048) (lf 8560081958509419560968) (lf 360328107062231048) (lf 360328107062231048)) (node (lf 141303419347177) (lf 1153051258119880742) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 11610988683) (lf 900825483422728227) (lf 11610988683) (lf 11610988683)) (node (lf 106114751766697) (lf 105564659515438) (lf 106114751766697) (lf 106114751766697)) (node (lf 114912858284177) (lf 1153029266142167052) (lf 114912858284177) (lf 114912858284177)) (node (lf 2056435) (lf 1062953972912341052) (lf 2056435) (lf 2056435))) (node (node (lf 2080563219) (lf 102266125287482) (lf 2080563219) (lf 2080563219)) (node (lf 9076653868811560468630) (lf 9150449853951027707962) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990819) (lf 96768163708966) (lf 1990819) (lf 1990819)) (lf 3244331)) (node (node (lf 104464276209806) (lf 864785696656195608) (lf 104464276209806) (lf 104464276209806)) (node (lf 34638576082975) (lf 1098994319501459506) (lf 34638576082975) (lf 34638576082975)) (node (lf 7449960491) (lf 17181769832) (lf 7449960491) (lf 7449960491)) (lf 102265521307706))) (node (node (node (lf 22541666164741) (lf 107215270019136) (lf 22541666164741) (lf 22541666164741)) (node (lf 102815948431499) (lf 8855337962174994251806) (lf 102815948431499) (lf 102815948431499)) (node (lf 8560262138234951729288) (lf 1153052355618258952) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577896691) (lf 828759092486406192) (lf 16577896691) (lf 16577896691))) (node (node (lf 87420906365067) (lf 1080973869248479267) (lf 87420906365067) (lf 87420906365067)) (node (lf 11289920815357227327522) (lf 105564659613760) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 581655) (lf 130851414065166) (lf 581655) (lf 581655)) (node (lf 16846282943) (lf 1153049060707205182) (lf 16846282943) (lf 16846282943))) (node (node (lf 31337759285257) (lf 900819990696493110) (lf 31337759285257) (lf 31337759285257)) (node (lf 12416639129) (lf 8855365002464456196160) (lf 12416639129) (lf 12416639129)) (node (lf 16443613413) (lf 134151828045866) (lf 16443613413) (lf 16443613413)) (lf 3277117)) (node (node (lf 95119098552453) (lf 819738700165857304) (lf 95119098552453) (lf 95119098552453)) (node (lf 35738356228145) (lf 140751650029648) (lf 35738356228145) (lf 35738356228145)) (node (lf 132507057823917) (lf 1153018272636338212) (lf 132507057823917) (lf 132507057823917)) (lf 136352529252472)))) (node (node (node (node (lf 1597573) (lf 107212987285534) (lf 1597573) (lf 1597573)) (node (lf 26940786663461) (lf 1116976278525280280) (lf 26940786663461) (lf 26940786663461)) (node (lf 1614019) (lf 129751499767816) (lf 1614019) (lf 1614019)) (node (lf 132507192058063) (lf 8781713118765142343716) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 110512261243017) (lf 131954482479150) (lf 110512261243017) (lf 110512261243017)) (node (lf 8707655931444491223180) (lf 1080956277062221864) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 486432745389064204) (lf 8707601870102859120652) (lf 486432745389064204) (lf 486432745389064204)) (node (lf 16712130791) (lf 8781695110963702595632) (lf 16712130791) (lf 16712130791))) (node (node (lf 114910844559501) (lf 864774701003046936) (lf 114910844559501) (lf 114910844559501)) (node (lf 101167016476820) (lf 105558217064494) (lf 101167016476820) (lf 101167016476820)) (node (lf 1007643) (lf 1098956382189092878) (lf 1007643) (lf 1007643)) (node (lf 3350935) (lf 1153055660864077932) (lf 3350935) (lf 3350935))) (node (node (lf 3959644179) (lf 113259361976396) (lf 3959644179) (lf 3959644179)) (node (lf 34638710399003) (lf 1098994316951322636) (lf 34638710399003) (lf 34638710399003)) (node (lf 66527500509225) (lf 114361557975096) (lf 66527500509225) (lf 66527500509225)) (lf 3244397))) (node (node (node (lf 2483200005) (lf 819747494782369827) (lf 2483200005) (lf 2483200005)) (node (lf 31339370061833) (lf 1080958479173025822) (lf 31339370061833) (lf 31339370061833)) (node (lf 13893181639) (lf 747672308961034248) (lf 13893181639) (lf 13893181639)) (node (lf 508967238281003088) (lf 882796790993616934) (lf 508967238281003088) (lf 508967238281003088))) (node (node (lf 11476770955) (lf 864793393975787578) (lf 11476770955) (lf 11476770955)) (node (lf 34637770743823) (lf 7600923341861002149928) (lf 34637770743823) (lf 34637770743823)) (node (lf 44535523156041) (lf 1153022669072302092) (lf 44535523156041) (lf 44535523156041)) (node (lf 141303956283577) (lf 7674728341350577111096) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1677893651) (lf 1116979578671136798) (lf 1677893651) (lf 1677893651)) (node (lf 105015777091751) (lf 9150449851752004452406) (lf 105015777091751) (lf 105015777091751)) (node (lf 1892581) (lf 91270471270436) (lf 1892581) (lf 1892581)) (lf 3195173)) (node (node (lf 14765211788) (lf 774711505085333528) (lf 14765211788) (lf 14765211788)) (node (lf 9224227823600260169882) (lf 950357389721616432) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 132506789159081) (lf 134153170223166) (lf 132506789159081) (lf 132506789159081)) (lf 86871082819614))) (node (node (node (lf 9597689991) (lf 13087637550) (lf 9597689991) (lf 9597689991)) (node (lf 128105521160329) (lf 7379535385880762466334) (lf 128105521160329) (lf 128105521160329)) (node (lf 128107132035271) (lf 1153022668803866632) (lf 128107132035271) (lf 128107132035271)) (node (lf 141303419314385) (lf 828755793951522858) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 11610988677) (lf 105558217064483) (lf 11610988677) (lf 11610988677)) (node (lf 132504104607917) (lf 900819992575541302) (lf 132504104607917) (lf 132504104607917)) (node (lf 114912791167120) (lf 1153051256375050252) (lf 114912791167120) (lf 114912791167120)) (node (lf 16846250171) (lf 140750642249788) (lf 16846250171) (lf 16846250171))) (node (node (lf 10268893331) (lf 131952939237488) (lf 10268893331) (lf 10268893331)) (node (lf 66524816023607) (lf 9150485882748046737466) (lf 66524816023607) (lf 66524816023607)) (node (lf 7315726437) (lf 114360350015526) (lf 7315726437) (lf 7315726437)) (lf 3211569)) (node (node (lf 319523) (lf 1080958478770372632) (lf 319523) (lf 319523)) (node (lf 12953575611) (lf 1062965522885083192) (lf 12953575611) (lf 12953575611)) (node (lf 15906726091) (lf 17181868148) (lf 15906726091) (lf 15906726091)) (lf 105564056191040))) (node (node (node (lf 9740205152082650513412) (lf 13087637580) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1053944578930204834) (lf 9150512888952648220702) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 5302231115) (lf 639588116927201292) (lf 5302231115) (lf 5302231115)) (node (lf 2007157) (lf 882802288551755824) (lf 2007157) (lf 2007157))) (node (node (lf 113810124972175) (lf 1117002666804314179) (lf 113810124972175) (lf 113810124972175)) (node (lf 12282388627) (lf 1080973873275338824) (lf 12282388627) (lf 12282388627)) (node (lf 1777863) (lf 738668408241160206) (lf 1777863) (lf 1777863)) (node (lf 140754267521214) (lf 1153035866970128452) (lf 140754267521214) (lf 140754267521214))) (node (node (lf 30788003479560) (lf 1116992772810670134) (lf 30788003479560) (lf 30788003479560)) (node (lf 101717107875993) (lf 1080973869248512072) (lf 101717107875993) (lf 101717107875993)) (node (lf 16443547813) (lf 11811651632) (lf 16443547813) (lf 16443547813)) (lf 3227973)) (node (node (lf 15369347237) (lf 7084387477402337886232) (lf 15369347237) (lf 15369347237)) (node (lf 35738289143856) (lf 1099008065611399276) (lf 35738289143856) (lf 35738289143856)) (node (lf 130307833233580) (lf 1153022670682914852) (lf 130307833233580) (lf 130307833233580)) (lf 107212584632344)))) (node (node (node (node (lf 1597575) (lf 878307491057238046) (lf 1597575) (lf 1597575)) (node (lf 31339370061863) (lf 756691601904173086) (lf 31339370061863) (lf 31339370061863)) (node (lf 5167980613) (lf 6125057697579801018376) (lf 5167980613) (lf 5167980613)) (node (lf 1080995317913796814) (lf 6789194543922755797030) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 7379454317793297612932) (lf 878304194132918326) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 26941189349415) (lf 7379517376979811090472) (lf 26941189349415) (lf 26941189349415)) (node (lf 61028197556239) (lf 747674507984289804) (lf 61028197556239) (lf 61028197556239)) (node (lf 2023655) (lf 1062947375842558002) (lf 2023655) (lf 2023655))) (node (node (lf 7674638247921714299016) (lf 1080947483117223960) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 134152767963284) (lf 927851479636181038) (lf 134152767963284) (lf 134152767963284)) (node (lf 2056413) (lf 8781713106670514438158) (lf 2056413) (lf 2056413)) (lf 3178765)) (node (node (lf 1269899) (lf 1117005966950203470) (lf 1269899) (lf 1269899)) (node (lf 33539064422427) (lf 14161477688) (lf 33539064422427) (lf 33539064422427)) (node (lf 136905372803303) (lf 17181376568) (lf 136905372803303) (lf 136905372803303)) (lf 3244399))) (node (node (node (lf 10000343173) (lf 837761900606865448) (lf 10000343173) (lf 10000343173)) (node (lf 97318121824421) (lf 864777994169073694) (lf 97318121824421) (lf 97318121824421)) (node (lf 13893165191) (lf 6494019600652427411464) (lf 13893165191) (lf 13893165191)) (node (lf 141303419363565) (lf 1098969576328626214) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 7453250302387237781643) (lf 107214866579514) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1450033) (lf 7600959370658021179432) (lf 1450033) (lf 1450033)) (node (lf 62127843434569) (lf 1044912086343712780) (lf 62127843434569) (lf 62127843434569)) (node (lf 9445854497302812360920) (lf 8707800052675719594040) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10268876947) (lf 837761899331797032) (lf 10268876947) (lf 10268876947)) (node (lf 105015642841255) (lf 9150485880549023481910) (lf 105015642841255) (lf 105015642841255)) (node (lf 1876131) (lf 104464611000356) (lf 1876131) (lf 1876131)) (lf 3326245)) (node (node (lf 17044175241230) (lf 7084306412609045069848) (lf 17044175241230) (lf 17044175241230)) (node (lf 35738356244535) (lf 950373882396278832) (lf 35738356244535) (lf 35738356244535)) (node (lf 8855486620552901755048) (lf 17181474884) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 13087637648))) (node (node (node (lf 10134610055) (lf 107214598930486) (lf 10134610055) (lf 10134610055)) (node (lf 8560118005452542083208) (lf 9150422816960100646942) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 119310502109321) (lf 1071931485487333384) (lf 119310502109321) (lf 119310502109321)) (node (lf 9445818464107210014928) (lf 1071950177185005610) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 43432789794827) (lf 1080969471201927232) (lf 43432789794827) (lf 43432789794827)) (node (lf 132503030800529) (lf 1116992774689718326) (lf 132503030800529) (lf 132503030800529)) (node (lf 1728707) (lf 90169483231246) (lf 1728707) (lf 1728707)) (node (lf 8188231788) (lf 140751447654460) (lf 8188231788) (lf 8188231788))) (node (node (lf 10671546515) (lf 105562780467246) (lf 10671546515) (lf 10671546515)) (node (lf 35737953443865) (lf 9150512904345811009594) (lf 35737953443865) (lf 35737953443865)) (node (lf 7315693605) (lf 17181229094) (lf 7315693605) (lf 7315693605)) (lf 3227955)) (node (node (lf 1368227) (lf 864774695634190360) (lf 1368227) (lf 1368227)) (node (lf 105015911309471) (lf 116012436029500) (lf 105015911309471) (lf 105015911309471)) (node (lf 15772246187) (lf 8560036937906308562980) (lf 15772246187) (lf 15772246187)) (lf 9664299075))) (node (node (node (lf 84122371432583) (lf 131954482970736) (lf 84122371432583) (lf 84122371432583)) (node (lf 97318390292645) (lf 837764099965665320) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893197963) (lf 9395732492) (lf 13893197963) (lf 13893197963)) (node (lf 958565) (lf 140749300006960) (lf 958565) (lf 958565))) (node (node (lf 927820697673220230) (lf 131954482479180) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 102816619585683) (lf 837769590141796398) (lf 102816619585683) (lf 102816619585683)) (node (lf 2023635) (lf 8781388847497343172622) (lf 2023635) (lf 2023635)) (node (lf 17249018049) (lf 8781695128555888640080) (lf 17249018049) (lf 17249018049))) (node (node (lf 119307280490633) (lf 927843787484020794) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953526425) (lf 9150666034429723279432) (lf 12953526425) (lf 12953526425)) (node (lf 7047274535) (lf 127555160834096) (lf 7047274535) (lf 7047274535)) (lf 3318163)) (node (node (lf 56628540203047) (lf 8855274908481676066840) (lf 56628540203047) (lf 56628540203047)) (node (lf 141300197744825) (lf 8707493781512778776584) (lf 141300197744825) (lf 141300197744825)) (node (lf 62129856929839) (lf 1044925280483246116) (lf 62129856929839) (lf 62129856929839)) (lf 878304192119652376))))) (node (node (node (node (node (lf 90119) (lf 927848735823216664) (lf 90119) (lf 90119)) (node (lf 127005875314855) (lf 8855301930079440338968) (lf 127005875314855) (lf 127005875314855)) (node (lf 140750441922744) (lf 91268592222216) (lf 140750441922744) (lf 140750441922744)) (node (lf 13503521126143666995246) (lf 1153025969217847332) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 110512261111943) (lf 107214866432046) (lf 110512261111943) (lf 110512261111943)) (node (lf 130303739125901) (lf 1080958479844114472) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535388872717) (lf 17181016076) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121147507) (lf 1153029268558086192) (lf 8121147507) (lf 8121147507))) (node (node (lf 97316511015053) (lf 1117024662070427760) (lf 97316511015053) (lf 97316511015053)) (node (lf 12013838485) (lf 1080963973643681838) (lf 12013838485) (lf 12013838485)) (node (lf 1108004269683425430) (lf 7010555459613533536270) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3195139) (lf 1153052360450097232) (lf 3195139) (lf 3195139))) (node (node (lf 7969822186296669536392) (lf 927847086018904128) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 136902151184553) (lf 116007604027400) (lf 136902151184553) (lf 136902151184553)) (node (lf 16577781927) (lf 11945869362) (lf 16577781927) (lf 16577781927)) (lf 3178857))) (node (node (node (lf 872488965) (lf 1080971123556745246) (lf 872488965) (lf 872488965)) (node (lf 57727112241161) (lf 8855193846986918133790) (lf 57727112241161) (lf 57727112241161)) (node (lf 1026930679425286276) (lf 8560027915313891016712) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129856913489) (lf 1153018272770555942) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1812045835) (lf 100060658843683) (lf 1812045835) (lf 1812045835)) (node (lf 26941189316623) (lf 7084387486198430908456) (lf 26941189316623) (lf 26941189316623)) (node (lf 131405666967695) (lf 8707655913298387664908) (lf 131405666967695) (lf 131405666967695)) (node (lf 66528373276728) (lf 1153051258925187122) (lf 66528373276728) (lf 66528373276728))) (node (node (lf 225194276496244755) (lf 819742003264143390) (lf 225194276496244755) (lf 225194276496244755)) (node (lf 34638307680295) (lf 837769591349788726) (lf 34638307680295) (lf 34638307680295)) (node (lf 2056395) (lf 738671706776043540) (lf 2056395) (lf 2056395)) (lf 3244303)) (node (node (lf 12550627475) (lf 6715326495137909162008) (lf 12550627475) (lf 12550627475)) (node (lf 105015911211163) (lf 950357389050527782) (lf 105015911211163) (lf 105015911211163)) (node (lf 136905372803301) (lf 15838576700) (lf 136905372803301) (lf 136905372803301)) (lf 3219847))) (node (node (node (lf 11074183301) (lf 927848736896958504) (lf 11074183301) (lf 11074183301)) (node (lf 101716168335497) (lf 6863008537417445982238) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729259970569) (lf 7010555456314998652936) (lf 57729259970569) (lf 57729259970569)) (node (lf 141303419363537) (lf 8560226090190170095654) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 147339658502148) (lf 1116994973108994106) (lf 147339658502148) (lf 147339658502148)) (node (lf 1369129474381430824) (lf 9150666016837537234984) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 7583965257) (lf 1153025967607234572) (lf 7583965257) (lf 7583965257)) (node (lf 9445854496202495295672) (lf 1153051259327840312) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1237015) (lf 1116985076229275688) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925142) (lf 864793388137316410) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1925315) (lf 130852890460196) (lf 1925315) (lf 1925315)) (lf 3326247)) (node (node (lf 105014031999119) (lf 94568200912920) (lf 105014031999119) (lf 105014031999119)) (node (lf 35738356146207) (lf 1044951123972915250) (lf 35738356146207) (lf 35738356146207)) (node (lf 7449976939) (lf 17181573200) (lf 7449976939) (lf 7449976939)) (lf 100065222352950))) (node (node (node (lf 7305658333200028598407) (lf 105564659515427) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10994736881380318601250) (lf 9150449838557864919070) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 8560262142083443769540) (lf 1153049057083326472) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1990771) (lf 1153035865225297962) (lf 1990771) (lf 1990771))) (node (node (lf 9961593105863866925062) (lf 109964249628744) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1466419) (lf 1080966176693944378) (lf 1466419) (lf 1466419)) (node (lf 557076) (lf 104463134605326) (lf 557076) (lf 557076)) (node (lf 17249001711) (lf 140753461166140) (lf 17249001711) (lf 17249001711))) (node (node (lf 6715326495144419672198) (lf 136349106503726) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11511308765289750265880) (lf 9150485886046581620800) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 16443580645) (lf 104465013653546) (lf 16443580645) (lf 16443580645)) (lf 3277113)) (node (node (lf 10773348921001831055364) (lf 6863008534118911098904) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1581121) (lf 17181597756) (lf 1581121) (lf 1581121)) (node (lf 7584194637) (lf 7231916400593078714404) (lf 7584194637) (lf 7584194637)) (lf 131954482741360)))) (node (node (node (node (lf 1138821) (lf 878294296917508126) (lf 1138821) (lf 1138821)) (node (lf 8486322021408760414342) (lf 8855337958876459368472) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 565315) (lf 9127297032) (lf 565315) (lf 565315)) (node (lf 16175194347) (lf 8707800041680603316260) (lf 16175194347) (lf 16175194347))) (node (node (lf 92919001391241) (lf 109964249595950) (lf 92919001391241) (lf 92919001391241)) (node (lf 130303739076749) (lf 864783491727212584) (lf 130303739076749) (lf 130303739076749)) (node (lf 360330306353922060) (lf 7010501415318493364236) (lf 360330306353922060) (lf 360330306353922060)) (node (lf 7986798647) (lf 9002947953457562779696) (lf 7986798647) (lf 7986798647))) (node (node (lf 114910844559503) (lf 83572547764248) (lf 114910844559503) (lf 114910844559503)) (node (lf 16443187365) (lf 1080966172666970158) (lf 16443187365) (lf 16443187365)) (node (lf 136354006106264) (lf 936826793187835918) (lf 136354006106264) (lf 136354006106264)) (node (lf 3285391) (lf 1153051262549065832) (lf 3285391) (lf 3285391))) (node (node (lf 2080595987) (lf 927851484065415240) (lf 2080595987) (lf 2080595987)) (node (lf 1531963) (lf 950356287794053132) (lf 1531963) (lf 1531963)) (node (lf 66528037642313) (lf 12348522552) (lf 66528037642313) (lf 66528037642313)) (lf 3342697))) (node (node (node (lf 1409392645) (lf 92369915854888) (lf 1409392645) (lf 1409392645)) (node (lf 31338833158153) (lf 837764099294576670) (lf 31338833158153) (lf 31338833158153)) (node (lf 6912860231) (lf 6272640657369000624136) (lf 6912860231) (lf 6912860231)) (node (lf 62129722695729) (lf 8560118003799113007142) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5033287691) (lf 1080963977066709046) (lf 5033287691) (lf 5033287691)) (node (lf 34637770743847) (lf 9150422822457658785832) (lf 34637770743847) (lf 34637770743847)) (node (lf 1071971074416623758) (lf 7231952416195958210572) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 141303956299961) (lf 1044936275599523896) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 12013723795) (lf 86871082893342) (lf 12013723795) (lf 12013723795)) (node (lf 4353710855362368028694) (lf 864791189114060854) (lf 4353710855362368028694) (lf 4353710855362368028694)) (node (lf 876647) (lf 1071938082557100052) (lf 876647) (lf 876647)) (lf 3277077)) (node (node (lf 10335977612) (lf 711652309108768792) (lf 10335977612) (lf 10335977612)) (node (lf 1126004372998078618) (lf 950373881725190182) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 136904835899561) (lf 114361960628286) (lf 136904835899561) (lf 136904835899561)) (lf 83572547936280))) (node (node (node (lf 1006706695) (lf 11543101475) (lf 1006706695) (lf 1006706695)) (node (lf 128104447385737) (lf 8855256897381701435422) (lf 128104447385737) (lf 128104447385737)) (node (lf 468418346611163144) (lf 1153018270757289992) (lf 468418346611163144) (lf 468418346611163144)) (node (lf 132507057856721) (lf 792726996932493354) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 9731940485) (lf 900825489529700416) (lf 9731940485) (lf 9731940485)) (node (lf 97318390276241) (lf 136350985551918) (lf 97318390276241) (lf 97318390276241)) (node (lf 132505178595473) (lf 1153035863212032012) (lf 132505178595473) (lf 132505178595473)) (node (lf 2056427) (lf 1071961172301299772) (lf 2056427) (lf 2056427))) (node (node (lf 3691175955) (lf 105564660170816) (lf 3691175955) (lf 3691175955)) (node (lf 1515577) (lf 900822185156345914) (lf 1515577) (lf 1515577)) (node (lf 1597603) (lf 101166210285606) (lf 1597603) (lf 1597603)) (lf 3260715)) (node (node (lf 104464276177038) (lf 900814493675225112) (lf 104464276177038) (lf 104464276177038)) (node (lf 34638307647519) (lf 116010825252920) (lf 34638307647519) (lf 34638307647519)) (node (lf 4501501009324950503466) (lf 130857722298476) (lf 4501501009324950503466) (lf 4501501009324950503466)) (lf 102264245608506))) (node (node (node (lf 40133852209157) (lf 109962706837576) (lf 40133852209157) (lf 40133852209157)) (node (lf 129205167038635) (lf 9150485867354883948574) (lf 129205167038635) (lf 129205167038635)) (node (lf 8560262142083443769480) (lf 78074720927756) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16443662515) (lf 8560118009296671146032) (lf 16443662515) (lf 16443662515))) (node (node (lf 113809185431691) (lf 1080973869248479299) (lf 113809185431691) (lf 113809185431691)) (node (lf 11289920813158002606098) (lf 927847087897952320) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 974871) (lf 17181032462) (lf 974871) (lf 974871)) (node (lf 16577847487) (lf 1153052359242137662) (lf 16577847487) (lf 16577847487))) (node (node (lf 13745371906056) (lf 100065222426678) (lf 13745371906056) (lf 13745371906056)) (node (lf 16711622839) (lf 9150512907644345892928) (lf 16711622839) (lf 16711622839)) (node (lf 15906676933) (lf 17181261866) (lf 15906676933) (lf 15906676933)) (lf 3309885)) (node (node (lf 125905692598437) (lf 7600878297068635340824) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738222010417) (lf 1062977069569114216) (lf 35738222010417) (lf 35738222010417)) (node (lf 131957302051044) (lf 828752495416639524) (lf 131957302051044) (lf 131957302051044)) (lf 878288798956634136)))) (node (node (node (node (lf 1138823) (lf 819744752982736926) (lf 1138823) (lf 1138823)) (node (lf 31338833174565) (lf 9150512885654113337368) (lf 31338833174565) (lf 31338833174565)) (node (lf 1630403) (lf 130851011411976) (lf 1630403) (lf 1630403)) (node (lf 16175194319) (lf 1153051257985663012) (lf 16175194319) (lf 16175194319))) (node (node (lf 6198790635083801870468) (lf 136347495456814) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1062946280693907596) (lf 1116985074618056744) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1695823) (lf 8781388846397831544844) (lf 1695823) (lf 1695823)) (node (lf 16712130743) (lf 8781713125362212110384) (lf 16712130743) (lf 16712130743))) (node (node (lf 114910844559497) (lf 900803498022076440) (lf 114910844559497) (lf 114910844559497)) (node (lf 134152768077988) (lf 927847081589604398) (lf 134152768077988) (lf 134152768077988)) (node (lf 8187887642) (lf 140747018305550) (lf 8187887642) (lf 8187887642)) (node (lf 3178761) (lf 1153055660998295662) (lf 3178761) (lf 3178761))) (node (node (lf 3959644171) (lf 131951059927116) (lf 3959644171) (lf 3959644171)) (node (lf 33539064487979) (lf 950357387439915022) (lf 33539064487979) (lf 33539064487979)) (node (lf 108807751488355205487820840) (lf 127555697705016) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3309933))) (node (node (node (lf 4630683653) (lf 819747502097350696) (lf 4630683653) (lf 4630683653)) (node (lf 57728186064937) (lf 1116987276192055326) (lf 57728186064937) (lf 57728186064937)) (node (lf 15503794375) (lf 7010510420318724866056) (lf 15503794375) (lf 15503794375)) (node (lf 508967238280806448) (lf 936839987327369254) (lf 508967238280806448) (lf 508967238280806448))) (node (node (lf 11476787339) (lf 878307492936286266) (lf 11476787339) (lf 11476787339)) (node (lf 61026049810447) (lf 8855301938875533361192) (lf 61026049810447) (lf 61026049810447)) (node (lf 5436465229) (lf 855760899175579660) (lf 5436465229) (lf 5436465229)) (node (lf 141303956185305) (lf 8707746009480191049784) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1677893637) (lf 94569275457576) (lf 1677893637) (lf 1677893637)) (node (lf 135802505339063) (lf 900819986133090358) (lf 135802505339063) (lf 135802505339063)) (node (lf 1925349) (lf 96768029491236) (lf 1925349) (lf 1925349)) (lf 3227941)) (node (node (lf 120956615032972) (lf 756688303369289752) (lf 120956615032972) (lf 120956615032972)) (node (lf 4362575931) (lf 950360688256548912) (lf 4362575931) (lf 4362575931)) (node (lf 136904835670185) (lf 17181425726) (lf 136904835670185) (lf 136904835670185)) (lf 107212988088350))) (node (node (node (lf 10134560903) (lf 100067101294627) (lf 10134560903) (lf 10134560903)) (node (lf 6789194545579406164104) (lf 837756397210255390) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 114912455614601) (lf 882780298319200264) (lf 114912455614601) (lf 114912455614601)) (node (lf 141303419314353) (lf 936842186350624810) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 774698310208405636) (lf 107215269232704) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 132503030833297) (lf 100067101474870) (lf 132503030833297) (lf 132503030833297)) (node (lf 131955422773392) (lf 1153052355886694412) (lf 131955422773392) (lf 131955422773392)) (node (lf 8255348845) (lf 1044949469739221052) (lf 8255348845) (lf 8255348845))) (node (node (lf 10671562903) (lf 136350985748600) (lf 10671562903) (lf 10671562903)) (node (lf 31339772715033) (lf 1080966172667117626) (lf 31339772715033) (lf 31339772715033)) (node (lf 7047258181) (lf 127554489745446) (lf 7047258181) (lf 7047258181)) (lf 3244337)) (node (node (lf 352291) (lf 1116987275789402136) (lf 352291) (lf 352291)) (node (lf 106115691372703) (lf 1071972722139840568) (lf 106115691372703) (lf 106115691372703)) (node (lf 15906726059) (lf 6494001601647080685604) (lf 15906726059) (lf 15906726059)) (lf 105562780491840))) (node (node (node (lf 79791760605869319544422404) (lf 113262785298510) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1053936882281627786) (lf 9150666011339979096094) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 7181279307) (lf 90169349013516) (lf 7181279307) (lf 7181279307)) (node (lf 8121131123) (lf 936845484885508144) (lf 8121131123) (lf 8121131123))) (node (node (lf 113810124955787) (lf 1117002671837872200) (lf 113810124955787) (lf 113810124955787)) (node (lf 16308953267) (lf 1117002670294368328) (lf 16308953267) (lf 16308953267)) (node (lf 2023641) (lf 7010501416418004992014) (lf 2023641) (lf 2023641)) (node (lf 140753999085758) (lf 1153051260133146692) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 30788003463176) (lf 864793392700719162) (lf 30788003463176) (lf 30788003463176)) (node (lf 136901614297257) (lf 1117002666804346952) (lf 136901614297257) (lf 136901614297257)) (node (lf 15369543845) (lf 104465416306736) (lf 15369543845) (lf 15369543845)) (lf 3293509)) (node (node (lf 8412490009117514285188) (lf 7379535382582227583000) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 35738289111088) (lf 6051162634893771505672) (lf 35738289111088) (lf 35738289111088)) (node (lf 131957302001836) (lf 855774093315112996) (lf 131957302001836) (lf 131957302001836)) (lf 819744752580083736)))) (node (node (node (node (lf 1204363) (lf 900827138461597726) (lf 1204363) (lf 1204363)) (node (lf 26940786663433) (lf 6715371534432717832222) (lf 26940786663433) (lf 26940786663433)) (node (lf 5167947781) (lf 6493992579054663139336) (lf 5167947781) (lf 5167947781)) (node (lf 1974385) (lf 792724797909237798) (lf 1974385) (lf 1974385))) (node (node (lf 7379454317793767399558) (lf 864791194952532022) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 34637904994347) (lf 819747496258879528) (lf 34637904994347) (lf 34637904994347)) (node (lf 495439944778072134) (lf 8707610877302113878028) (lf 495439944778072134) (lf 495439944778072134)) (node (lf 2023607) (lf 8707718984583891894322) (lf 2023607) (lf 2023607))) (node (node (lf 936845489248256140) (lf 1116976280136253464) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1499191) (lf 1080973869248479278) (lf 1499191) (lf 1499191)) (node (lf 1810587) (lf 9932603412) (lf 1810587) (lf 1810587)) (lf 3195149)) (node (node (lf 1532059) (lf 1117024658647875696) (lf 1532059) (lf 1532059)) (node (lf 34638576115755) (lf 1728572) (lf 34638576115755) (lf 34638576115755)) (node (lf 132506789404873) (lf 12751192124) (lf 132506789404873) (lf 132506789404873)) (lf 3285391))) (node (node (node (lf 11074084997) (lf 878304193193394216) (lf 11074084997) (lf 11074084997)) (node (lf 92919941079177) (lf 900806791724908574) (lf 92919941079177) (lf 92919941079177)) (node (lf 15503777927) (lf 765686707470549000) (lf 15503777927) (lf 15503777927)) (node (lf 132507192107217) (lf 140748628918310) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1155085) (lf 927848738104918074) (lf 1155085) (lf 1155085)) (node (lf 35737416622121) (lf 8855337967672552390696) (lf 35737416622121) (lf 35737416622121)) (node (lf 7583965263) (lf 1062926485121630220) (lf 7583965263) (lf 7583965263)) (node (lf 9445854497302812360888) (lf 9002947957855609290808) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1220755) (lf 864783497096069160) (lf 1220755) (lf 1220755)) (node (lf 100617327796375) (lf 927841584031563830) (lf 100617327796375) (lf 100617327796375)) (node (lf 1925351) (lf 107763145932836) (lf 1925351) (lf 1925351)) (lf 3162407)) (node (node (lf 34086941048854) (lf 7379454317788934766616) (lf 34086941048854) (lf 34086941048854)) (node (lf 35738356244527) (lf 1062965522348212272) (lf 35738356244527) (lf 35738356244527)) (node (lf 9150634525732254580904) (lf 127557308317776) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 9664225326))) (node (node (node (lf 11208351879) (lf 102266124582947) (lf 11208351879) (lf 11208351879)) (node (lf 8560118009301034123400) (lf 7379562407478526738462) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128106595131529) (lf 140746615652360) (lf 128106595131529) (lf 128106595131529)) (node (lf 9445818464107210014896) (lf 140748897353770) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 25840603750407) (lf 1080971125838446656) (lf 25840603750407) (lf 25840603750407)) (node (lf 132504104607889) (lf 864793394579767354) (lf 132504104607889) (lf 132504104607889)) (node (lf 1990867) (lf 91268994875406) (lf 1990867) (lf 1990867)) (node (lf 8188231740) (lf 1071984262045827132) (lf 8188231740) (lf 8188231740))) (node (node (lf 12282159251) (lf 109960827043886) (lf 12282159251) (lf 12282159251)) (node (lf 66524816023593) (lf 9150666026733141884986) (lf 66524816023593) (lf 66524816023593)) (node (lf 7852564549) (lf 96768432144426) (lf 7852564549) (lf 7852564549)) (lf 3277107)) (node (node (lf 1400995) (lf 900803493190025240) (lf 1400995) (lf 1400995)) (node (lf 12819325111) (lf 127557509644348) (lf 12819325111) (lf 12819325111)) (node (lf 9224444023324234301610) (lf 1153012775078117412) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 13087408204))) (node (node (node (lf 92918464454791) (lf 136350985904248) (lf 92918464454791) (lf 92918464454791)) (node (lf 97318390292621) (lf 864785697729937448) (lf 97318390292621) (lf 97318390292621)) (node (lf 1053955576127045770) (lf 104463000387596) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16712114419) (lf 1153025970023153712) (lf 16712114419) (lf 16712114419))) (node (node (lf 927828394321764490) (lf 136352529055820) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 8929061901273685835922) (lf 864791188308672558) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1728663) (lf 1153011674090078222) (lf 1728663) (lf 1728663)) (node (lf 17248952513) (lf 1153049061915164752) (lf 17248952513) (lf 17248952513))) (node (node (lf 119309428007061) (lf 1080966174814896186) (lf 119309428007061) (lf 119309428007061)) (node (lf 16711688377) (lf 1080977167783411788) (lf 16711688377) (lf 16711688377)) (node (lf 7449927719) (lf 129754184122416) (lf 7449927719) (lf 7449927719)) (lf 3162467)) (node (node (lf 88859811084653856798556166) (lf 9150422813661565763608) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 141300197744817) (lf 1152998479547695112) (lf 141300197744817) (lf 141300197744817)) (node (lf 62129856897071) (lf 1062939679261163556) (lf 62129856897071) (lf 62129856897071)) (lf 878307490654584856))))) (node (node (node (node (node (lf 155659) (lf 1080953530968047640) (lf 155659) (lf 155659)) (node (lf 819747502366670982) (lf 9150449835259330035736) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 140750441922736) (lf 93467615510536) (lf 140750441922736) (lf 140750441922736)) (node (lf 110620845065368920025317422) (lf 7674728330355460833316) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 84122371432581) (lf 107215269134382) (lf 84122371432581) (lf 84122371432581)) (node (lf 97318390243469) (lf 1116987276863143976) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928820162573) (lf 6125057699778824273932) (lf 59928820162573) (lf 59928820162573)) (node (lf 8121147495) (lf 8560226095687728234544) (lf 8121147495) (lf 8121147495))) (node (node (lf 114908697059469) (lf 711652313672171544) (lf 114908697059469) (lf 114908697059469)) (node (lf 16443138213) (lf 1116992771199516718) (lf 16443138213) (lf 16443138213)) (node (lf 16711885001) (lf 7231916388498450808846) (lf 16711885001) (lf 16711885001)) (node (lf 3227907) (lf 1153055658985029712) (lf 3227907) (lf 3227907))) (node (node (lf 972878684850667656) (lf 1080969473349779520) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 136902151184537) (lf 1062965519663857672) (lf 136902151184537) (lf 136902151184537)) (node (lf 15503777959) (lf 104465550524466) (lf 15503777959) (lf 15503777959)) (lf 3211625))) (node (node (node (lf 1409359877) (lf 1116999920575774750) (lf 1409359877) (lf 1409359877)) (node (lf 31339370061861) (lf 9150341752166807830558) (lf 31339370061861) (lf 31339370061861)) (node (lf 125357547602052) (lf 8707601867903835865096) (lf 125357547602052) (lf 125357547602052)) (node (lf 62129856913457) (lf 828753594928267302) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 2885787659) (lf 100060658950198) (lf 2885787659) (lf 2885787659)) (node (lf 61026184060967) (lf 7379535391378320605224) (lf 61026184060967) (lf 61026184060967)) (node (lf 1071971074416656582) (lf 8781442889593360089100) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 66528373178424) (lf 855785088431390776) (lf 66528373178424) (lf 66528373178424))) (node (node (lf 10134659219) (lf 837756401773658142) (lf 10134659219) (lf 10134659219)) (node (lf 2287648496959042666518) (lf 8855274924974350483510) (lf 2287648496959042666518) (lf 2287648496959042666518)) (node (lf 1663131) (lf 747678906030800916) (lf 1663131) (lf 1663131)) (lf 3293455)) (node (node (lf 12550627467) (lf 6862900447727854010392) (lf 12550627467) (lf 12550627467)) (node (lf 138001260109995) (lf 950360687585460262) (lf 138001260109995) (lf 138001260109995)) (node (lf 132506789388489) (lf 15972810812) (lf 132506789388489) (lf 132506789388489)) (lf 10939924547))) (node (node (node (lf 13221666949) (lf 1080971124227833896) (lf 13221666949) (lf 13221666949)) (node (lf 128105521160359) (lf 7084369466302363254814) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729796874249) (lf 7231916385199915925512) (lf 57729796874249) (lf 57729796874249)) (node (lf 141303419363505) (lf 1153035864956862502) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 9731940491) (lf 1116994970222878778) (lf 9731940491) (lf 9731940491)) (node (lf 1369155862660497448) (lf 100067101294638) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 12396716465226540220488) (lf 8707745985290935238668) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 2056315) (lf 1153052358839484472) (lf 2056315) (lf 2056315))) (node (node (lf 2080579607) (lf 11543904302) (lf 2080579607) (lf 2080579607)) (node (lf 9076626847213796245654) (lf 7600923351756606799930) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1925283) (lf 17181212708) (lf 1925283) (lf 1925283)) (lf 3162411)) (node (node (lf 87421510402190) (lf 819749700382408728) (lf 87421510402190) (lf 87421510402190)) (node (lf 34638576148527) (lf 1062965522482430002) (lf 34638576148527) (lf 34638576148527)) (node (lf 7315742795) (lf 129757942218856) (lf 7315742795) (lf 7315742795)) (lf 107214598701110))) (node (node (node (lf 1122313) (lf 105564660326464) (lf 1122313) (lf 1122313)) (node (lf 10994736874783047434250) (lf 900806791993557022) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7969930299079227113608) (lf 8781713103371979554824) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7852679219) (lf 1153049059365027882) (lf 7852679219) (lf 7852679219))) (node (node (lf 9961593105864873598986) (lf 927851485340483656) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 32439284424723) (lf 1116994973712973882) (lf 32439284424723) (lf 32439284424723)) (node (lf 950292) (lf 107761669537806) (lf 950292) (lf 950292)) (node (lf 17249001663) (lf 1153029269497610302) (lf 17249001663) (lf 17249001663))) (node (node (lf 1253401) (lf 837769595913191478) (lf 1253401) (lf 1253401)) (node (lf 12953526455) (lf 1080969471202000960) (lf 12953526455) (lf 12953526455)) (node (lf 15638241477) (lf 114360618450986) (lf 15638241477) (lf 15638241477)) (lf 3178813)) (node (node (lf 1315106069256880132) (lf 7084369463003828371480) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 35738356260921) (lf 140751649882174) (lf 35738356260921) (lf 35738356260921)) (node (lf 13429734148749317144652) (lf 8560081973902582349860) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 136349106503715)))) (node (node (node (node (lf 1204357) (lf 94568940027934) (lf 1204357) (lf 1204357)) (node (lf 1035927981061849222) (lf 9150485864056349065240) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 581699) (lf 104462731952136) (lf 581699) (lf 581699)) (node (lf 132507192090831) (lf 8781587017975575740452) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 110511187435657) (lf 13086851118) (lf 110511187435657) (lf 110511187435657)) (node (lf 792728653582860428) (lf 900812289283047464) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 486432745389113356) (lf 7231862344203410636812) (lf 486432745389113356) (lf 486432745389113356)) (node (lf 16712130803) (lf 1153035865627951152) (lf 16712130803) (lf 16712130803))) (node (node (lf 97316510998665) (lf 819738704729260056) (lf 97316510998665) (lf 97316510998665)) (node (lf 16443187349) (lf 1116994970222805038) (lf 16443187349) (lf 16443187349)) (node (lf 1007691) (lf 1044913185855340558) (lf 1007691) (lf 1007691)) (node (lf 3293443) (lf 1153055660595642472) (lf 3293443) (lf 3293443))) (node (node (lf 2080595979) (lf 1080973871396290632) (lf 2080595979) (lf 2080595979)) (node (lf 34638710399027) (lf 950360685840629772) (lf 34638710399027) (lf 34638710399027)) (node (lf 66528037642281) (lf 104465953177656) (lf 66528037642281) (lf 66528037642281)) (lf 3178861))) (node (node (node (lf 2483134469) (lf 92363473403944) (lf 2483134469) (lf 2483134469)) (node (lf 57728185999397) (lf 864785697058848798) (lf 57728185999397) (lf 57728185999397)) (node (lf 5302181895) (lf 6494001586253917896712) (lf 5302181895) (lf 5302181895)) (node (lf 62129722499121) (lf 8707691956389057855526) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5033517067) (lf 1080971125167358006) (lf 5033517067) (lf 5033517067)) (node (lf 25841409253391) (lf 7379562412976084877352) (lf 25841409253391) (lf 25841409253391)) (node (lf 1071970524325265550) (lf 7674674273965792755724) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 141303956283625) (lf 140749836877880) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 7748434236364146507923) (lf 927828394321231902) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091763) (lf 7600923349557583544374) (lf 105015777091763) (lf 105015777091763)) (node (lf 942187) (lf 140747420958740) (lf 942187) (lf 942187)) (lf 3326229)) (node (node (lf 120956615032972) (lf 8855148807692109463576) (lf 120956615032972) (lf 120956615032972)) (node (lf 1126004372998013082) (lf 1062965521677123622) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 136905372803273) (lf 127556100358206) (lf 136905372803273) (lf 136905372803273)) (lf 107212585435160))) (node (node (node (lf 2617319431) (lf 11544059950) (lf 2617319431) (lf 2617319431)) (node (lf 101716705222793) (lf 9150404802561591132190) (lf 101716705222793) (lf 101716705222793)) (node (lf 468418346611146760) (lf 828737102253850632) (lf 468418346611146760) (lf 468418346611146760)) (node (lf 132507057856689) (lf 7010555475006696325162) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 95117487743109) (lf 900825483422752832) (lf 95117487743109) (lf 95117487743109)) (node (lf 132503030833321) (lf 837769597792239670) (lf 132503030833321) (lf 132503030833321)) (node (lf 132505178546321) (lf 1153049057351761932) (lf 132505178546321) (lf 132505178546321)) (node (lf 2056379) (lf 1098982770468175932) (lf 2056379) (lf 2056379))) (node (node (lf 3691241495) (lf 109962706681928) (lf 3691241495) (lf 3691241495)) (node (lf 35737953558569) (lf 7600959380553625829434) (lf 35737953558569) (lf 35737953558569)) (node (lf 8929278100447367282850) (lf 11140562982) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326251)) (node (node (lf 855771350710796430) (lf 94568201158680) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 106115691405495) (lf 950367285863284792) (lf 106115691405495) (lf 106115691405495)) (node (lf 16040960235) (lf 17181802604) (lf 16040960235) (lf 16040960235)) (lf 107214867136570))) (node (node (node (lf 40134926082057) (lf 109964250415176) (lf 40134926082057) (lf 40134926082057)) (node (lf 129204227498123) (lf 1080950779504328734) (lf 129204227498123) (lf 129204227498123)) (node (lf 8560262142083443753096) (lf 6051171644292049518604) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16846315699) (lf 8781478938181588418608) (lf 16846315699) (lf 16846315699))) (node (node (lf 87420906365063) (lf 1080973874818842696) (lf 87420906365063) (lf 87420906365063)) (node (lf 11289920815357025861650) (lf 1080969475228827712) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 7919419414) (lf 6125057700878335901710) (lf 7919419414) (lf 7919419414)) (node (lf 140754267586798) (lf 8707800059272789360708) (lf 140754267586798) (lf 140754267586798))) (node (node (lf 30788003479572) (lf 927841588460765238) (lf 30788003479572) (lf 30788003479572)) (node (lf 106115288719513) (lf 9150666030031676768320) (lf 106115288719513) (lf 106115288719513)) (node (lf 15906676901) (lf 97868346441776) (lf 15906676901) (lf 15906676901)) (lf 3350935)) (node (node (lf 11342749829) (lf 8855256894083166552088) (lf 11342749829) (lf 11342749829)) (node (lf 292768064666533936) (lf 1099005866588143720) (lf 292768064666533936) (lf 292768064666533936)) (node (lf 1080994218402152620) (lf 7010591500505180471332) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 94568939978776)))) (node (node (node (node (lf 1204359) (lf 878301993499017246) (lf 1204359) (lf 1204359)) (node (lf 22542605918217) (lf 9150666008041444212760) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663171) (lf 134149546344456) (lf 1663171) (lf 1663171)) (node (lf 16040943823) (lf 765703200144965670) (lf 16040943823) (lf 16040943823))) (node (node (lf 7379382255801213173892) (lf 136352529055790) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1062944631225090188) (lf 6863008542915004121128) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 61028331806735) (lf 6494001588452941152268) (lf 61028331806735) (lf 61028331806735)) (node (lf 2023667) (lf 1153051258790969392) (lf 2023667) (lf 2023667))) (node (node (lf 792713258540826760) (lf 83572548010008) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 134152768077972) (lf 1080969471201902638) (lf 134152768077972) (lf 134152768077972)) (node (lf 1810643) (lf 1153025967741452302) (lf 1810643) (lf 1810643)) (lf 3211529)) (node (node (lf 1302683) (lf 136349106503756) (lf 1302683) (lf 1302683)) (node (lf 33539064487963) (lf 1062965520066510862) (lf 33539064487963) (lf 33539064487963)) (node (lf 108807456308923179341512744) (lf 129754720993336) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3162479))) (node (node (node (lf 4630814725) (lf 819747495654899752) (lf 4630814725) (lf 4630814725)) (node (lf 57727649128457) (lf 819741997224280094) (lf 57727649128457) (lf 57727649128457)) (node (lf 13490512007) (lf 8560036922513145774088) (lf 13490512007) (lf 13490512007)) (node (lf 508967238012370992) (lf 1044926379994873894) (lf 508967238012370992) (lf 508967238012370992))) (node (node (lf 11476885643) (lf 900822190994817082) (lf 11476885643) (lf 11476885643)) (node (lf 61026049777679) (lf 9150449844055423057960) (lf 61026049777679) (lf 61026049777679)) (node (lf 62127843434573) (lf 882782497342455820) (lf 62127843434573) (lf 62127843434573)) (node (lf 141303956185273) (lf 1153029269094957112) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1243006692703223812) (lf 92368640786472) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 101717107859607) (lf 7600959378354602573878) (lf 101717107859607) (lf 101717107859607)) (node (lf 1990885) (lf 101166076067876) (lf 1990885) (lf 1990885)) (lf 3260709)) (node (node (lf 14765162636) (lf 6715371531134182948888) (lf 14765162636) (lf 14765162636)) (node (lf 173727132655674) (lf 116010288382000) (lf 173727132655674) (lf 173727132655674)) (node (lf 9150666052579048063176) (lf 114362363281476) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 107213659177000))) (node (node (node (lf 11208302727) (lf 100067102187574) (lf 11208302727) (lf 11208302727)) (node (lf 8560118009301034123428) (lf 7600896314765679738910) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128106595147913) (lf 936823494652952584) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789224625) (lf 1044928579018129450) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1171471) (lf 927848738507571264) (lf 1171471) (lf 1171471)) (node (lf 106114751733905) (lf 927841590339813430) (lf 106114751733905) (lf 106114751733905)) (node (lf 1080978823360086160) (lf 1153055654421626892) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 8255348797) (lf 1062963868517138492) (lf 8255348797) (lf 8255348797))) (node (node (lf 10268893319) (lf 100065222246446) (lf 10268893319) (lf 10268893319)) (node (lf 66524279136297) (lf 1116994970222952506) (lf 66524279136297) (lf 66524279136297)) (node (lf 7047258149) (lf 129753513033766) (lf 7047258149) (lf 7047258149)) (lf 3162419)) (node (node (lf 417827) (lf 819738698689396760) (lf 417827) (lf 417827)) (node (lf 12953575607) (lf 1098994319904112696) (lf 12953575607) (lf 12953575607)) (node (lf 16040943787) (lf 6789149506826970382372) (lf 16040943787) (lf 16040943787)) (lf 107215269789760))) (node (node (node (lf 9740205152083657170950) (lf 131952939393136) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 8633913990596238000266) (lf 94569274654760) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7181295691) (lf 96766418878476) (lf 7181295691) (lf 7181295691)) (node (lf 958579) (lf 1044931877553012784) (lf 958579) (lf 958579))) (node (node (lf 113810124955783) (lf 113262784528460) (lf 113810124955783) (lf 113810124955783)) (node (lf 12550824083) (lf 136350985551948) (lf 12550824083) (lf 12550824083)) (node (lf 1777815) (lf 7231862345302922264590) (lf 1777815) (lf 1777815)) (node (lf 137455464202430) (lf 1153055658179723332) (lf 137455464202430) (lf 137455464202430))) (node (node (lf 84122774184073) (lf 900822189719748666) (lf 84122774184073) (lf 84122774184073)) (node (lf 136901614297241) (lf 8855365006862502707272) (lf 136901614297241) (lf 136901614297241)) (node (lf 9003074085041038983332) (lf 107763951239216) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3342661)) (node (node (lf 1368103) (lf 837753098675372056) (lf 1368103) (lf 1368103)) (node (lf 35738154893360) (lf 630578718649188360) (lf 35738154893360) (lf 35738154893360)) (node (lf 1957999) (lf 882795691481989156) (lf 1957999) (lf 1957999)) (lf 878301993096364056)))) (node (node (node (node (lf 1597579) (lf 107212987531294) (lf 1597579) (lf 1597579)) (node (lf 57727649128487) (lf 6862945487022662680606) (lf 57727649128487) (lf 57727649128487)) (node (lf 97926681079912863791333380) (lf 6789140484234552836104) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129856946281) (lf 7010555472807673069606) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7379454317793767399556) (lf 878307492667850806) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 26941189349391) (lf 7600878305864728363048) (lf 26941189349391) (lf 26941189349391)) (node (lf 360331405865566222) (lf 1153012773467504652) (lf 360331405865566222) (lf 360331405865566222)) (node (lf 2039929) (lf 8560226096787239862322) (lf 2039929) (lf 2039929))) (node (node (lf 936845489248256136) (lf 756691608480841758) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 31339772796967) (lf 1117002666804314158) (lf 31339772796967) (lf 31339772796967)) (node (lf 1728715) (lf 104463537258516) (lf 1728715) (lf 1728715)) (lf 3244301)) (node (node (lf 10671579283) (lf 6198817661073102192664) (lf 10671579283) (lf 10671579283)) (node (lf 4501284810151336230938) (lf 14161674320) (lf 4501284810151336230938) (lf 4501284810151336230938)) (node (lf 132506789404841) (lf 13153894460) (lf 132506789404841) (lf 132506789404841)) (lf 3342703))) (node (node (node (lf 13221568645) (lf 878307491728326696) (lf 13221568645) (lf 13221568645)) (node (lf 128104447402149) (lf 86866519244830) (lf 128104447402149) (lf 128104447402149)) (node (lf 1646665) (lf 7010528434717234380808) (lf 1646665) (lf 1646665)) (node (lf 141303419363561) (lf 7674701309857208188966) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 147335430619140) (lf 1080966172666970147) (lf 147335430619140) (lf 147335430619140)) (node (lf 62125695688745) (lf 9150485872852442087464) (lf 62125695688745) (lf 62125695688745)) (node (lf 5436448841) (lf 1071933684510588940) (lf 5436448841) (lf 5436448841)) (node (lf 9445854497302812229816) (lf 1153035866164822072) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10268876933) (lf 900812294115098664) (lf 10268876933) (lf 10268876933)) (node (lf 105015642742935) (lf 1080963973643862070) (lf 105015642742935) (lf 105015642742935)) (node (lf 1990887) (lf 114360215797796) (lf 1990887) (lf 1990887)) (lf 3211559)) (node (node (lf 34086941048846) (lf 756688305382555672) (lf 34086941048846) (lf 34086941048846)) (node (lf 35738356244511) (lf 1098994319367241776) (lf 35738356244511) (lf 35738356244511)) (node (lf 9150666052579047833768) (lf 129756331606096) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 13087408174))) (node (node (node (lf 13355835527) (lf 102266125443130) (lf 13355835527) (lf 13355835527)) (node (lf 8560118009301034107016) (lf 864777994974527518) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 128107668971721) (lf 8707745983091911983112) (lf 128107668971721) (lf 128107668971721)) (node (lf 8892402629997261095088) (lf 8707718980185845383210) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 43432789794823) (lf 1116998268757737507) (lf 43432789794823) (lf 43432789794823)) (node (lf 1080969475564863656) (lf 900822191598796858) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1728659) (lf 96766553096206) (lf 1728659) (lf 1728659)) (node (lf 8188166204) (lf 140753058463804) (lf 8188166204) (lf 8188166204))) (node (node (lf 10671546503) (lf 9664299054) (lf 10671546503) (lf 10671546503)) (node (lf 66524816023577) (lf 900825483691229248) (lf 66524816023577) (lf 66524816023577)) (node (lf 7852564517) (lf 97867943788586) (lf 7852564517) (lf 7852564517)) (lf 3309875)) (node (node (lf 1466531) (lf 83567984361496) (lf 1466531) (lf 1466531)) (node (lf 12819325087) (lf 129756532932668) (lf 12819325087) (lf 12819325087)) (node (lf 1941613) (lf 765702100633337892) (lf 1941613) (lf 1941613)) (lf 113259361976387))) (node (node (node (lf 110510650499207) (lf 136350985551939) (lf 110510650499207) (lf 110510650499207)) (node (lf 130304007577771) (lf 900814494748966952) (lf 130304007577771) (lf 130304007577771)) (node (lf 59928551710789) (lf 114358605185036) (lf 59928551710789) (lf 59928551710789)) (node (lf 16712114405) (lf 7674728336952530599984) (lf 16712114405) (lf 16712114405))) (node (node (lf 927828394321764486) (lf 1080977173353726030) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 12416606373) (lf 900819985864507438) (lf 12416606373) (lf 12416606373)) (node (lf 2023623) (lf 747675607495917582) (lf 2023623) (lf 2023623)) (node (lf 141303956250817) (lf 8781713142954398154832) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 828746454143238280) (lf 1116994971833925690) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12416524441) (lf 950350789967396872) (lf 12416524441) (lf 12416524441)) (node (lf 16040927463) (lf 130853695766576) (lf 16040927463) (lf 16040927463)) (lf 3228003)) (node (node (lf 88859811120682653817520134) (lf 7379562404179991855128) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 141300197695665) (lf 6051171642093026263048) (lf 141300197695665) (lf 141300197695665)) (node (lf 62129856700463) (lf 1071946878650122276) (lf 62129856700463) (lf 62129856700463)) (lf 900809545872900120))))))
set_option maxRecDepth 524288 in
private def p25975 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3e561788317062a050c7ca4fed879e10021eac19707a93fae20d848a9fd316042dd4fe7899a12b27f2c4e908993f8e0a081829fc313ac0b64fdf883636da7eec5031fb70f447904fd7828e06f27d1c5e51e2529de30a84a68d6705241e48fa28313062453e8fa114f61bec34886b314ee3f5c35f84f70a1626cc7ec8fd514313f660c88147079606f27ebc18906fa29f27eac3d91e313f4e252861a9fa31b34365854e9f8f137436586709f6f0ad473c4f9d8d9e0f7c37b4f9181e612a20c4c1890df21acc7c84f978db235f27c8ca8507ca3e4453b82df0582360436c85f11af93e4654283e514ee0b7c1608d72950735fc6ae82b11a95128e0a78fa4865f363c1f68d748313062454283e51f2e29da0c4c6910d66062435d8f910dde15fc2fb86f10d7e20a441585af0b4a1854320864314fe3e7453b8a8309ba19c41978209085612e47238e8f054a128a7c8c1890d9e29ec1da86b30d221afc1a68f9114f20eec1f84f918d661a441b686be83131acc348893509e213dc28589b30a0e3e444148fd11f6e286479e85c107c23f1c075820714ee06246ad829b1ad93ede1dc814703823e9453d86cf1f6e1bbc53b8a8501c218545414fd18de21b3c53d8f1914323f3e0a38fa49f2326cc28d86f1077229fc4158dd31502106c6dd84e5084610842b6803f1b9e306436c8f909f8f0ee41ef8fc6813f10dc282409d813a002c04f4fcd86a20fc27e5c5a51f393f261a883f49f8f29ec7e2c3b507e53f0633e867f0a9d3ede1dc83dd14f229dc1a88f9385820fd24ccc1bd079629da359cfb70d6628644cc8f9314f93efe17883a893331acc50c8fb707721bec7d0840514f60dc41e48a788d673edc1dc86b314fa1bec7d0840514f60dc453c83c714ed1ace4cc83e51f6e36ac35986f91b1a0fac16f8d7293333edc1dc8691105226627dbcfb714323efc53e86731f820f7c53d8fc38d920ed436e4fc19f7e29f434888291b3a26661da8a7b0d9e068c1d786f71332072a7dfc6fb07b20df42024fb79f6e1b1c28986c914f6067478b8a791f7b0f747ddc2f107593ede3488673105220ac7db819114f61b3c33e867f0db62a042f28a850df21bbc7dcc60d0c22153a7dbc673037a3c5c2738145028e29e409889b306da3ed6285818287ab0f540b081c89f67142c7cd45c182be17020d0c1a101d6071a7d8c5070b5e1b0a7d7c69502c20bc41b683449f5b03ac06680229f5705040d84fa987b60584790413f827e04e40114fa782c23c627d2c3bf1f4706440de4fa18d9e1a4437d83d30de13e7e0aa81829f3b1a442cd854f0d9a18343774f9b82b2060a7ccc1590d3a0d127cbc2df0582360a7cac56903e93e4e1e28a769f2305ac1f841e5806e07927c7c35f02e53e3605985f48e7b01cc39e87a30e293e2e2c385850a093e26367869d0de13e1e2a3853d00ae082a7c2c5630b713d9e2b285b89eaf3d5c3994f618b023d9a05bc0b70a551cd67b087349f07141c2824f818c9e158c2c082430b713dfe34886c09efb172c15a80ab04cd3dee2c082431eb11dae3ce876a9ef302ac157826684030c8c1004f778d2a3dd628385b50d811dd63bd8774855b1d0439841e783a2079a132c57b0b310806156839104ca098c296800504013dce21b80229ee307442af81e29edf028c05f4f6d87d20eda7b5c7350f421da41db4f398c3a17b2362c0471e711af635e84f50d891d563aa87898f421e227b4c1a7034a008a7b3c05d041d1c763d2871c81ff1d2c38480fe8ecf1d9c1db4f658e0600227b1c2a905891d4639e87a30ea20b12382c70500113d863d087689ebf071407c4f5d8af2189c2ca47578f461d5a3adc75b0f421d2a213c413084d3d6e2bf85b89eb301741054f578f4a1d4a7aac2070412005429e82789ea70fb41db47418f461cf2384c7090e811e0e7a985c90e9e1c4e29887130f053d4e2e482648e7f1cfc3a4c7a50e913d3e11d81d91ea607d429985351e9d3d4e005800d041614f413a475d8baa09d2386c70d0eb91d863ab87a30ec11d1e3d187468eb31cfc3d287589ea302cc13a4f4f8416005413a4f4d8f2a1c863bd87208ee71c7c3d087729e970764024857503e93d263c98f158f421cd2787c55b0066079a622c5db017209da3bfc7090efe14c24ccc0b50beb175c13a45f18be214d42fa40ff83aa014415781fc81fb03f400a80fe8977311425d84c109662662622c4bb131e12dc4c64c3f86ba0d4c1af89b6985b0d5c1b089e6932730b478744bb9326265425d898a9877013c2bd81fc986b2a1c2c88af4985b3c4c30f8f14853b0a746168c3b054630fa14ecc45186a0a746174c45855a0a6c6224f478cda15943404f45816a175413c4f4385aa034408e45c181de3cf22dfc5c10a6616fa7a0c65905c53cfe10f821318493cf60cb81c69e77175c30d4f239e46073c237c1a1004511a623784f308d13ce62098571084d3cde0cc819b00453cd628481869e67068405d4f3188e61232797c47b095d3cb60ec81db04b53cae21984ac9e531b3c3794f27985e31041118c4a8757175c13c418984e209d40ce85d90bb614aa0bfc18909ee05fa1d4c3ab0a520ea2792c2d703ea003413a4f2382b6067c0e74f218346072278fc09308d53c761ac86a49e370f0c78b4f19832e072278bc14f0379323e0e881e497f3323c017802917f1323e64780251845) (q (ReplayFast.packedGroup 6 0x1e8438347058f4a1c12399c7a50e651e363d287908edf1dbc3cf477b8ede1e323bbc76f0eed1de63bd87788e4f1dec39347198ef61c623b2c79d0ec91cb63ce872c8a631e8c29847818f463d923bec7a30f2d1c8e3d187228a631df429847118f0214c2004c71100111c2e38580088e0f1c1c00441ff83a607fa7c6c19702aa072278ec6891e393df61bb8fb29ec3076c7b04f7b83aa3df27bbc3751eed3d660ed8f589e9f07747c64f4583ba3d127a5c5831e750eae0ee83aa8843104c210467189ba19c2097c4df025d07d60ec81f4841f076c107427183ba09c2105c1db041508260ed8208840f076c103447d882e11f2211c41308451096209842484f3077413c427383ba09ca13bc1dd04ed09d60ee827485fb077c17e4a1987b62862761c6971f8d3af60ed8f7a988b07746224e6f84f63d3a56ec0cd018e2b2e011813f02a60602432c5070b5e1b02381c2bf0bfe39ba034c8652052272c034894c86871b3436586111f963f0435e406980d22ba40c4806f0686366c1aa8ad10e0628bc0cb8161038e3064079810b15da12e46e24703831201bc0a3816d02622b2c381434383120d0c37c8aee95970bc418b86732092138a1a1c06f098a1644106d049089d01a60c488670a0e01a42d784cf0df21b0c27f86950d2611b42328ad100fe3d2c1aa820d1be63b0410c8e3080d301a4577850703120d0c1aa8ad10d2a1afc36186730aca1684273816b0d8e28bc80f81611b8a30640858f3c8d8f219c4358a7d1fa22b74378819107723f5a1a1caef202a0622034c18900d228bc577905315a20d54575806b8be217946cb406995de407c0a38aef031201a40b9816d06aa2b4403584cb15d62bb42f284730916138436d85130d8e1b247eb8add07720d0a035c14710ce01ac3578f950e072b747ec8aca80d71a4428386c10ce6138c20c8465085210cc576900d20cd01a65778ebd031201a4035806715de132c57585f115da1794239848b0e0608e48204703828e141c0b7813309c21c0c3578ec29d7b0624034806b00ce3af411c82330c7217945754ebd828e141c0b7813102661c0c3578ebd09c23ffc759444b899a2bb4575842b0836112a711c15b1e7931a65778aeb0be217946344865a052416c43289ca90d3130c2f28f0290cb0db45688149069a05bc0b98067031225340378ae920ba2bbc034806b10ce21ac09986911c4628bc80f87030b1616842d586b71fa2405c3774703929a2194434906315da4184214906701b6002438187a30e3602fc57585e52059419e0dd90658a22127a830d06315da11ac20c906115d5418e21984cb08d9388e57781971c462bac2f885e51b9d388e57786b71c461404236846b0962132c20c8aeb15da41862f2905f88e6122a82ec5af099e11b423484ff0832138c33986f90d75416e4e5850715d20d341b6818900de2b4482cc14902e5415e2d786baa0870684011502993960624578902906c219e48218aef20ab163c354505387c23e9a80ac2df202a39c2821c3610cf2138c35286a9083213b42c5817300ce410c234505182920cb2827c0c7004541362198504a097060c0bf850300ce1b042c5844e88af115c282504988362baa823c5690b75411635f86c30cfa3f2a814d02915d103be07580ef0045410e267894ca0530d840378593205141061198638a07f05547f8503d899e023c0c0850108d940ee1ab86890d4940a68148172a0730af456450378a12141281ac69d07c53e4621984cb1f21405e2fb9016a0670d5c818c6890d4d388e5778867031207240e383e10dd203bc0798ad115960b7c1038aed057e17fc0fc8e22a05f07e46a5502d88e6123a815c51f0a0940a627686a695e7163c2c98af2a04f0d3c812c2c307e9408e0ec8314a0431a4435f44498836112280fc4c315d540763af870f80121dec3874a7b87ba29ea0d3c1a70beb07742fa501b828e05ba80cc3c5158d405e31b9015857e2b2a809c2391855404609884e6a01f1a0c344850502b22b42806c0e1159540261e68f169f7b10cc53b475d83ba1d7214ec06f05393eee15e89469f3313dc28186be94f70bc453d4f518d221bc2793c1f91c3d2a1e71082391e4d2a160fc832c94ff13247954a7b86d63e6253cc3bf07e128660b089998346073a415c31b06620c62414c6cf068706747dd43418682140c1a1418994f220ac4148a7b07aa28640c88999105629e41eb836f03122a144d9c6fd080906264158a7906de05640c48a87028219e40c1817f0a12019c53f858d098a3f943514829905629e441483cf033a0bc41d48fab075a06cc3698f50933326cc0a389989f57146c28e83ac9f1319e42734a7d87ba3e2249ac19d036120ae53e9009143220ac4d98147126a3e9453d4935a012286441589b3028e29f40c48a8706be3ef40ce81b1026205ba415ca79105220ac1b581411f5605fc0cd8199010e24d2805c15906d63f8a7d5cfbd1f55402653c81611e320f8453c4fbd94fa29e40c48a870a36147433c8fc31f7a29ea540c2f106d60c5a043c08700f6008a53cca7903122a1c3448a810cf2138c2738f1d0d4a106c09889b3069a29fc0bf808f1269401e20d84e2a00b0c3c0d850038d2e1a6c2a750019faa0f6428186f09fff3d2c18d4ffd87763fd27fdc3531ff31a247fbc6790d493fd61da83f09fe70dec0bf4ff187be3c827f7c58d0d4d) (ReplayFast.packedGroup 6 0x246c2618916a21f1bcc37a869b1fa144361ec80ee81eb03dc07a8022a217076c0ec8258a21315042a2861aa20f14d430d5105841e1a6c2c186f6a20706740d951018a3614741d750ff9f16083a87ec47b004543ee14f82ab1ad143e61528d58a1ef1bf487ac3d9080d43ce0cb81b281df438407741ef8b1607ba077c0ef08df43840e681cb02be11ba878d0030de906de044807d004506b60d6851d036d43be36486dca1db02c407d4fad832e170487081cb1f5a06b2330c6150cc143ae2cb90e98ef61cea873c0eb075535766b78d73072a3572872c1a30395438e27b850108d507be03381eea18f0244863504f819a413a3bbc777083d41662678120833f067c82c50e182b63c6286fc19703611e2e38c878aa1bb1b3c7ee86f0a1b7129426a50d9896a435e23984a09397057c4e54fe18a3a146c1ec8fe121ab0f6437850d38bca434636486dea19f034414c50cd8d9a1bda865cf150e3d43261478f450531431e2d984cf08d143160938164a187011c213445f829e05244d8445388be114c28247358e6a078a860c14902dd42fe0068274a17b02ac14f82628ebb0a143ae50bb84da153a85cc7490ea542de1e183f0a16b067484b50b3879e0bc47d550b18a0e16bc23243438d221bc41a186f4a15f160410750ad816a008a855c355031142a62c582bb0c71429e2f2848e834f0bc436790990d3a0ea40d386f6a14b02cc13a50a38ae61a022d6c5ad0d7942867ec8ac6a13f3f44377509d8b9e153a84dc6fb204139be1a083151cde0ea23bac7110eea107a84cc2f1212f1b3c1d647738ee6107a84ac36120a9424e2da86c28eef1ddc39d50918b621af2847c6190c2e153a846c5ff0c69422e1bf817ea1131b3c37b50878866129a842c50f091d41de047817ea02f11cc28a4f258d1e19c2578c57715d7010c2114ae98a06060a4a6c42b202d21ae078802290cf0174107420d8b2640ca034c20d129a2ba4575841b09c601a4433886b0cf22bc4577c50b07061e0a568c6f90d221b0a3c1c6910f05083683b894d15d22bbc7928af115a216342628069041a05fa568c34d210a2b42106c067041942161b58068a10702340bf508182aa06842e0813ea0931a443774f25929a2ba457784c5209201a427284e3026219cc1c18f249fdf16b42a74ad19fde1a2456845758aea109a83fcdbd1aa6086469f4f4786263d1c18d507d89d6127a807c4b5202d2536807894ca0f70f2483cc1911e2d2b2e0ab8acaa0eb162c31c500f80d21424047907515e219e40348f89026206040bf84fd0a020d3480786a4a0eb01a4047907520ef05040345075870605fa839c05704ad41c602184249fc3140c0e4444f889e11342708fe0a0df123c28786daa0db1a741f086f6a0d70f7c834c6cf0de1418e3399010a0c313b435246998d320bd433850458b8a154c2cb85e70f1a1e1a210c53f0d0105760ae8420a08302d42fa45e38bc61b6a034c069129940c61ac9030a03f10cc2544f55883631a2576c14906b205ca517c03f084504a60b18f5480d304a42588069145e0b6c57584bf096a2ba457680910b6611a4090811f008603c421385330aea096412f8369041d31a633c84e2945f04a480f8aee8d8f024428385b520c5112e20d84e483df07dc12c412983de3e240f7812900d21b1c033808901222ba434f842315d6112c20d87011b75272e0ad80228d8f272c0f7902d15a21b1c8298a2e8d8f272c0f7902d15a22bac4e5806906d204a40f7869f18d205ac36382db208107be57881ef139604a48228067021641840b65045a08a01a427384e50ce61064833904915d1419e28385b51fff3ffc23541ef93962bc40f7816b025201a42258aef20ce02240488ae915d617c421185e5083636e23b1c71d0ec5112e267844b15d1419e5758aef0be2179460941ef8252272c82281ef181605cc0859061828a051c79e8a2e83df4114033812900d241042d884cf05b6365457481ef088a3642820caeb00d62bba690c58b0d811086179812e825341047c484212082272c034886710d63044690807d011205b40a28149028e2b4451781a1004604a482ec3e103911086578806900ce4104272842115d541068208069139605ac608808901222ba457584231fbd0b266478f570591416e239849ea083410457889cb00d2364c1b4902d15a141660ad812ea097160c1075045870201a2820c0690702364a1ccc3990a2940f6387871098d32bc433c84e308362ba4267870118d11b1e034836913962bc433c86a909c61a942c584450d06097412f8ae9040a07c426787010d8d40b633c8f1ca0531634354501788e6127280ac305047e0d1a806c2f106813ffe27f86c08843106420d8ae90b6a11a20f7c069070207bc12f85b50ace10820f7c1f103de109a7e5c7070e3d3f1e05e8f309f7b009c099870580e61c1438b4fb3886611927cac35520b13de602c85049ecb17946df4f5582ba008a79fc4b70bca122a792c50b20951e0e37c904483ab07543c1420183aa0802787c2d11e4930ee284903c985b1be47e547a589923ef20f2c56103c91e8e0ee8f548f43074c7bc479f86ba30b23cec21d1e7d1e5e1128c3a8f23074478742ed83ae0bb2175c1d705d50bbe0eb82ee85d3075c17441fd83a607f2133c1d504cd098e0ea826284d30754134441f881a107a0f1c1d103c507860e881e08e0f))) (q (q (ReplayFast.packedGroup 6 0x26223fc67908fe138a575c5f5028206b41bd817f248e41ec4be907702222bac9185247a4522c9a549ca93248e29341eb8367126210041688a32a48f40b44d75245895612bc21984d8a48715ac91dd129219a17b2549d23b24822a4c48d913113a548a66348679247d2a4e9219131035a031c1b383d71052100413882d715ca463491483cb06c22a4a921d243231a0f2c4b15243905225f291fc1910d9211fe28a847f0db548ee91d923f248304c47c4523fa47a44c481689d2a47b44c456c523b923640b44b8523980ae083a2fac3d3033a1b3c1d7814106f606b457484010166422413e85f4a46f023c28481ad246b47bc56e5233833606640a0807b010e01e40ec8312a4632d447efc4bf1fbd48be0c88b26a2f306748bc522d85822712915caeb1d36108a53cc3b514f13bbe2ff90d69a633c0469884e11ddd48a66c78d8d07223582854c59f0b523f4212dc2552152096a913c14121153b2e0698e9b828606b272fc19b019606ca72cce591cbe3a741ca8eca9cb33a6c72c838f1ca13a6e1ce83911d35033e20a84db0a09032606480cf00452b2e27b8acaa44b0bdc09752238a6a14f42de412f82a604ba910c4f109fa060a574c4f515d106be28d8529035d487e0ef81db068d487629481b2a3e3023c8f891dea43711b423392198ace109a90bc05300720262751ce651d460e5476d40798332077c17e85491e6d01de03b800100f1420e1bf9082a42b0c6c189866d05f9205e40a8817004547be0ab80830301422e049908aa25b19e47c4813123dd407e265901e824f057c0938022a1d708ac8754f0f83ba3c3a5bed12d16f944f62ea913ca1bb0f7c86e509987ba42620bbc05502ed417605a827090530f7441441e582c241720e8c1d103c9484e0aa8fdaa4230be476150fd895a12ac21d90fca41f131431c520d85b21bf4201520b8d361a5c7e88fb90de5482625c842b0939481e36481910a293cfe2398f3ea40b0c6c189866d0d01480e0d181c6a25f11cc897520189b6105428586910a0947fe16891f8a3fb0ed486951fb877a0eec441432f865e0f9c1f48d70a3f3034414a51f7823a045c04884d0a363004c2a485410a7205040d6817f20ee420c898810f03ea102418d91b123c61a028fac6ff081147ce16890ce9e17163c78551f18a8214e42de91c90b7147be36d850f091e47b605e81aca3d721cc2f2887aa3d306741e99096a3cf0dec20051e582823df28f1c3870d221bec1944e459d723a1c10d8e44a3c30e1c285909a9df705040d64ef99df23a1c3118efaa393133c8e9479d983a47243ce8ddb045230da8efc413082a142423551dd85a210228edc5290a3606c28ecc2d90811475e1398290a38b1a748e251d5a3aa12d425f88e8a3ab23dc25c88e4a3a7104c20a808f0a12119a8e8c4cd239f105c20a8a76a39b004c00d809b2397133c04a51c9983a312c6f382171c4142c620984152161471e28584db082a1a548e2c1590a09470e0b08348a3833e841eb82fca37f106c46a51bd86be05ba8ddc1e9062946e6076847b095146de37c9048a36b44a42f685d10ddd3ece2648fb29fdf168c7f751b38a263f5a8d8c5650d5e16f28d7c043235b15b421351ab8cf22ada7f1c37b1fc546a6005800d0201469e18283aca34b04f401151a383be07741d8475d81661d728d0c6710a9d467e2ee854e8f2f074c3cb519d80ae025288ec0412239466e29a81f4a33301040fa51978eae0bba8cac5810411464e33382eea32300bc8c0518f8b020ccc104518d83223f5a8c5c569049a00f40fa51898efa1e12038c7390e3201c28c3c073230b1c6439c5183805e028c8c0d16103cd45fe0188f6ea2fb1724133517b8b0608228bcc0d1036545de17f83aca2eb017410351738b8a179a8b8c057041545be02b8206a2db015c8b5c581041545a60268072a2cf1abc3405165887e13428b1c2ad22a50e661cb8398a2c31ce439080bea2bf013c8a7515d8482015c8adc58304150ace15980ab04cd07fe02781fea2b3172c13350eb8aae189c2bc90eb03c5455e31391558af2165a8a9c051056e453a8a8c0570045453e2be81fca29b1874894514b816a0eaa8a4c6c30d7e166c7e050b981560a7c85c82c4a28f050489851458b063d628a1c02f03c1450605a805d02010ca628586c2864f0ca42768326a18b141c285809a82ef05dc862513f8052323a89ec56f050617ca89dc55b226e44e67a485e6a26b029c89a4fd38b9e160c31e8fd2a26f00bc64751358b960a8416390b9a172099a899c0a70536099a898c0d1035944be21584b9093d44ae2ff84bd09412df68958b7309722df2896c4c3097a13145b8512b896a12fc5bb51298b9e17b2309c6130872129a7ffc5071ffd449e2b1856b0d75445602e91049b9b13ac0de427384e609e4059829888bb00fc2b3845d084937266e68d7f0c5a3722612d1151be2376c1108c24a22b445410a822d186d445662882171c5930d616e8406985f10fc2db4c1d983a08ac10f82371835307660e8231043230ba60ed1151839198e30a84d30cc52bce0c48af3186a2be2892c03b0135448e18d812b05f9448608281130951447e10c821f1bc521062c5801b0026104c423884b012a11ac2c68840a23b15bc0fa511ba23223bc26188e4a233131425f88faa22f0f344ac5115844a3752889c58f0d4d219e2c18866a223) (ReplayFast.packedGroup 6 0x5040ae8ecb226205fc0d680cb127607a404092050a72008a0eacdd10f821a7c1f2836b1b361c0434e831d253e06e40a0900b035a3b2c898817f0a12032c2118d91081a19e48ed90610d4a1aa46cc86870d0a1554937928f04f233846b08fbd07721ba40de83f521f6144c0ea86da9f7b0cbc32386f69ba30c7494f867902823e6c2848adf200e2b823e0c36b1b19047e3e0811f1ff63e24098890f2262271a3e0c11f205a0d7c80d8131028e05cc6e883c51fae07041fa818f01ba0af491f91310f821f147de896ca47f2b5442a88591f7b3d547de4dd1a03604c4563913112ad2bee1e28afa823f48fc92e8829028e0d7c0b98067203604c453c815d035a047c7659131019625641e28fd703820fd43e587cf0316035c07082ab004606c44bd85190c2a10ec94a8dd0823f2b241e281c107ea252c06b80e10576047c2668ae2a4bb20a418e929f1f1204c492e529f83220efc1da92d8a4bb272489889108e5b00d4396523f8d3e0f9438086791ba649746e792eb247e4a7c974835f25c148fe33c85e518d248fc2448ae5190a03444be52eb8d3e0f9438086791ba60e3497792eb25e20d7c7c48d9b026a04cc1c5830d060608446a38d8b03c21cc43ab902d05d14bc67fd89eaa5d74bbc34f83e50e0219e46e9925d1b9e179463492af09124bac64280d112e14bbe34f83e50e0229f2974c9f7077e0ed4974529f94224a7c5aa52ed876a36aa975c5f11b9e4b9c56a52e9a5ba277a96cc6c91f86481c7d283a1037e0fcc1cf86df0cea171c0a580ab053e4b6417652e78bca2b627cdc36b1f354b9607e8ceca5c715840f352e194f23e24098897922622b8296fc05d01f12536259894c96e70f144eb4ac1921a0b0448d4ab995722dcc2c98ac09573163c2c68ab8a5bb0b041f952db8d12053c19552d98eb6099a287c6df0a1e122a96bc2c307ed4b561e289d8a0b712d482d52d38c764222968c61525994a261bf92889503050454052cf8b1e10a2549c14f03220f2490381c308e22a4a966c69d07ba4222965c473085612cc070849ea5930f8c3784add8a1247bc047819d0d9e06b48d18adca58f10cc265921aa58b06740da52c381c22432960c7090e3d4afe098831a88fb176c23e4e539cd609f47294f73882a3dca95ec71d0e2d4aee0658128a5730f144ac52b7878a2c3295ad08f0ddd4ace8988068a5631a74377472d8e161cb409b52af8d120d4c35247978ac616da39ec797009e1cf2956c6790db94aae34d86f6a3f30b548fc52a989963caa953c4b701c23bba952c0e103854a8e06882cd051d4a8609084a5022d4a7e1af8a78a53b083c21c8583095d4a6e29c85410b713fb62998feca53314e42a085b6a52f105c23d813e9ec309547b0825ea46705040d68ff300720dec8d8923288cf11ac3268466a52b12bc32284a8a52702c4947519984924662948d1b1018e021a947c05301f115d60248574a51b18f4377528b88c616fa944c1e90635448e8918314a50f02c407c5285840e08240308f8a835306a42955283817209e2940c1d903ba0a3a93fc3d3080149f60ce86cf075d49ee2ea85eca4f3158c2db8fed8a7a17b2737c2d308110f3e1e78fed05e239ba93bc4f509ee0d1293ac437010a11aa939c053012949c60ec8318a4df14d42a18680a33315cc1439198a4d749ac148526d84ae48e412f526b8a6a09ca2b8c5710086109a92ed26924b93b1e34e86f4988b39c476386271d8109de62280b30a561b3413b52698a6e150c2f6526785ae49961eb8400a4c70dec92c5261a43e021a16cd24105b121ae076886aa4bf09ac1d7525d8ad61a02906c2dd08010b6616c8429241a40b448391311341496e1e98f28a41b483416e86fd08120d347fc520da41a40b492a52578a32149c0d85255a0f62442906d02d0cf20f4c34486a520760d3490689088cc7198c12f524f86260cec12b42d985b210a2839c6fd080d3c7e2f4854e8cc741cc04b41998cc619720aec19902b90b6692782d91e3e3d54524524f85b2493c92b836724a9496637e8408a4af0b6492789b324ab3d549148b22a49f24d40d68f4f8a361bf41e986f3080e44041698f4e9e631bf41e9840485b30b6478fc36713670f5c4d942d985b244c416e86fd080e0f4c56789c7214228aa16cc2d9096a25bc78f89350a321e9216cc2d90d06493a16cc1ad017a243c37e8d231b8a13244b78f3109c21a941a6836108120b6449c525386f21002927c6fd249e3c7a928c06702e5493e1e990689e3f2494914896695d71bf41e98402885310a478f924d1f1a0f84598867920762ad49138aeaa49b05547ea4f1f88523c7c502924d205a2cc2926d05308513c7e33c8f1ea493065c78c81cb0162049a78fc3d51f1204c47ea815f02b606b478f923d018e033478e88071012008a78fc9711e3a246a549c0d7095d10a65498a630d3e1c042148b3114fa48a45a44429952619e42148aeba00e2d8a214c67915d62a4c531814f0a121a24634841909de10a481d86a3156a162c78f4aeb952628145498a63205a2cc44148b49231a0f2c58b4a9395262bac9248a4d0cf2401c53585092015492e0478ff382823fca924c679200e40ec53592271449491e34e83d702b20dbc0d6817f030648c62849230a37310cc8dc4aeb82820dec0d6817f15d22bac0ac900b0a120f5c918c03908020d24087824100ae)) (q (ReplayFast.packedGroup 6 0x4cae0b083310a52073a994c3511ff943061a890c0a64f0384992c14f03814c8e30a9003213d3f8e28084f31fc54c8602990eca63f03841e281bea63b085c1148e24886b10d423540d5803e004c06a531b88f212ba4b1c9630586256a13ac017003a03ea064c37b011e3cd40a9931b02ae09d48f880c884eb023c79a81590a1209d2064c0c91df54c6e16881d903ba03441475319a30a074298bc19125494c5623984b5214d4c4e15f8e1ea62306440a783c903854c3e026802500e54c362a9857b088e18ac2cb530b816a09e2882d105222a057c0e75309894e12ac21d80f88d7f142c35f5307845644da982c051054a07f26f0cde11be2087c6eb5303832e072a7c9c3c11f254c0634483571149126624c851486631a7437b42fb85f60cc401181eb04b14bfe53e869d04f2176437752fd8a02071a2dec5630b79098e36786ee815702ac13152fb87460eaa8ecc38523b14be60358946a147428c18b52478282491a941c16306893bbe0c883bf037d0dde0ac869506ee487a2d5c5ab0b423f4225bc4b71ddd01e60ce8078a42f040c90b51ef8a1247ba2edc5db2505210620a884086871be41a152f7816a4b7a97ac0e112c948160709204a41f164490752f39fde097a978c34f07e940561b69014a5df1be453e527181c249c2975c351216d4ba60339066a5c33fbc166825ea02b1a5418a86bd0d7e15a427b8507068e40547f452db8b5e11a296cc06f1f2901b6036813502d94b0e33b867b0e214ace00d801f082a03e4254529f828e070281ec6770cf640f20c2c09303093ade75b84451d814a462619084a51b0dfc04985b3030946e626591b8a107420c5a141858a12438c0c25271878a0702933c36903d20c4a932d1f900d130661e58b2086bb0d7460c50a3a1460c4a931c58d0c654986328928ca4bb077c9385083a1064632925c3c512ad2bee1df8afaa47f4b0c48c4aeb85a62baa919c3cb0792255a916c1e90521489627f806482bb04f40ae520b8cf21a8a902c6ef0de217dc1dc81bf0a2212828edc4cd14ed16762ce84688f830dbc8d88efb0282031c3e0519b8b1a483a87dcec31f71433e2c79032a167482c378508396860f2c588506f898a130c5af5061833a468a353c6a71b353ef62ad81e29e9b0f1458242038406019274dd22d13a539163298daa8d4f1a9c6c147458ede1d126e8c4b10919364615e8b048f1b1e343cc4d61883627da670c2c3057a2c7213ac37f04e930ee0a783c303810d2e0ef81db06952bee1e18afa98330af41fa4b7d843a457a1f3c3e707d635ca59ecdc50dd236b2592c0cd1d352c061978d9c95e7077c0ee83a895bb0f147c94a85878a2c2a453c141210509d60f48274914b053c1e68a8484e303440d2c1e9059a0a62087c4b501c2435a035c06b028209c4087806b033a24d428d91a3035a0dec7f981a52521043e138806b249609c403588a522621a7c1bd90831fe606b403d8111021e040c2988401081248cc0d886e90a3212ac1038b7d0b7e2bcc72281888f8305743e048a585ba498a3e0c36b02b205fc574926085b306e416c85e50bf3130c83744778a4e06ca035c47700d60d341ac8361114e1f0445288290bf22a72452c11f10522cb23e0c8a700d6047c0dc87c106c20d6408f869f10522a647aa8f8918d22cac0b584191149229e03588a704e20d841ac834d16022b748c68b2496032b748c6926715512b761dc840105ae2a441e58aa884e3047c1384a9b8caa1c02453c06b023e06e43e08361023e1a7c9148c691eaa3e245528419168605ac452d0c701221c0460c406b80d611de56e84768a630d9c932406b80d6047c6708c3b0a6206740a3901b026224d40d681730a3603340638067234642cc33c902d18d21aa420c84450b162cd423583d31ee60bdc85a453190523582035c11f00d614c22fcc2d724fd14c654d84778cf24044580406b80d61a7c2868c3b028e10fc80d817300ce009c33c902d18d21a9435488a5114e10642aa841f09d21a1c342858b08d21dc425884cf099614c459f8b3d0bf211dc24e4d61a05a2cb2670c06b1876406c098913119c241ec56a4ce1a05a2c9261dc11f0372406c09891310f8201a2035c06b023e2b745008367139e0f5c581c2d108012c0689889ce95bb047c54dc1b904e21f0616c84c30bca44b2138cf8902624aca035c829023e01ac3e083670eb244c40d680c704e236346b08ae1072246323e0d2b30eb304c480d406b823e06e480d8131226201a41b382d90c3a01aa397c67920751cae0f490ce834b069491246a787da36aa13ac08d059a061c12f825502ae42ba0eac04101660a048cd8274826f19e47e1411f823e075409b46759e9a179a09bc1bd028204da0decce10d120d4c33a4137826e0d7433c87c1037a489c841896b200e25b20dec839153a3d5454d8add127104de3e08c690cf21aa42aa86a50d0e13a43418f89006a103483081670d3e1a9c1fa81bd0382144c0c6818f0db604dc316872b0e5e1dec3ac8597200e2c0445280dd0f011d662c58593057a2bfc5828c3b12ad1a9e1f283b9078a42248348b010bee1c048078615160519d61e1814f25b64abc78d832d0d4e0fd40e08675031a01442bd821f054a0bbc3ac81fc8f831f04670c4a3253d1f060a08ffb159e44c44b341d5823e29ec08f81d51ba20d740ac836b0d3a487c18e929f0d3e) (ReplayFast.packedGroup 6 0x151400f889110121be441c87f304f22004401894d225e106c15a8e60912347f4401484582aa480241cc413082a141c2d790b11f6211ac1c091cc9043133c85848059f9e201436483b50dbe177c1c68545003e09e44098f35102220948fc87b4900b4ca41c68fc30ce62084402905310b520861da83f120a647ea402c34d06b6414c2a4912303d220e218cc35b25ad044e18c88050226235c410890106be224442288bc91230c64402902d105222aa422d3451121208647f8319100a208442288bd0d22044c46b88f7105222ac0b283511e3642dc283851111d24754803841b1e031b6424548ff908a22f443ac69120d63e7437c9108908b0c64402811311ae2114410932920a622aa422c319270a20123f0ca7d20d6059218cc875228e1f82089d1e1120219e4808811306f221148f089010cf2152429c8681063206742a28541035a06c447b8f4f11fe17b42dc85e51e15044e18c8f310632478448090a3026223dc0d686790a9214e4340854511fe49fc2f684c30bca3c0408984d4a14747847c4890086334784480924123c2152429c86812716008417e801321460c641bc81f522621f829c6c54906f60504851538ba48e201445e83d510424e160c893851fad47868f08fa1117947861be91e110424e2637d934d87b210128f0c38d06fa152401081910df64e1c45582fd07924e248f0934d08114e267eb8804a70f1bec1be83d708094e161e58890819f1a540b080cea7070e1c8d8460b8962474c8ea46098c1214b43054f1f8bd63c7a3b7c76f0e9d1ca62e287289e7f106c79f520b8b1a482a9c0c5b10cb94dfe0e9857d0e254df6610821d1bb14dee1be8408a15f0954857825ea4a70b5c929537986a23e4a9bbc35106a627529bac2151cd94dce0b08f3c834f0f4c0d34fcb9f9602fa1e7c367079d4dc61f08ec6a6df076c0ec82569aab35541178d32a61331046188213183d47b609891ec82cb006c0108165019d4ba6716822b1c354ad69a58c32a47b0f34993522f80de05ca901c047084543560e681cb0a0614a486a4fe9841245d41038541001611ba7dac4c9210d3e3e243913a9e9b4c2407e4ba38ace41c2394c6210afa125c07286070ede1ca25a0c6590e012cfe1218fe8830f02340c34b39888a3e3a598c5c1209d2c9e6a58d35042e30220f2c1e50a5241b2582c9cb0a090dbe1b78ad98d3a0d220c3c50b0712061a550cf3d0036007c07d4a4d976a2ecc18f8ba293df2edc36c8bbe92e31a4483448af8db2124a456c6911ee91cae0aa9202865305fc57484630651021e4b8872b164e22b44578b25010e29341ef80ee810f2cfc0438b3115b227bc5828aa1028e047c5a08381167204c491e4b3989ce112c272816d0ce62ce420c92e8960b1cac5938087166222b44578971160a27bc81f8a4d023e2d040a08d91870601ec0d64b058e562c9c5828a4d1b220f7c9814d9192e22c14526872b164e22b445780eb1fe22c944e54b05810e2cc47a6808716620d6c6c883f48e57021c5988b051f6a2d040438b31076a1b249178a4d267227bc4b886df0bbe0fc41f9835b05762a8439592e7167d48be4b8808716622b647e789ee95b3451c56c4b05877a2c1284dc6c925593ed604381371661021e04383e5167e10a437d8b40810f0f94043840506fa426c5a040879f6a293404389ef07723f5c1e9922ea13710a459f45ab86fa141c348909b0d8619fc33e85ab25694db628386c29f6b25c41ec88ad115e2c940774acb8a0e4132043c971167e4db445688af070e3bec03dc50b018e0334565807b010e04fc0a98fb495972b2c0c3536d87ca10a45a0536b860e0ea2880d10122054da60ef81db06814d9e0d186cf07be0eba996c57d0b960ac49964bf980562fe2955c20922f64aaa9b2c5630bd94d8e99f865aa1233b9472e82b11c793cd61da933c8277054c09d8f348b930e0484840ff8b9203fa1d9c1df03ba0eca9b0c13103594d7e0aa8f3ca6bb05540e3535b823e24929acc2c112c94d5e412811f12092bee57d9357148a0ef451b535787760f0451c5355a37e23429a9c1571ef146062ad9180a6a32c2451d83c915f94d3e7d78f3d07c53ebe0ac815507c50f6e1ed8fae9f0716ec2dc86951f0548c60ac837b20163fcc77d84f524613abe7578e03042a38f29a6c1411df63fcc8cc8312a69708b41108dd8a4bf008c7b4925e8ec3183c84343658c824cfa156c3650ec20bb2127c179049d07fe01481ff055a323a127c03b049e042493952498ab644da0e4c2a70c0d049e0d181c92606050c9248127036602d4880534987b2065c7f09347836243cc0a1924897cf2f9c9428e40a68b0ed41de83f0a6870e040f48fef04ad4d06031820aa67f30b436591b6a67b0b041de83f2a6770e247ba533982aa4cde0a08f3587063ed2041c15701063cd2580c67f0ac61af23bac40d0ee91e86580832f07ce363207fc0ff0f414cd634886f4a66716047ac519f89b6137428f8521233d358e2d586f685671724159439d9aca36741c7839d1ac5458e29e85ba9acb0e3c1ca8d649f0b193c7c24f499e92079a87cd163191d35fe24b896099bb33746bf90f919d5337666e82ab056e352a66eccdf054e3372998cd730426353a997c015001a025298cc62122e534ae98c8033006e34aa98ccd25006a37da176c66705d901ce015931900e54cb60fe800504cd)))) (q (q (ReplayFast.packedGroup 6 0x139c09881ad01b612d44208dc2821f033c10687fb07aa40b444d40df8042037c10688b5019e19e4067820d255e414c44d40df8a92033c34f85390d02414c1ef8113082610547c680db1fe213dc281906b1f3a1c042fb86450c7e253423287b7205a228a06dc8a9205a200a010c0db01be083440c80210026006c00f810f102e033c7fd881b07a60dec90687b4821f037c1068819019e2a0434f85490a721a0206fc0cf041a20643f680130042007c00d819d205a426440b40db8226209425e80cf103e12ec239848f23da3e22067c317072e036c06f8875041a044c009801b108a1fec06788b507b21bec99a832121aa439c1b8838510ce20f4442910910420b7445c809b0539033e42287fb021e22e42838821019e230c44d93791109043e42287fb129a44bc2fb80d71156226c86081312262218a06fc20d10ea22ea06dc397062e043c40e80db111e044c10688bb22121a44966908911520ee499340db862e0e5c087881d041a044c41380db254e221206dc317072e043c413881d1f42044c88492cd0bca12d4239840b262a4a9c24588870f52220c0188c3b1e36037c06d818d1f95209e089881d041a230c7d088dd2212224c96680e11876021a40ec825022620742ff8812903b209c089881f104a1a4425d84b5082610544a6881d0c66141c2c58165011e11aa413c5450a82083440c861b2599043e1cb8317041a043c413880d1031209e089820d062e0e5c087880d104222ec45c912f01c22212087c821041a044c2fb8827021e207c4a6881c821f208408791d502261a44367888f0df24812087c1130bee20844a6810f1119209e45d894d11710e5e1cb8316901b1a4437c8262900b141c235460b87823f221cbc20d0fba1f3c1cb87e51f42044c25a84730fae182c3da87bf1003038483e92708c1708341c787ce872f044c3ee84b50a8a14e430e84d50bda3d921c9c20d0f9d0e3e34886f920d50c5e089820d11921fac18b8897071e23f4209801f0036182c81f810119ce106c1cb88f4871f035c070872b104d0c5e47e87eb072623d408984b510161fac10688c9062e238c1cb8fa911620e3c8604317822612d410688c9062e0e5e41387eb0226007c00d8897020203849538ce9099e241218bc3d11fba439406b83170bee3e721c9c8fd08960e3e098913111010c5e86b88fc841b0e3c106831707260e5c41387eb0dfa0f6461a4397871e0c5c08981910d92405c47e4393871e0c5c364811311fa20141c78317120a1b2408988fd08e6179429c85450bda1524106838d0042209c1ea83d905fa14548698393072e3a723dbc41310062004259867908363bc21cdc79d0f6d0e3e1c78113073641ec40688a887370e6c089838f117a235c406880291af08348c68fd907720d9c20082d110a50e6e1c788bd07361eba45ec20d062e0e342a48021248e0bf49c6438f871e1ed440884b9a48244c21c7c38f041a007c00d90f705ba12e2448c3d92605210600f801b020e03ea1c7c38f104a1b2425d84d78cf21b6a25dc5e5103d0e3e106801f003622f41ec9303071e0de420082d701f50e3e18b85390a8216e410683d91faa235c1c680210a920f5417e83e50826004c00d8891012a438c26b84bb10823ba474f838f1da9210655c92cf10812246106889107b20e34010854907aa0bf42a2801f04f208348ff91eb1cb1235e10684f71fa922f61068387870e227e1bd91b0841b22f410647fd8a124712106c317041a1ff444f880b1f9e209c99490531161227e44f890523921faa45ec1370419227e8fe88fc9123151429c85ec8ffb08343fe8317026e23d23fec7fd022644bc06b820d062e3d5444888b10776227c83c8826913f4d7c994880a912322449b988269123064498f88968ffb083418b86c9076a1b7433c88fc841b1f5c18b88bd11c6224410688d123e21ff44719053205a227a106c83f11c60834829889e917b1f5c45e88a70ff922f63eb8317117a237446a8413218e23447aa88e2917b187418b88e3022615142a088d508e640b444f88870c363f64895881b01ae22ae1f0932a912301ac40d48398a0e0e1484943999b3a35946c343218a8a1504906861a862f0c841cc83170f5e007c00d839b0f6a12e61ec80fb26050e6e7ec87be87330c8437d839906fa47721ccc545071a007c13c837d0a8a14e42f986910df60c5c2a4802108124e2420282dd07ae47048f581650a0e446c2688e631dae0e54750432186421f5c19081130732234425c838d0a8a007c1cd82791072177c932483991aa46fc82f439b8642235408988d11e7e23721ccc321071a044c2a285490042007c29c85071042237436488d50bda11cc86985e5101a206c067851505fa0e641cd82791ca1203636488058322405a35fcdab1ada0e546c5438782aa2a8218bc6bf100a20340a08387071a00842a4831d05fa06b40bf8313062e46643578408901b478c35fc6bf06421f5a049c0930b6a477a402c6bf1009202637d9334900b471c3e346bf8642044c9c188d50d92405c0c89339103510ae34892c88643044c40488052402051420a84db0a16471434883b50d92004c010801f00363e9440b83bb0dbe3f0c1f983f10ce60d341a786bf101a1be499d8825103a188c215920909de1444190839e900b202440281130fda06441df81bf01c21fca404c80502262114348838d0826) (q (ReplayFast.packedGroup 6 0x17c2691c3d31b692ba62b485b886df0f5c1b746e58d224db20a9c1531aaa35320a9c1531b2a08546a041538432088c69b412d8306054c90a4033806604b416882cb080a0f6448f83d3127606441eb8939080a0ee478b439d9ed6078a096c12d07390e661cc834087fb403496682f10733160c1cc412d87fa04b21e4c521066104b601982d105963b2c9188efb1fe605047f185f5050e48845748313242a005c096903701310a261448ff307390a26144856b0df60ff437286810d9619ac37b42898dca09fc145828907fa00cc16882d305960f2413f82890d3a00cc34b9123051644021e4c31b0076422437b85210d96448c691919d0791348e1b7815902f631c67c591708dcb0a2c16582d305a200cc144827f1df6457437283fd24860f2618d803b012a01541a4910124d2448a1cec2d10596242416582d10792247c49b839d1fb224ea1cec2d1059620a47d0839d12710f2616882cb00660f5449c9389073b40b44a24079862648540d8801700f10e66104820b0d3a4a0a192c399073a31c41c88d5e83c30c040d6403387fe0fe46da8dab05960b441b383e51bb62a246f08a1b07922a2c92d917b1ab60c946c5830105fe348c6a380331ed607826f0c82d07d64d226edc939078e0f3448f90dd1275372617c86709b8f0e0404890669833138436d4afb89b221a240fcafb103e30641e383cd14a1306660c8a46987f35a461f8dc691ef23dc9bb8ada9b8f0d6c1a789f09b0b141c34886f920ad068e1ef81a29aff187c8b94d7b8c3e41126b6c0b501f535a66b489bb187e270a6b4cd6915320d6455b4d6986a230fc5514d658dee191c3784d598aae08c46474d49814e085c133473d804a1cf2673c10521d932c60ee92fb234132be02d8f5e870f0e1c63f4cad847e4512638c39d1b09310636586cd1f7243c2550caa1186530de7ec8b10986b105401087b7104e18542574bf9a22e259a007c00f01312fbe8c4860495432a8471b4b7d934e0ef44d14b279c3a0adc73c4ab9844a39da550c2311bb12a1e2ad8f490bcd2a0626e9166945f0e347a2490188b228ba47fc2ab058d23de1af9377138d23a636c8bee91af087c44348bd843e4b0444348b5802a0eaa458c55f03cd227e11e91708a5b14b4899489b8db22e1244bc2a122b11d4643a82a7043a1d42449c5230a2e06ca447c21b063e2a62446c6510bd9221e2bd9304910b00fc8d648838a46145c0d84875854e2df226dc57f09b5219e35b8a9a89b7137426d85632139214e2e7861a907b04347a04241848245b2303c57d22a61d1430347278e861c9c072483181624b7a413c01b003e03e2409c4c313151bb627f86ed094d1fce3f98ccb1de6121c77a47f38fe63c0c2428cd28fe7120c2448ccc8fdb02d407c473f995e1cfc65847bfa5620f8a39fc483195901d601481e1230a01d20ffc57d03fd1cae01481e084cf172c158915f0e7e099a394c051056e028c39441a38346425a1f5c02107d61cac26687be8e571fb41f5c827110e1efc29c85451126008420b84151062204c0798f91095e12a444685f7096220f444785ed23fa18cc31a888503461cac1ef8867039e1fcc6d88445028a0fac0b94831911e14e42a288930f7e209c4438831111a13140108417082a47f42f285ed110a36fc42984af0bee18d420d8867882a008420b84af0bca104c77a850f0dd20fa46d848538042035c2528c3b259a220a418c021082e407c06b8eef187622144148882904f1efc29c88930042105c20a88270996129c44784c31b8a1b94374923b1ec9209e44687bf0a7215144498021082e105444785ed104e179425384af021a0c846e786fb2531209e2fb85391126223c26291290bca18cc31a92630b220aec44b88311f42209a420c1e924d920f60108417082a476c44985e5111d209e00f83ab245a214a410c7d70fca0b043df481f95f64d4240ec02f2301206e1558d7e8eef00dc3bb436f82b20dba40cc6ff23b1205e0338bf89007040c949476188f21d823fdc247231d1ea620b87a888fb0a3488e40b9817211f23f6d1cf00411ede8e880208f534acc01047778ac21ddc0e844bb8ab6323a237c0c121964922060c02f090e0302229cdf1044a375a113cb2708a6089c6994453843a086c9844227844e3532205c40b08a62a1c11a8233186d114e2058c311c3608dc716440b8816114c10e821f18a1114e2058c41044a39b2205c21b0446088462543cf88160f3c6f0821b0446379a205c40b25d2089c1178e208817375c6ea82351bb50f3e109821926e90e5e62982171be50e4e0ee800d003e02d423743879b7e12246db43859e2a0dc62ad913e8643372419086230c4e371a190cd7d0c3e35ea18bcc97194e0adc63842dd9baa37a415b8cf081c7014405f80e30e461c6a16cc2d91ab20a846a442d9854e0a6c6b4420d8d56114a089cd4f1ae60a9c6d3410f8cf2299206fcff10a063e7206dc1e91e8d0086010810e819f19e43544021819e008408980df0cf2152434f85390d020f941e78f89026206b405e82d901b5044e44f80df07ca033c08987dd041a11cc7c48131126a06b405e848f0bca3d3c214410f821e008408f80ce821f033c010806b0fad037e01080cf00d60e4a010c02101be0e1c087429d8d120524277420d896a1f72087c10f0cf2033a087c10f07a21524067869f0a721a0487283d50226) (ReplayFast.packedGroup 6 0x4ad47135155a2aa085c9a58deca2ab308410a8c4e9d8f45547638ead042a37ea673c05d19cd44de33e8fb89d8f455411182191bd916562bd85570b2a43a489b4aa19d8e2a82379cf290de545664068e5120913b1e7638219044a3082763cdfb18b2085c71b4e3b9c763b1c37a84f52509455e90b84c92641455671b8dd9045e389a878c217188541162eb8f3b237209e2819c015001a026a4a1c9432066261a337c9cb1e79073e4e581ce820302d40e2810084af095c2c1926c874f0e9c33782fc8cc7198c12f4fd1807a4672062c129068d030e2be90448007030c00180c49c7713ec29086ee8d9b1b3c3668fd121e208141f14e3389e613d42c4909e995f02d46574d279c7638cc2708d268133026404e850b26a517762e285dca2a7087c619514f8e8e4cb2260c4c105420a7c6885139a272308411b8dfaa27308ac1148c58a2674df41148213186544be2bc857d1c6d447624a8602a237156c89c8370a22f10fc212402b888a00aa885c3711eae23fa884c5d7214b09f485250e380a6438a3c7c2130ab64c64153878f0f261d0478a914f000212ea865c05d1ad91e2e24a90ca805700ac2aa91690f16455a19cc3390a0921d639d877b22011d5624187768e8b1d5447f41c990ea1d140e451018c3e455287ec02521cf3dbc95e91688ee700c4242877301891c9e05188d700a21c9a871c10b0131411e2bf824d208d11de28c847682f305e40d650dd822a136286ac2191dbd40ce1f29032a19710fc2694cb1901a184430686cf1f82484478f8cb0a18f18544064ee1807249ca45ac8b520953b4e7698ee1198142fe59291a4a16724a44ad80e1130902de2ea85db016e09e2858c2bb0c72163c01950a3969601ac528509d8cf22d2a331c0390cc5425e10e8ddca1270b4c8fa507d94520b045195079878228a2835c2131c05418e0f6834a8d071a0c834505f81ae416a82bc5cb009e15f4158904583fa1d143024ee189123b82179c16103420bca81bc9e9083627aa819c2bd12c540461df8fc49f6f1be47db4e619cc226220e4c57d039137261a490fc9aff154c6bf4c3f87ca30fa433c3ff10cd11be051846e9ab308949864a8180523562368c6d11b9115962b28a809fd3155c983476189921d827dcc6110c1a1854010854e85f7442c17d412795e6049a74fce9f25e516ae37d85aa9f6f0d249b14d638d22358a060c0a301813ece0ed8fe89af715e46bd460f823e241a303c35306be26922eec497056e181a1d9c2f7033d0c36307826d0bb909761d9825d0b520c3269dc415082e34ea658c299052a07cc135826d19613e2e43592a89f0307a47b04f6b8bca27aa7afcfc10b913d6e30a91b69e930e047ba4f418d2a0db43604049809211a2798c35b057a0fda76bc4a9004137862f28de08d273b5c18a4449897e1122347c6930d1e3c7a796c2bd13ad38a60fc8e2890830b3c42044318b5e141c7d941518e0e1dfc0a8843109dd3c3e20d848c9e17294c20d8a549de30f0c8134ee983d246ec76bd06306253a862828f8b2681348669086389d3f076c0ec82549d3b081412b4a7f8c2a29fa736d2a51335398e1e082bd25e139869ac899c869714cc2d4926c868b259415e894485e70d2c1b4834505e6097a72cc69d07c2470a68ecd1d1b3e13846d446f38de63946366930a986b30d47ce4e4d9a063edc7264e2d87be3ca2593cb271a0538868358c3587be140c4cc437786ee471c57745a583f2326a2cdc41718690b6e1b686f90d7a166c2d28c2d1fa21a6200cc01903b600440ec8f2d04ae0b6c04b45438a7e150a6f8c2c10586286a6f4cfd12091379e16089568a87150c30d4de1898618d26edc3531f2536c659e8dc08bbb11e42ee4daf846e40ca6cac509011e4b1a420c5b11081361e6e7828b190935d63168dbc9abf1a4489391b48a4f149429383ac85e70bcc0db45f18c2a17c26aac6fd1a45310662090b287df0ed41f74d418df225c269dc4af004134de34886f684bb09748bb82589a473fc4281906a986308646184d1f851e0622607c4870e7d17c607984cd09563f9c29392fc8b7314741d8457389e613d42c444c19cb60aac68044218a32147405d4349882a105c253802083eb42fc0fa430d8b3e153a170c015001a133c04d42898982106c24942838d2a0d22124c4fd09f60d1211dc5330841069e1e98d9d07a60a0c6d8830d07a60b8469d828906f2363c20082cb047609241888d51181e347c0bf816b034e0c1c4e38531863e361a170c3d305c236721cec03308010b861e982831b62156c144821107390a261e982831b623e841448d3b0ae635d41708d231b3a100437e834d0b7236bc3168ac50db21a943448531010d16e61e98d230dfa36741418db10b72159418642e1842608ac11482e08ae70f4c1448d3b1a460ffc6c78573006606222b9c22f042a08b4170cdaf1aa245b4607428987a60a0c6d882891b3a0b8413d936b061b1b646d942e18512348c37e83d31b3a0a0c6d88fa105c21b646d9857326d649bc787428987a610041e98d9d050636c436c830d1b650a0e1e985f1051234ec141828d22010a262f88d230dfa0f4c7d08d371b5e158c144840106f216e67d083d30b723d6c34d908885130a241ff8f811b1e08546a84d3787a617c46ce8d3707fe35d41158557073b0f941c6839c9a6f363c200822f051117c61e98db50dfa))) (q (q (ReplayFast.packedGroup 6 0x101c1dc81911fae41ec4db41ed8a6a07b488043fb87f644c4068839b04220b4c1bd81e106160c3c8f9828f05c317a42f582d301a24a0400e87b70dfa43ec8998f43022e0b8413c43fb86fa0e6c169836706f60fec226893312e61acc48e444d8dfa101c1dc844d124a241c49181f91dc1113637e8407077206447eb890d2602243a1ffc30b05310fee1cd836706f60b4c00e891112fe1bf46c18daf12cd0e6e1be839a87a31bec7f0439b889a0e6c1ea801d06f23b2c1fd8ac3158a2ab4424884b1546130c54a83c707b244346d690e107a24c0a1fdc39b1d9611341fd8903120a44344ce43fb87363b2c1bd8379089a0fec1ff82d121e90ffe1ec801d260649cc4bf8f190a06140427b930321c20f5480086f50d96394486d82fd2436469475143fb87360de422683d5003a0fec1ff930308fe0344898830b219111fe4bf897312ca3ecc793444d87361134019801d08fe0e6c1bc844d07aa0d347fc8938889b0e6c00e844d05a211fe068913106164324448444d87ca113422fc429132911361a680ce87a303d426a439b86ce0e6a1d7c42916a90e6e1bd8379003a0d341cd83af05a20344898830b23e60a3c2ef85d502620f444f8901b149d0f4609883d1075e034422f844d136205c4033930b022d113606881910d66270c50b86c908fe13a44cc9207262211c406b811700ce11342c88a0f203e284c80b8a14889b035c319844d0bee126c50792a9142911fe35988a513c50f464fe901b14b50ebe4bf897320f624ca1cdc37b06f200741a684b91ff2021c4b3892503221b2433c91e11fee3e24634847f0bc6145482a86db20521a1434381350b8e20cc3ba408b8116045c09084cb23510a161cd8285263a425a1cdc2851856084c61c4285989a4c746f5415fa00641a200ec01d07a20de41ea815f05090bfe7658fdb0a0213f427b8fdd07a22bcc0938b05019606b2142cfdb07a24394579921306f21b3c7d091e91aaa348c00682ff1d9607844e580d102064a6c1cd401d86ce0df400e83f9033a1b3c8f483af03c209b4852401d803a48041bc8939033a0de41e986cf23d24aac20383af06060bfc0f086fd050a021c90290f11f2e360200ed2010d060de4816920b07a61b3c95581a7080e1bf400e902f879a2592341c34d205e0fe41ff82d3006647fc043837b13e21a0c88951ffa05e00cc16983e506f647ec4d891ff13c540be817920181a207848f4502f86f20dec817899f136a47fc4db502f86f60de41e986cf2556243c1e9837b205d47ee867907388522842817c3e5123a24344838917240241cc214401d94ea293c8178a42801b007c00a800d003a47ea905cfa1144e2a548ff8aa29a470ffc6915205857e255a900c3cd03f24c4a8ffc3cd034d05660ac869d1d420dba60bcc0d182e1b6460951fb95e6497a8fcc14702e547d60a3816c801f005c00751f18d12482a8f0c9b7019f163c0674feb8bca3faa8c5c1df03b21a4a0c2c58b030919ee8c5812c8bc719ec2f151df8cfe0c6a8ebc4d10241408e0ef902288af1aac22b4e29898a164431b4d8b878e38a2541cd9b1b160c7c6ad42d985b22a0a70dc2bf03f20d5c70d4e8b8c3e3a2a8e7c1df0a7607642a591598d020c528abc53f0476448a880c5eb23ad41468bd91950cb9333e6678cb30d42335a6d7cdaf15d913063d184c0a05f0afc81750418ce64afa793c2bf078e3c9a7e8c0df20824d9a2cac2190b293e6e0889156824b064c0924ee186b241423cfc35b0f3d1b4e37c9158805708dc01542038aa64402080c05b0201058e0b18202861b1b4c186423d847a3f42081c1031dc13b5e08881031dae0334063866e80f324d403c412d9f3604b239ec2250e7907fe10b81fe95a31b447f786c09333130c509415fa2ea081c0af89988dff12fc4c046eb84160d02173c6ff0b91049617381248b5b0e0433f85ac8d9b2bbc37c86910702473c8e685b1259219fc5688c410dd61b328eec3c515910ab61cf814b055a43ba8e7c5b1239d47661e292dc8eff0afc8e841518efe1a340a851d58ce643ba16dc6f906da1a7416d8f99243d0ff61ee83fc889f01bc2628591089d474625e85ff0c6d473e1b4869d0df217247d8801915a219f433f859b1f721b3482451cd8df217228e4c3e11f194546804895a9c6732a47198e969d0b0d544b44e3389123a12366c6cd1c650dce90f91510189060e0ac837303054716596835515611e7e0b3879f06aa2cca8e1cab700d628828e0c9a900d6281a820d04121c9414634490508c1f183c48e51bf81ae4a7a8ddc79f1ad121d62ab8875150146c60148231230f111c8c38a808673130c4c14337866e0ce28d2c991097e265a8d0c4bf096a2d82402c80509a1449e27984ff224d467608193209daf105420b8ed6a26717540ee900304c63d1284fced11a5a3b8a376c4a70dda10e484f50f1a66234e27c1d0f12266387211fc23f0ad239367c19194898345d48bd84c11c9944e689c8de3188608c473b519982ce01c28c7c2ab18053e0e2c0916b00c63e0a15bc2b70b8a030a8c4c503244946161b8804f230d1d5673984430ea935661b890e91ab101c6014807106e13de602a8f78a1e344cc8788de2a3032c4c0fc8b2ca2ef085c62e4d2d89c234b27c1c0611f0545ce18886bca2cf160c8bd820b22bf005453e83aa85c73eac88142df85be03441715155a2aa) (ReplayFast.packedGroup 6 0x52416b80cd145a203c51a84511452398c0c440cd8f6e437c2f8851b019a418442f40cd835a03340638b31139619bc7d6819f1fe2035c1dc82e515c22b8c82d84e906550b5e0ad80692652430409882d7146621ec572887705fb0f7c7d642d782b601a499490c102624de416b85c1035a0fac564884f0766413a16bc15b00d24de451442cb864e1a2c177425b899e4b6a125c5750ae20c6a0adc4d504b62b3c0ad824b231a0f2c97c425ba05a092a0adc24b09aa40b45158acf1faa0f640ad930320ba1b2419282fd0cda19e49568d6b072236ca125c3f9049628ac56d885b10ae065c1ec83d1268d092e1fc83e5049604c412d86fb06fa4e24165840905ae248212dca3510fa22041ec8fad12a9092e0a483f909ca139c0b7816d069a0d540c4824b146a0f642e4424b8ce6019c20c86fb20ce4e2440c8dab081216b435e8a3114661b641258b3f0886096a1fcc4d50b5641ec57386fb15920f344a58db526f60b5e1fc82d72156366a2d5c4d521422b3a26ac4d50b563e841e98fd1146916ae26a85ab026224d40d680bd1f423d3c57b8af9098617942499085183116ae26a85ab20360d540c48fa107a6172692989548b573e8456d44d5a48224d40d680bd205a19e456a8f4f010e4b9c2fc44b995aa2b4c915841b200e12fc4578d9e83e307c48ef448d897e106c23cc0bf0919117e25584ad08f213fc21c8fc10809116e59285c102c2057482144518df2172440685ad226d0f1e7d0837d078d0b2e1658068889b0d6c1fa440587022b42201c6730db23482200c3df1fa10f1e28591e3028219ec7f942d185760b4417f439da5f22b321cdc45108b614121bcc1dd21750dbe1b78e871d221884749436f86de18ac3128e9486df3a2c74442ff9df218a43178f0885a3189c3188efe836f322c6fe84871bf1059638e80c08117019c019c13123e9007600e803305a2496404541598b0645148b88116811700cc00e808b07b22c0a045c03305a2007404586fb081103260a3816d00ce46fc08b409d83d20be417b81b725c1022e0ac808b00660b4400e840108121b9c37483d7073a02741dc913102620344940850d164a04f40b2839b019105961bc8a7314ea29b479f8a70819305941b7408b80660b4400e840108121ba41eb839d013a44c406880c9011602447c0811681170344940808b077204c409e82ff06f229d44d88a4f1486289c53983550e050de61e3814f06f2019c08b80d703810f1e5838b291fb227c21bcc14f06f2278c4fe931714290de63598378873b12e4019439b83d21a0a1b7c86b022e44940bb8059205612ba17fcf8b05cf0084265834882b3451c019409d80660b440ac4083904e34ea019c01d0066424c04140338106027401983d5003a0f5c37d8809080617dc15d89311bc224b2041c09d010600cc1ea893285c3034c95d409d806600741eb809d05971bec202409d806620a404e808312fe036e7ec8964813b020c01992471239020e0418033003a0f944d9845e8107187404184d90d3e00cc00e83d70802036c165858f0b7e0b9c04e82e106c23ae4628806f10250b9e92380328107007401983d708020b2c04182e101b619e484a42e180660f5c00e84010c3a444485885e5122d0a2614491ed08950b4e09a81330e0d04b680390410895036e00e839c8067007401986fb269a04b44928fa10df6036c48781a792ce48cc8c6412d806604b47d086fb01b600749a681a712460b8449582ff05a64b6448f81e905ce21042d886930612184433181af20910bfe01986fb025a00749a681a712460b84495869112624b6448f85ad236a2bec49642e18f6a1ec437d869110721b947d885ab123e162c498877f125d069e09681490df63e841f286b30f9e1f2c3e687c912b22fe47eb818d031e070491e80dd12f616ac4bb806d0e0e1da41db8daa825b3e8437d80db003a4d3492a890681b700742858efb02821024143812c819f38c461c822d1bb900ce00e91cf01b60f940d3819707b20b847ea90e103963b2c20084f709fa0aec1658033250a033c1b7801d080200cc4b987eb12ca0bfc226897e86df00742008033032e072c76590e113e2202c88889e303f20bfc07a897f078e135471f40cf86de0d84067845e86df41cc8fd858f0fee275c8e880f513d9069e1b7893306de25cc06d836f123a1acc4bf902f034d0dbe06d836f073640b4492439b873640b404389570cf23f6484a8967006605621b7c907121e0dbc92a439b803a1bf4737436f87ca0dbc0ac91fb0065036e77d81411fe617d41cd80da8d07455c341439b803a0b2c143812d242a142400740db803a3bec0a08ff3249a200c2fa8fe307ca479c20483b90dfa1ba41cd81e901b6455c936439ba2de1a141cd8cdd160d0e6e4bf89330322053c549839a8d0b1a143438925245225b237ac5e50db51a1e344845f0cf21a1c352922906ae247a343c9411c36257a342c93b0e5e259a341d26d0b6e1e5c93545c78db234c224dcfed24d911fe18d812b062911361aa8d8a880f085461543fba59a451450c43c99c223b041168c6486df00745754159803a49fa041c36f010614248ad83c902b10e6e736896486f347d452d401d803a0e6c170c2d321ed007600e839b07f60de4169913101a20dec0f0830b061e47cc1708d1e803b0fec1cd8379123e0de400e893b0dfa0d9c1bd837905a6)) (q (ReplayFast.packedGroup 6 0x6c15d8de08157006c00e8349021a34ea049c507203e0424963401b8a72023c2a285ed003a00240688efb003a002406882950156024c05687a101aa023c01080130a8214e400d81a5041616ec04d92a108160c8442340d5811e007401085410a0e132c8e982e7208a1a4437487e0815b01a404788dd0bca2352055c01d001203441ff81ac8127007400480d1035a0a646be8da501260fb41858d968127104c6dc8069003a023c01088dd11aa130c1c384cb26a9023e3db801d811e007403480210a92153429c86f91eb63ee4367933507721f5c3e79329231a1f1c9b887b4811f023c00ec01d0f5d023e3ee80690fae1f9404791fd0f9d023e03487d70fca20a43e383511f260faa00ec01d1df5007e14a8008803b008420a84170036007c42280f9095e166c04787a90706471c0a080d509b2024c00e86e90651007600e859b05be1a442a0801b041e02ac93e906905020c6c3d086af079e20fa055c5410036083c1f58545003e09e440f8e4f1c3e0abc682408f904201a600e800880230a5c004c00900221fbc3f8890b011e275433c80ad138e40ec957818900d2494c592910d07a602aa056c7ef0fe2116c41489a1139248a44e7408f801200443f787f11216023c18e845b270e20a44d08069139206448088fa5077e1b241da8fc3240e3bbc1d0839f02961b7c05680cd853e45f43ad82ec811f002400887ef0fe2242c4e3808f00d22c948868fa10157268483d89c8811f002400889c7011e27241da8fc307763ff41f98673069e06248e68e9a811f1a4400480110d9e10044d083c31e36144428989cf0156274c2f2808f0ce61bd2055cf5b138a48f44e8408fa04e130c0c4848b07023dd420d89cc802305040d680bd00221ee43dd808f129e02ac4aa8f7d26720f1c5778949124201a44a98f1b098a1444787895081570044047894f1eaa2542047c5092116402c0c48949011e1cbc4aa408f8f721eec99c83c715de24840348ef112a50046055808f0a76152c008814124ba41dc1c186808023151c008853b10da1094438841b200e17cc6cf86d91b7102ae29c85450026104c01087b723d617bc6ca88731b72106c437408f8156139c09881ad1b22229c0c480cd00d23f0c047815b200e2bdc570903b00d640fc4148a2a811f1424047923482b72b7c57a903f00d628c2066c8a7031202ac27381311b2206b405e87c1246e12e481d8af7200e2bd2055c1410cf219cc0d680ab15ee229c066907702fe0c6c1258af5022211f468e84bf0b8d0336453818906d60dec56d80691cc62b32055c38300f50026004882901550026055800900d20f5c0ad80cd12964e1c57380690cf20d9c929920d031242541d7415b8156002403483d707aa24849c38a350cf20d9c929920d0312425451940cd9fb24e1c1ce40098012056c055918d20a6204400483b521de19cc0ad8ff5069a02ac8c6902306be0fcc06683e520a628d4366907c819b056c004818906b63fd2004c15b001206241ad903907e90026066815b0156252c8d981471fae07040c7818d00120fd415d8ac900d62b9c9388add15c62b9426686f90b621982004c3e500d62b9c0dc886310be0c743668ae515920b041f2806b15ce218c42f81b90d9a2b942f1814710c2217493880dd15c61b1c56f84c500da1c1c38580090e1e1e4c38682e9033e17ec2fe92c30e26139c80386db0cd205ac6bf8fe4833f3784570415b82b60efc8ee415b877202ac06683bd1f4e28a2066c0ab20a628b2055c15b019a07d4165828503ea056c03480ab078641e2055c0cd02b60a140ce81f500d24304098902d035a03540a4835102e60e340cf81d307ea3eec4aa818905ae3c6c61d80ab031e075a16bc45120f90a160ad81f5019a0a14165c0692652252a142c15b03ea0334816894700d24de44aa838f12a507d64a480cd82b601a40b380cd03ea2b3c5638ad523fa4d141da808711ee09de37c8daa83eb03342008a2b028e056c13b8fd70382063c0fa427780d20ee47e89019145507d606b80cd10ae056c034827709ce0a1456b82cb15b607d41fa83f306b61b640c48451010e12f431a85ff158d0b2e034806b237a28ac0a28ff0850b2b542258ad314fe4aa40438ac70bee0b046f04277819a215c42a885910b6056c0348131026a0bf4515814700d63f5c56d851103ea0fd41ad818908a2021c563927101ba2b5c16986c70e3e2b4c05f84c5214e2b520facac710ae0af4160818908a2021a066c15b00d205241a8817321824ca406683c31e3630ec1fa818f03ea074c0ebc27701c9074e0e981d7064d09de43c937910a103960268133004e0524169870f0e4a1d7c07282a505960cb2072c743009a039414284ef065a10b413b42858ebe1d0c345868d05de0c9c13bc21d03f907d60ad80692652033478d818b033e40b43db80aa833f077c0ee885f0d9e0ec2055c15b00d20d440a481731876013478d818f03160f0c1fa81b9218204c40558ae710ba218434886f905a61b34964874b0312146c29086cb035e42f411b8c2d04ee399a055c069078630ec78d818f06a205240b9804d07ea43040998027033e1b3c15d804d00ce2b3442688510df211448db82d3031218348bd874b046e087414280ab1c9238642b481f4833f0fd473182a503120cb419384510d16075c177887f203903360ad8069265240b4860813106a2) (ReplayFast.packedGroup 6 0x9cc06a43758b460dd2314c629226919b61528726881300dc971430d83ba10220f8c47d061905361c081f0824b0534092440183be19b414a43f988a210021ecc3f907b119ee4cd92f5126516e628d85b88cdf46ec61f8d690f3e281a2f8c1e9053109d613a85f08cd72a9c1da8aae8cd319ac3404663975e2ec436c8ba88a57148428f852b11d22f72330c053011d003e795800f1b91188e17386d083d7034c0f582988bf3050c09e80228beb0bc41c545f3827a050c047452f87660a542d4865e85d31d1c3ab82e905d6001c29782688be302c402e80228a572fb429544098afe10222a2c2f10a8917be78a84ba8bd707dc5f345e987564bfa2e4c5c90c5218bc78845c99e06188c782437586ea3a721e3c2cb25a60f1a2cace050b2a3baa2e3ce0b088a30a22dbc9810836260a2d6c2cb04c516567208595198916ae22085550ee5018e03190fe8b4b1be41e3459ba2c2323a2cbc50b1f3d154e01d91cb22490e861d084c3130d0e8619c8b66873f24747ad923e83af075c844414b8df23d42066c6f90c2a4dc2057c6c9202206441df84a321a243bc9038fa51dde0e7c1d080af029603322a7c0ad126d1526374916686df154c2bd82250b2d0bfe1de8fc485a30dbc168862d05fd0fae0758420813b246c2a489af20a6021c4f080ad0b8202744fd86c90b3628442a78807010604c42258f8907d6283450b80eb0842139c27286df0ce610642448dc713821e8c2d2459b8a9226bc0cb891b015a06ca2a7c069140a0ed44fd809d80d228144148087013a3fec50b454d8262020a04ec069140a20a404389e10a9226bc9b3826d04d6068c4038e6313820e0404e891a8a9315240348a11140a047c50b891b0106278409883c509ce112c1f983f10ce6283415e834d115a27022a4c069140a284408f8a170d22246c1da89fb1052020c043813113c2398c273844b138219cc7a48a0c88532d9c2148b6e80134a8c0044545a4ce0022170c2e10011027604e800886f30de400441ed83da00222a0d063001114e68648008801b003400441a5834a00221e9c3d300110c36186800889df4a2400443cb87960022274cd8700110ece1d9800884e309c4004437b86f6002226ad14700110bee17d8008898b394c00444b9a2f20022252cecb00110a36146800883d707ac004428185020022143c28700110a2e145800881a7034c004427b84f6002213fc27f001109f613e800884db09b4004426f84de0022065c0cb001107a60f4800888fb17a400442d585aa0022167c2cf00110a6614c800885270a4c004445f8bd600220f9c1f300110a3e1478008859b0b34004426b84d6002222dcee9001110b60ef81d902820e0c189407b9df60e0c03d43e587ca4ce41f2924d0e010f961f2841780d2298a20ac829010d0f9620a882307ca1c040a08931070601ec0d6441587ca4ce438044138b022ba2205c741229d06a60d581a88813175c14a40138026117a203c01308b510160098b3085c3004c170409d802602721bcc01306f103d600980f482bf004c0af42db80260b6a200c0130d990ffe009840486e7004c1b943f980261bb21f5c013217d0f66009910e818b004c06243d7802619ba0e7c013039d0f560098de887a7004c65843d180263d7a179c01305e50976009825c8797004c34743c9802645221e3c01318810ece0098f1e875f004c435439d8026272a03dc01300f50e5e009933e870f004c6b1436580260d921bec01326910dee0099342824f004c09342fb80260bea1b5c01326450d9e009904e8693004c74f4343802642a2094c01302510cb60098fee8657004c7b440ef802603ba194c01306850c9600990808643004c84742fd80262bba176c0130f050b9e0098fc0827f004c09f42d7802630b2165c01320050abe0098f36852f004c79142958026153a011c01300450a461e48291045e08c46294291a02637ca142cb2f23a22bf2125c0870bca2cb2102c43f0b7507d61a082050731075e79486910e01067e00989cb1e31062601482172309033e06783970442101a0bfc4450e79056e367906081f34a0400440d585220022068ce5f001102b60688008815714cc883409381ca30ea047c01303ba42b2041d131001100860a3801d86a205ca009c0130042105c034801d11c6235433c900711a21e94034801d0026238c33c88d50a9214e434085450bda1c047d188dc803b0fac00e8083011e19e401092af115204dc96888ba811f00740418021082e023c7da86791f864abc80388b9259a228a047c01d0c2a008200ec545011e17dc00980690e0214e42f680830a921a040108413023e024c00e88fb104a3bdc78984831e0e129471081371185024e1608f351bb6378445d8a7d1151023e69d8349002601a438085390a8a17b404185490d0200842a0808f01e6132c2db93570cf2264a047c01300d2020c38085390a8a17b42a486811a76209c33c81371e26023c71688ba811f17943f24083802601a401084130a8a14e447e808f0bda1c0448288690bca0b0477a841b23fa378447a88c90bee132c7168082811f004c3db87ea803b004c33c890480370ee4378869d103d004e00980ab0bee007400d82bb011e024c47288fb223238a442182cd23d618d2049c013082e007420a80210036448404780ad11de4d842254013803600740108013082e024a056c0ab0bee))))) (q (q (q (ReplayFast.packedGroup 6 0x124637c86910262112c4c08d85061e3ec219cc49d131225a43e9833905fa4ce44c38929092214aa19cc49d131225a403c8149067204c4273816f09ca05b4339834d05d21064033893d20ce16da19cc49d13121f4c27d897506721b8427e898708a2104a19cc9890ce6135c4c4867312d201e40a4893d05d248bc0b7898109c236144c3852b0daa260c19c850e8a571b7c27ec5e5130513ee4b48079029243bc33984d7127a0ba491789811b0a261c869898289af0e040f4831a893f489c49e449d830a49044b4902d18d21cbc03c84190b6e4a3449e44918a26454220fc691159506164c38185083e260a0c2c69f0e0219e44c38f890262138c53e841912d21a2478e90cf23e21a943518079127a26041a68184883f17944ba86c909ad012625f893e807b00f402444139b561be41c5866f1b190a0e1b6828288231b0c18786ba881f37e432c8e02873f326c65f85dd1979088e111823918350df603c835b06a224e2174ce8500f10a7613982678bae173c06a40798f5601e4174829d04ce244a14ec29d12222434174837d073e0ed415e890923aa47321cfc90d053a0bfc488437d922224341de8ac11f890a7617480790d220e3c7ce809d158217dc14e42e985d201a448942e9923a01e43d582e906e74d9c1ef812707260bae06981ac85d304dc488407980d2244c483890d0c1e0ba404e8ac12022244448b85e50c46246456e8de1069a17dc96684a5121e30ec731828901ae242448a924503d2116c4568519061201e2174c0691226183c483811f0df236ac1da89110d9e3d6c1cf92e4853b378448b428d80a6008a140c5231ef20aba11ec3b5124d033606680690faa08f408f87e8847b08f43d3840d08220bf43ed87e30bca130c245423d847a1f1406687ad081a103c20886b30f9a0a743f48fa10faa4bac8608131035a1f6c05e84910db2138a11ec0cd0822481c11e40cd819a1f7c3d9840f05021eb4146935e850301a43ea80cd0fbe1ecc207841105021f8c25e849d093e17dc06b8c3511561f3499487c4850303343ef840f05020a3606b905b0fb50a0603487d50f660a043e6932926e61f12140c40f071e28643f4829d0f89033606687e9081a31a2066c7b3019a1f543d382678df60df2066c7b326721eb43de82670f8a03343f18f3507b61f32133d32926f21f341c787e2849307a4096423d90521f3211ac57511060c44368823d13de220c1858311047a09242ef85230a2e099c11a8233043614ac3318581113e226c5c44267847a07a40348883060a0c4418585230a4213ec1338ab10bca1b1c55a828110ca2e641d891ab154a2f8c1ca8bca84cf220c1858311047a09241f68b9c84932f3436c8bd6847b1b440f4806911060c14188830b09f613f411e834704ce2e6489e8bdf17e62ef45e983ed049221948d5823504662fb48b68b8684931b441338b99227a2ef4441830b17a62f7c1f6831117e613ec27e8305047a0d1c12481e900d215245f8828d235608d42098bec851b1b441338b99227a2ef4441830b17a62f7c1f68305047a13ec27e834703d201a418884f10d821684999889f172e2e1c15582331519099e441830b060a08f418e86d103e60c4421f828d04ce2e6a146cbbf17722edc5d98bbd0cce15741ca828d05d20bac5c687710e1a029c018841f0e9a12141348bc11776170c446426791060c14185823d03d20c445ce84fb063a01a402281d909e20fb41338bcb178e0a341b986c1178a08d48d5437384c213ec27e83470a46147c26f84db0b022f247ac85cb01760dcc314426787da0e541748766847b1b440f981e900d2220c182831106160764291852104ce2e641d8823d051a2f7c5f98bbd17a62f1c1f683950d9a42745908bed0b420c7c8cf917b0cc5099e36881e900d2220c182830b227a2f7c5de8bd3178e0fb4133888f175d099e27c84f1232a45bc235423d83b2220c022830b06220c140f486d104ce098427c84f1232a08f2314cb81172a08cc85c423d88d6119435081410479099e03484fb09e2099c3608629028219ba314c4fb09e21b04290852304c20ec45e68bb517ae2f445e18ba7072a087c33c8aac84cf098400f806909b6099c2318629171e2ed45e78bd717862e9c5ea80a7081a157433385cb26fe1d3c44b46298c521b9437686f117151b96290852304c20ec45d98a4d072a1b92378c5210a4609841d883ed0dda2e945d58bad072a12145a246ed87da0a6c10d8a8c8c532edc5e68b9117522f845ed821b0c51099e37886ed176e2e445d48b8504ce2f82378cb8f176a2e9c5c18bd504cf029c10e82668ddb01a437685210a4609841d883950de20fb452686e48de32a945908a4d063e08cc5bf46ed97662e045d28bc907da1d42372ca9716420d6c0a089e48da30a1c44946cd87da08d455246cb8196008a363c6c709122fa436c8bd88d8f2e4436c8b928d43148c28f84df00fe042c347c0bb00451a360f082e28d1701fc2d1c50d1ef10e7676785a31d4d0e4e7908393073914c66cb8d570442304a020c045008206b2191c3230a611a1e2ad8d4f1b4e43e4671406589e613dc03246858cae193414c44a786b648ba1eccf5b0a4a1be430a8fb707b2129a341cf5b0a4a1be430a84cd23b63edc1ecd12707b1188e23984b51001168e3508ec88a97152c311427583b609d20f6c2cf03d91506167854084e7) (q (ReplayFast.packedGroup 6 0x4fe8ba92f707f639448364139853200ac081806901aa09846d280f70ab604bc36981391cf2310c0ff831d071619bc26241398272316c15389368273187402780b91b4d04be14c80d506b2185414e80fd21da0f7c005839281ef18747018de31842013c05c8dff0dd237d4151854e8173171434340858b8a15f42f3878d0c09000630280010bde1e6a031cee51a2a38f4028c051056d00ae3448063059e0d6406a80b300560a74367808503d6067404b80f7029602e42b88ce31b5219e433d40f78dd236aa05ccdab059e00ac14e8359216a18fc05c857706120c0c2a28256817342d417c8fb8812f0f7c0e740858c1a03f407b83df0c7e16a40af402b8d12018c16780d5012e03dc32f802b01660d64108861d1b4a07ac269843f010a02e422c80e9025e37ec6798745040504be0978d0f22163162097c55b0b8a15e410187850f0e1df43998605227e463a074cde31cee21d462140b9887e369405c8de31ce639dc0e890e9040502e62e280e9055602e46fd857917de080a074c0e919e503de8ce832c81d343ac68740b99f7a1cec3bd82031b45021621f82111dba39e46ff80b9233a021422c8d1100463b4423f81d1048a1cc471c8741110d02e66ff821104b2316c13a83710052344439c871922d1025e0158689059e03541ac80630b660d0c26980b91746025c5f08ee31da206a469640978d1216cc1678ba300c6035405c83590686084430e8da5012e367c2418da0812f171404b8e01174237dc0d484e11a49025e2ad85e70f263c5425d81d11a562f640d4408184f20b2c7ce402b859e00ac37c938080570b3c06a8689016600ac06f926f04f100ae03182cf01aa1a240f580b306b249bc13c823b0ae200ac27884df09ba2f942b280230a5e49d4269402b8d9e018c16780d50d1202e496680fd042206a407492390056091c7a34063859e03dc53f86150d120d6406a80b30102025c968806321123ca427f869b0d2e12b494a931b052a194c293854106062bc2031c68901ee020406a835914fe185403184ff0d361a5c373931b052a16a40cc40638166025c9688615101a29fc1318063095a4a5432985190a3e096412f812f00c2141449a817d0a1904be107853320e200aa031c6150166025c13183a3074a4b44279850109f210e421d8063215e09642d48653095607241bc40978c2a09e42ed85d9263612ac27f843b0dde14ac329825904be0ccc94e408181aa02cc53f8615007201a404082790bb6176498d84f309fe13e421d852b0352025c0c1934e810303541ac86150272094c32e808107460c04844893509fe146494a4081833a18544068a7f216a04bc373802300b2020494a851f0b4504be00b8097027e04ba09cc1f10d9e4b4430a880d14fe150416585ad0dee0e8c18a83130d0214fc9368653095a372421d8139012d03de34480b1059e0d6406a80f703da4a3c14682f7034507b6968836b059e3d840f6825886d71b3c88a83df25ed07b60f886cf016218542cf85a906d60b2c14a86531f3a1bdc7a683a50746072628c90051d8503de16780d500d21a2405886151ca2176c07b880310623d3412c86530f7e1bca07bc2cf01aa4c2c29e85db1ca207b430a80f720da083c30a80f70ec2170c16780d50da60d6424a8689042218746d281eb01ea109426f926f0c1206a41bf809704b21a8435186531cf63b9462e81c91c791a8e62b8ed91c6a072473a46a18d421a94351909e8d4b1d546f146a38392349a350cc5b186630846218c5509061e3a344c2cf05311a1e15380c2844b19bc1c58cab1c4e313c7568eab044a121c4a04663856224da314c2ab126d18065b4806b14bd01260248940898f111c31284b104fa09fc0db8dfd1afe131c3bc87948b9b11cc24780bf0e3e054430085cc8c13176493781a90635114e216807a8447088c61284531862307a229c23108a514b664c8e2b091238ba0fec04f053614b40fe4025814e00922dfc2cd04bd0a3601c80b105190ad615a8f7b092e1dbc304457f8afe41142df46218146166e017859a8c1f0db417382f5062917ae01491868b7714ec2a385ed06b114de29b853f0b7516562f585948bbb3de401145c9929a435c58880e114b916865a38a6114063f6458a4549964a03ba074cda51a7234ac34340e781ce0014074452b84f20eac866450f913e3d6408b44fd96fa26a227dcaa513762a347ec8a2088f71cfc2428c0f1d69088e612822f04450f4623d8022865b432c12c42f385e618ac3128e1285e7383430f8e0e84cf07a41c082cd04ce00240ee82f307b6068c12b82f906590bce0f48691059a099c14e82f307021be42d8861126de0f42179c267070244a49b28fed16021ba4179926c852f412c1f08161052d10862e0819707ae388c1b384210365135e95091d680c7018c2824025804a02fa24fc10f14be401c52e449da3022ac2149c0b501620a4a015cd9f1b4e30346d18d730056338a248c5c91d2e3a643108e8e886b0ee4198881e816f0a3c05b829880eb111403a435983b2077406a435793060d641ab898886b3260c4b487d305fa01e40a48491086a26046c283590cfa19fc0d78fb9236d10d63e982fd00f225a480392d90ce6473449e43598fa60bf403c86f90d22361428385af1f6219f433f8571069a3ee41ea817300ce10d21abc9690d1219e480389810d4a0d641ab849f00f1) (ReplayFast.packedGroup 6 0x33cc6ff82b5092e037c6ef405180a2018c62d8c0318ae17142bc82b5092e30f4301827d0f3205945fb406384622a0439d877b00c6344468684470405018e118804d00c617ac76c406395021cc43be8231057617142bc860505720fcc49e40518ab6343c76e8ed50b8a0ad472b827d197603042438674801f00ac028800f0df238f403b916f1f0e4bbc139400f8056003c02b808522b601d2007c06300a2002c6d28e3d1bb233fc37e80b11c3a08ac71b863f0ca6003c71c881b1c6902c671e861d1536191c5a08e371c7238d42bc85c5056a125c70b860304fa1e640b28c9a80c70144005802b0c3a369403180770c8e1bf437c8b41010a33fc71c8e3501ee0ad413e8e16810b45bc8b8869d0a6614fc2c380851aca14840588c71066e0cf48ac40b180ae02c411d882a816300ec0bd8094810b0ccc19d915880ef2f9471e915d22de015c8b882411c76196c34e8587067e0ccc19d8505062605ec2a9406380a200ac0318e3d22de3e1c53e827280c70a6401c8051001600ac04b807519fe018c70e4075a2de3e1c966827280c724dc15582a91c723b348b78f8707ba09ca028c00b0c3a369403a8063053200e403b8097010a00040288da68003344468185c50afa02e41538000812f1be414c806901aa02cc1ac800b0056185414e819d012e338c859867b0103047c48f407780c6002c0158e7b1a2a0a9449b406383ee002c30e8da500ee02047018d1500c63b7c324857b1db611bc660910901fe3972040c07703ee002c015861d1b4a191c37e86f9168202042bd80850162344476c846f073e09f407f8e5a816317140288d0d1f1e31cc13e86631a01021667980511bfd01d603a80770186191c03b80c30df2002c30e8da500d22d040408219081e33cc6ff82b50e52377c13e8c8a8103343c76e8ed50e520ad465d827d1cad01de005861d1b4a195432b86431dca345476d8729056a060a03ac04900ea18fc02480750ca607dc005861d1b4a003c03b8de3164e39e473a855b010a120c22e8e7280ef084c6798dff103637e203ad06b1cf5003e14c803906b2002c0158e45001d012688f8e77042637ea005c02b001601dc0fb80b100920a6406a829301023e0a024c00b00ee02c40fb802b0c3a3694034810300a601d424a812f0df220f432a80491d8e004407d87ed20da3bec1c5412f83ee380c7728eaf0272093c3cd8d2f1e2a1e42081c1f7154219548bb8e02816307dc30a80b10c8e190c061d0d51c0501de005802b00ee18548a28e3d0c8e02c614c919d1f0501de005802b00ee0a6406a829301023e0c999913880ef002c015861d1b4a030c034883d0092004407d812f1bb238e471a8c9b0b8a00bc2438a868093195408180b11541002e015861d1b4a002c03b80690092030c41e8655027e040c0588dd91c7238d471b8c33088e21d2058c0b122ea3d6496f8ce70c261494836413f9b4a004407d80f7025f45d483692f681ef376471c8e35027e326a061ce3d22ea01749b892870fda0042024c077001618746d28049018612c432c8657081e3b9462e8edf06e21cc439d877d0ef604e43c5836e8187012403b800b005618746d281990df219540be812f0b8a012c06182b102be103c6108dfb1bbe111c13e80f682bf171406182b1035230f413e815e8353156c2e280c3056201a40fb837103fe446c398831d0efa04e40d48e5504fa466411241a9896606220ccce031dca3b6c62e85c520ae3e3c0c1ce5d04fa3302097c04900ee002c30e8da5025e43b413e849502fa04e43cd87990e121d249968e551bbe395c6ac8c3c82fb37fc76c8edd1ab2316a097c04900ee002c30e8da5002235b424a80df025e1cc43be815f02723b646ac8edc8273171409c415f98b6315c5fb813f8b8a3e3a097c55b249244fc5fb40df881e30846ff84c71bf5012603b800b0056369406f840f1c0637fc25880490caa10fc0818dfb01ef06dc6bd40df80a601dc005802b0c3a369406f86591f363b940088cc10b8a35b489d84c91da600fc87140df80a607dc03b800b005618746d280df1db23b6c2e2857d0caa040c0088cb91ada492424a87310efa180a06fc05300ee002c01580f70caa040c00880b51ada1fb4024876101be09e2081d19d1006485c08185090f4a10cc23281550a3e0e6c3738f8c81ef18746d28be51dca196c2e28f8f1982467413e8803242e040c84885090ec2169c0aa882d0596413203bc00b0056369430a86470c8619248a28e031dbe3b6c71e8d5918ba01d68ce80531ada0042005c12f0016185414e903f01f9002e06a8077025e059c1498299005618746d2808101ee002c07e9287092a012c03a807118b501d62e2857d0172180c62183850f35002e06f80d500560a6414980810da604bc13c80750cbe488c284876121da002c02f921a80eb0a4c06a82791b4a00ac14c8077010203dc369812f02ce01d487684d3028247ba03ac5c30a6a0a6430e8da5092a1d8491190711f7a1cc43be8075027315f4301407598b63b74768804f00e903ee3678e5080ef04bc0b38293053203540158da50272020409f807681030d647cd919d251e485c32f87610b4e020203bc1391c7217146ec8e3d0c3a30cc1b8911b0e621ce43be871900e201dc02584bf01f638d424a8653225e180a09cc615228a46748768dd91866012c038412f81aa00ac09c812f1a9e))) (q (q (ReplayFast.packedGroup 6 0x2cdc9bc8b1a827301a436781b911ce2d8497782fd02962c6c59b83f914160ee47e482bd157504be0348b7116c2239c1df819123fa3f5c5bb82fd1415049e160908c8207012470e822b1bb103fe17386bc81f734e46b9829918f6192c31d8da31b4e155c1158fe921d23d72063c06915160ed454640c380d210aa059c2cd001209b41a44041810a135402080c701860d3405940f781f2033a06fcd850c22183417340c380d2279c1a680c31e5a0fd2063c06909aa031c4d280410fea15241dc89e7069a021406f9025010d037e03484d50082031c4d287f50a920ee44f3834d1fea037c4f240c780d21354020838b010a0d34063808701f603dc161831907ea020c1da83b90a92049c44c40fb80d2021c1a68a4705860fdc1da83f5148a0ee4034808703ae17dc6f08a4a818f031c1a680e9964a1704056808305aa04c409e80f902de03a401140f780d2170444e8083026217e40b780e9828a068206fcb250b8202b404182d50972078409e80f90b7209ac01140c7869a205405682d5018e2914067c6cf0d220f4c0a540c780d2291c9a28a36818701a45b989e6812f1c7c05f404180d2010426a8085012e291c4f3806b028e2ccc0598b2501862cac2838b2d018e130c25a8087165e16bc21892c722de15d40a940c780d213544f380850a9a05b42728067046608e420c825b010e092c31c40c380d213544f3808500de15348fa409780821354042809700ce030c4d2835b00de366c5cd8a49015a292c0d68c7902623e24273816f09ca293c3398145083212147ff820d1b25030e08f80c313e202b40d68131164a275c1e282bd07ea031c1f940c386b602ca05cc759035902ce2a6901a812f021426a80410166030c05c808302621394592811f13e21fd40638c0d13d640dc04b807f0bf1031e09e84e50832139c3fa83ed0db227ac81b8507012e17e47b9807f243611ac12d84b10b1618e40434097a372025a05cc4d50186047c4f8804118162e6c6cd8083026205dc27284e7206e19cc05c40c3810a0d6c8fc40b98a0e115c7bf40b3934a0d6c2a681748083462c03480411dae020c01d80ef08ee170426a91251f2204c404280b301723e2459990c5018502e60348085018e19bc86280b8818f019c0ba89eb13ae27b425a82bd1d56045473540b9810a0d6c4f583df05da27948fe8086816701a40208ed708ee170426a8083224a3e4401d8085017219bc86280c306b602ca061c0690262170457e85f90342140c273867310ca1b04043858b057e031a05cc06900823b5c23b85c109aa020c8928f9100ce04c40cb80b9165a2cbc4f38171028a13ac82f81c68173010476b808300ce04c426a8175016743cc2e083b50bf2279413583ea808301a404185c109aa0214059847701724c0c79e81170772140415d804105aa021c1038223019e162c38086af0dd20f7c257912324d2031c06183f4818f01a414240c386b63dac29840418172020c05981170082030613d84208173020c038c5c100e102ce2e080c70bf1025e4eb862313d902165448069153202cc50e811f154602e40428097136e4a7c41a80e1153e1a0c49c40b980d22a640598a1d023e2a8c4198837010e2a7454485e509860f141608097136e3f5c31a929f236614440c6818f0bfa17ec06e86db091e122c018903c816720d40588a9707be152449c40b180d22a641da86c901624ab455140b180d22a641da80b11f8a2a241608277010d02c60348a99077a2a2204bc453127102160348a99078a2a22040c06907c501de7598ebb09121cfa03ac51b243901c607585f880c712bc40240618a6a458a028c5b92205013621e850500c2162201ec3b90752207a015c55704320992007cefb0cdd002e00581e90001002e03482770c2a002c0159145001e00f4026823722a50136026821d1c7a18fc71b404d98ba18fc62c403d9cf63874621863f157100ae00586150c220004015863f0c8a1ba46b98da3046e087c01e82bd067201349b990b2809b33fc44f8c02807b07644b2895b0b26047c4ae8923007a07349af8197039e13dc280932f08d900ae00586150c22000473d8d150056013476f86411db6258425a895e809b08dc10f8c5d113e38f2005c00b1b5500ae152829f1c7a3974828915f22b5002e30a860d000218fc37186e90016451407e802b03aa4d9c49b893d128a24ec7c683bd00f20d7c7fa402b81fa007c985893d128a24dc0ce83ad1f1a0c1c2fa839d1cb20f0449c400f80a646746b6801e801724f44a28937023e247c9af93730cde0e2c49c83c11d4d00066d2802b0016003c13b8dab0dfa014414c80010c7e44e4069809680033694015800b001e09dc6d586fd00a21874031804d1a06300c114800119fe24dc038893d01022512038cc3511561302026c02b0016003c13b8dab0dfa36940288063053201d462d8e79009a08a42a78071127a2514154835f07e101d66d2802b0016003c13b8dab0dfa0144031855b0532035430e85c500ea197c89c8077227e1cc4399877d0ea623fc0748e77087e15e488e84d280ef18a462140758dfa0144031865300ea310c62b82ab103624dc2568f83087645aa03ac0b300ea153c49e82ab05720fca03ac229045a3e0c73591950ff61a74966852a80c7378c6798dff055624dc4b2895b22723e0c08f91951156248a028c61d1536191c5a08051081e) (ReplayFast.packedGroup 6 0x2b46d581311f1203ea082c2ff01c903ce07283bd0d920ed403d932907e61b747fa82bd0ce60d7c82980090162473459d407b811601ec4d5801914a6002407283b5265243bc524867305b603ca045c009035201ec04580f394da006452980b3826e0392045c009035200640728f8d23920ee4045815f16a5022e26a80091f1a0ee48e481a901ca26440a9896a8013039400480b316f6022c7fd808681670394004801916a2022c04380b326520272059c00900f64ce4535408b80f600248298a6a80f701a403d800900322d4407283bf231a027408f8b7b20220ed46708abd131e061c7d78d9c80f701ec045801912ed022e072801900f622dc0358b5305fa1a0c4fa812f028e49c4585407b81ca009e1da80ae8033039404580b30332009c00c8a6c804f0394059819900f6009c00c8b1e804f051c072819901e649c409790c701ca0f1494f80dd1fae063c0c688f111e6009c59d40f381ca051c93892d1025d02ce072807b0116002447588ed14d62c741e2929f1fae036406e818d082a009e01090c11cc6009c382407b811600240ad80b3013a29ac0798b7b00f6263a079c11f01c902ce0ad80e5011606740cc8019141e29b458f8b750c4604bc30a92d1167630ec06b81831321006600c80e481170f7c3678af30a9200244c780e50332052c4c84009816600244ae401385d6067a004c0e500264de400440138166004c04583df1f1a2452009c013125602ce059808b00260dcc07984d5135503ce059808b00260dcc51e800926f20392045c08b0012039407989f526f22c2a079c0130116294c9af8b0b01ae2d3425b812f01e625da059c08b02b622da045c0b30116041405980e500120eec4c8835307dd04160728105016600249949339122904160598013125502ce009817b0012187407280b311124de43ff935f1df604142dd40b381ca002499480b3064a020a059c0e523fa2822004c013001229244508373164603940048f3515fd004e0728009002625ac59a85e50986010430e8aff05822b7431c834d0325004e07281bd0166004c50789911de2229c55f401381ca04e416080b300260f0c004861d02ca282426185e515ba409c31c834d137a064e2c582cd04e207a424d416588a6004a09cc0b30026114c4ee40138166245428587d901ca187483d897712ba022c26c898b0c463bc40978de1127e30ec2fb80d7002502ce07283c31f920b044ae813901ca008403383c31f920b04161861d02ca2a3c138838103d249a4059416581ca128c585413981ca0f0c7e482c1037a2c7a004c0e50012047c07281390013002482981650012414c0bdc0e51e6a28f2004c31d01ca06540db88290011022e0c980e4801303945428069116e03940bd81cd13ea25dc004866b05861132004c0ad06da07a434982f5034a0b3400483750baa0b9c1bd8349011620aa0e6c4d512ed05ee07283f302f603920dbd011077e06441da86c914f20b0c8c682ad1f490656034861d01ca1c0453e8b5320220b0458f4193858225720bdc2c116150496307829481cb01a4092819701ca06c40d988cd027a10144c040e580d204948298b2b032e23345af817b025e46840c989ff205a2d9434881950bee435c06b81c7039613dc374898101ca03a4306834d07910656034812520a62cac0c989ff205a2d9428d91b701c9064e0348b5f02f604bc23991a10a36049446788cb02ce4d7c81f80d716222d0c82d84a1096e1b2421784990bee2d8c0ca8193236e2d947c4872d18d105ee034812502f627fc9af80f3130105ee034851b024a414c595902d16ca3d6c072412580d226040348a5d00d62d9446788cb08a627fc0a3812516c605ec5a1882916be41bc59585e516220f3480491b3038214440c6818f0dea0374247848b083a13843c0901b23ea1c541aa930e82f701a40358b6508a630dc4ff412580d229740358b6508a627fc841806914ba01ac5b288cd0d0604bc4068b5f0bee46842e440e580d22d7c5b185e520de233c46588cd130217048298b2b0a921a441b98b1116861b2437a85e3015a020c33b81310bf2049427280a1034203ac1f5841d09ee140413085cd025e3cbc2fb86e90c66162c2084019a5de0e3c0d481b70032431c0bd4019871a0f0c00c815b0d22203437c86830c1a184409782e70a960b5c35e834d07ea3c6c992923d03a6063c4ee888b0042039486041c9831e0394992401980d207242d8838100320fe20e4c3c300f224fc7e482bd12b906de4508451008225aa0d4c42d05f9066608f8138830713347f384ab0876146494b81b082fb01a453e92d10e01034e06986ca82f724ac09c812f14ce29b425a817b08a626ac860813109c23f1c0d6417b8a9a139a09cc1390cf24abc524813702cb20a4529413982723e348e4903f0772057e0af83b51ff62c8a0afc15f21362c8a0afc35307e1054e1a98ff482733fec8298138827f01a43808daa8017191c005413993d20d7c09f8b2307be228409c413f91423fd41dc81398a9225aa097c069027e04e45a7812f14d22d841ed8b3707be0e3c7c68b7716364de4505413f96f226342a68f88827304e45bc8069026e2d8209cc06916c204bc53488e72672282c9948b37080e2632097c06916c204e45a7811f025e2de209cc06916c204e408f8b78827304fc09c8a0a827f114c4c6413982722ddc0348b611052)) (q (ReplayFast.packedGroup 6 0x4bac01a80870732473400c4039828600e40d64035805a006434a815d06da47944148079231600d47e78147013224ec1ad84a71736406c00481310a0e06b4170809f01a50266016801923ca01e401a8fcf06da462c414800d06d625f495c81e923ca01e41b691b312f21bd40968182806b00b400c8829001a249c1da8dab0df224c479a8922803300b4000811f001a02f449386c900324ab2016c00d055a00b415884b506e20e1413a835708664b443d28615056a147c29283310ffa0ee48c68078805b0ac40168001030a0d5c00682ad105248a415a402d85621a4401682b7013220a41b682b50d9200d41bb850b054a434c37a867302a6100c19582aa806b003415688290069026601682b7001a0ab44148141006b0ad403c8fd903ed00b600682ad20f60c741ab82b1054a179419c800d055a053c1db81f70eda0f3439080350dae02642728493091600b405480be81330ac418e8357054a179400682ad0132123c2888f168133107424080bf014a145201ac5e509c61bd427380350a264a440e180d9017d025e8d986f4801b02c418e800d06ae0dc400680b1063a0d5c0c282b9267201e40a48099026a04cc1528325019a0ac42f280e9056a1b242f186f50cee1384249848b015211d40a8809681d31a4417b8357054a065c1ef81a30d9e4d9c84480e905f2175c15d910506560dec1554099a6721a4427284e70ce602641c9834d05d23dd4155409982de01e2006c0b10132003403c4013820a46da006d0c102624ca40cb81b10a3640b4000800d0f9625e40098f5b236e25ec082c5f701be0412009d329218204c409b800d832e06c428d83df02b60034009413792b24de44be40998162050404c8ffb0001026686f851702aa142c2cb8099030102c609b905301620e3c15b80871bce0f7c074896c8163414c09b8967267201e40e48087056e0ed48778673239a255c79880b083930adc1da933d12ad04de0009053056e1f0c09b837312cd02660bc803926be46740aa86910712107c04c40db8866002205ec0bd00f2056c4148373205a4d6a05ed03f1052009e7fd935a8033047c11e400b823e000600089330572002c013897e8017002c03c8a7b017a26740008933132e0ae44b28623133607c44b9800b00f205047318945059e07a4277837f06960c4c11d84008017000449982b90fce033400c897306a20f0c0058fd7203647e40e48fc880330f6c005c00101b624ca000c2b9001600040cb80bd133a0ed44bf83df26ce068c367909904da0be44b2910512e6182c1a8814905760d140b9806704b9002e00082b900f240fc1e94001817a267400c8973065a0004005432da39201e2000d0d10bbe02f44ce800105722594798832c803300644bf86c90685006615c903f12ca006403c43438dbe0ae4994807912ca0e3418e80bd133a177c0008efb03d20a1c4a28345098207e470e400b92fe29f400592cc817b02f430e82b904e60d0c53e897f1e6a259205ec61d01790f6e414897e865b07a44a241b7a0f606da05ec273133a3bec4cb832d017a17942748d8287a70ed44bf434392e601e415c899d26f22592195c21106560afc1a143c985ce0ffa1ddc5111e350eb61f6821b040501de23d807680d301a4300403d80d200f2007c069001d0ea603484fc874b01a427d43a180d2127a1cfc0690b410e76034849c85d301a4174439b80d210d21abc06906ad0ce60348338873301a4209418580d206121c9c0690b6d0e2e034866e870b01a437f41d780d2075a1bac06908510dc603483a0803701a400d436f80d2470a1b5c06907f10d9e03491c486b301a48e042df80d20b7a1a9c06921390d2603490a2868701a44a1410f80d2043a19fc069103d0cf603487be866f01a481a432d80d23982195c06912c50c9603487d0860f01a446c430380d2236a17fc06911c10bf603488de85ef01a43e942f580d22ac2176c06914bd0b5e0348b2c859701a45b342bd80d2234a15cc06913110ade0348968856b01a44ba42b180d2260a156c06912510aae034893c854b01a44c3429f80d22db214ec06916d50a4e0348a02851b01a4559428580d22d1a13bc06914c109d6034898484e701a4380426580d22ad2130c0691441096e0348ab684af01a4500424b80d2281a123c069137509060348b4a847301a4552422980d22d12112c06913e5087e03488b2842701a4584420d80d22c4a101c069151907fe0348b1683ef01a44ad41ef80d2276a0f6c06914c907ae0348a5083ab01a451d41cf80d226a20e6c069071506a60348b32833301a45b7419580d22d220c9c8310ae504a60ed928502523a820c3cdab1b3e31ec32586511b4616ac6d041838ce605ee7bb800882cb0afc2ff8de082bf008c195836704d602ea0a9c1e906d20c6a0a5c6e9073104e62348008825f0f1407084bd03824c7c2759064820b253400440fba10e0022074c0691bc217dc0eb40e59dc240c40f78aec816707a412f408b80d22c62005c63b0015020e00f828f00f715bc2f6401987823f32004c019011602cc4fa800900f6039445b80e916a603ec59190c10262020c4bb40fb87c203ce1b6832881d3006404580b313ea002403d80e506be03a44bb40b38d9203941da80f301f64ca436e86730166002458f82db15fd03ee04589dc81e703cc07283b50012022c08282bb057a26f448a81e90106) (ReplayFast.packedGroup 6 0x3e423b819707ae071c799932f206613dc0a2850302c2047423184cf012a09cc1c5826b002e39c204ac6c100e319fc18880a880ab04740004027801e06b401d813d06160a3c33080f9004e005402c805500ae0a642ea817900ea09e4881851700e2073434880cf0a0a4d9405486b90dde02ac24a808f99da372c6c18c850cda356a038d1030a2e06b418082e302f20db419a868b0001009e00781ad007604f4185828f0cc20a642ea817900ea11dc04a809b023a407c2678fed0c36009c0e682732561009e23b800f035a00ec09e830b051e19840bc809b012a407c08e84cf0532175407c8fed0c36057c15781b30a2e118c22a84610d3e0db40138f3d0a0a020419f86ad1dd639f477686270b29009e23b800f035a00ec09e830b051e19840bc809b012a407c08e84cf0532175407c85f91fda186c105815f0152154423180a1110a0d340338131028a05dc0dc8017004e01c46508c971912328c10c80c680e346446f28cf11baa00c4071402785ba464418b4017802e009c0ba809d048e017e4df91fd1371009e15f81710139005e0b8809d136a0b0c0f7400f801e024c07c81ad00e20002007c00f012603e40d6813d02860ebc000400f801e009c34680272206145c007809300ea06b409e814102860364047810100be03f400b88290399009e0078093035a0c2c29c401781f21a4428286b90a0e033c26b86ee801f009c0d6800f01b2005c14c83111b2e366436c8d8c801f06b40a18093004e0004090800f00ea033419b801f051e49842b791291fda3d646058d8d1a9a35c416c821d018d016e07c80b7060a02c2013c05b018a06b41a68143027a003c04980f9015e0ebc0408337004e32bc97b8539060a0d1a057c05b018a06b41a68143001e024c0668027851e007c2b7805b018a06b41a681410126009c8948fed1eb202ba066c0f9016a3d148a080b1060a0a6202dc0c500b606b41a68141001e024c06c85f300ba005c14c857505320c440498c170772035c11980cd07da36ac6d28c7b1b3e1ba4244811315210336123826102d2070200bd13d002d03160d68093018a033406c40c5812606b406280cd8be6170400040c580b6024c1a680cd018a08cc29c81f3003e177c013912905b2031c8688a8a819b024c06681ac80b730241a6800f0126016c0688d4b044203641d18d6f063e0f7404240d9835a0a3c182805081a306b402e82070be60cec028405b835a0d34049805b019b01747ac85f3003e009c7f6405b835a024c29c83051ade0d346048143001e03e46a5805b063e088404280cd05b235740a586a70471033605a914b03ca02c2062c0931812303460283ad054e0a6c60a914b180d02c60408337018902be16c80af181230341d68c04815f016c1198a1b15160e941f680ae80b735cc6a58221018d009e03a81ad002e0c1489e8051001e024c07c802701a6050c09e86510c7a0cf40e280f509a617040d085f8804f06b40a191ad002e0c1418880f9004e19c41d9859d099e0002013c4f509fe119a00bc1ad112605040078093051e17cc02f805b1e8a0e8c18a856b0152005c33485050a1a41640004017851e024c7a283a3062a15ac07b80a8801f005c00f800f051d005e0d681430162024c07c80b50be6067c00b400f8ade02c401380cd001e01ec89485d11a6d03360d680b101263e9c00b85f3003e0a3c7f683050dd502c6013809301f206b4066828f060a03640078fa7068202c48a285f901a2146c19840d9817a034e0908000819b06b40a187a1012604c407c80b50be6067c02e80b1060a0a641138f8908be169412d40bd803e0a3c328864d22e5009e00080270b8202f400b4027894a03e415781b30a3600040778121012606b42f9801f051e009c2878fd30b0a1bda013c1ad051e009c6c740bd8002048404981ad0b8202c41828299051e194431e86f2802f02c43d088930126016c02e80bd00022b6400b827306de39c4718821d18a502f605887a1035a224c049805d017a0c148068538817b003c00bc017035a0c1414783a70532177c049805b00be01743488f510a0a1ad4283879d006b00d413240b18002024c02e834105c6010419f8d8f06463542049c117000101e61e786a706dd01260e69122807b02b4000403580120a2417a402d8092040c71b4027860a0c2c1a0803c8033133c00440139f2202b423b400d8d5e09ca005c4450011000601a802d001a004c492800b003200d4009800d124a0004013808700f23f5c28887c3101a431c06f85f712de48240044079806a004c013808700320ee46a04027806a004c016800d124a492c0008035001a004c49291b312da179436d8673004d006601a800d002624940d380008027004c000802d06a2033453c8020802701e4367800d0f62006449680931262431c009892e81270034000802d06a23e4c4914079800200b40069329124d009e049800180f2009c04c8000804f00d40068027005902a614c927b051d027e1da90d0813310b499b8efb0276055c0694093805a02641da80350126027c043896712ae00644b68623218e25ba04fc099005a0ed40668020812700b41da80cd013e00861a883c31e2e3f248608021031e074c049409f805a002c016803512ae0f146f3816707ea25b41a6837d0bca0a2445680088133026404f8035005a47644ab409fa5d600b204cc167005a)))) (q (q (ReplayFast.packedGroup 6 0x1ac000406389aa000202fc11b00010166234800900be018c02c8c4880c711042238c4680bf11a40048e871896110c740405b9dfa11147794057888a18e2005c4690015012603291890d8101161b6804187ba4da434e8a7d259a0bc47df82730bae0db40fa927707920ff2009cc9118de235c643400d815a170403a81ad001a0b5406380f90bf203ac0d0811d0a0649840d2400d815a06b42e0800d01d6027c056800d035a17042f985c1015a003407580490359003600980c9015a06b4022801301920b340068197015a06cc0d685c100820fac024c09b002100360cb80ad00ea3cf428180490dde09cc00980c90a0213dc9ae81ad08ee170400686c500ae0464232912480af04540314041815a065c0d690531e7a140428181cb07be004c06485c1059a081c02480750dde016c13f81dd04e613dc2fc80a104de010436083011d860a542bb8419015a06b409884e4808302b40d6814300ea3cf4281801301920b3402486ef20a601042e082070576065c0e583df26ba04c42c588672432448c18a853705ca10fc0478067022a017c02b807706aa0334132407780ee0e74068405780ae027202fc0c100be0d3c03b80d103f2277a060c35102e9017e02f809c811f004c06482cd20a601042e082070576065c0e583df07724d7405681190962030404e805700be0d3c06881f9011e2762068cc991bae207471740c19f9203040ff82cb04ca07e41aa852c81833f2431c80c1019b080c8e8828c81830d5419385e50739023e1da91fd22aa3aa43bb8dec80b714fc2c488672245012600980c9032e072c1ef8f3d0a0613dc9ae9053015a06b437480ab0a86030489480111e760c34208823b0091004e0cb81cb07be3cf428084f726ba414c05681ad08ee004c25484af0012480c37486190c2e023c86e80c101a20b34066801103ba0b9c02d40c1815a06b4022c1d9008a0302068c197015a072c23b8f3d0a0212bc37484a90026023c86e82bb0c3217dc25881ad240600241ef83b90a0613dc9ae905302620b34066801100b610447cc858b069a0fd431b80cf88960b2a02dc38b039a15fc02d40cd8012357c2de838b039a016a047c197039602b423b8f3d0a0212bc374801320a6170494e8495018e099c1389279011d032605691f7018f02b400740c583da3f6412540698a4a184427991db00d2064c03a40bd8d7a19fc07f860d07a902de2c081db051e0a642ea8563024902c60ce83b0815f47d412b409f83b217e204dc5f90a76151c07c82d50bd902561b683b926d20ca409883a90d2a025452c84e50832026c50f831906b6113c36c817502de002403381450a0e3ffc1418ea1070e136c5e9409b9eee3c2a04ac36d07724da419483bd077e29048fe8a3e80f3027c52c406183d2003a02dceb718a5016673f84451d0d00d62358008804f30346d184451b3d005e14c856b0151003e01381ad001e00ec07c813d0282005c029866124e617e404d828f01b203ac1888305006a1a9c02c85072041016635f8348806b06b4007803b01f2005c029813d0cc2007c147814124e617e4075857501b201d4098803504e618ec1cd805900d603241ac805b13f901660d681310282003c01d801724e604f433080d901f2014c2fc80eb006a09cc147857500ce016402d8f8914b5016e00f83b5030d01661ac836f03da0d840ba4035801e06b401d813d002e198414780530aea0504939810b0136141c01a84ff0d56119201ac00f035a050401d801700a6026c28380f9027a198400f828f0ade08d418892730bf203ac06c80d7004e019c03a81310d82219422b823f225205141cd803480af091c149825702ca07ba01ac01f051e15bc89482d9006a07044d18a1b06b605d201ac1d5019207ba00bc001006a005c030805904e6009c00781ad007603e41578057023a4a2c03c83050282148c0ce819b0a3a01d402d83410129016e02b803b00b50166030800f035a00ec07c8035055e015c0138059015e0c44182901515060102057c19d0a46147403a80b680b300d40ce85230a3a01d405b80f9035a003c01d803500c21a4414086b1055e01fc02c811d00ea11dc18281f31e4a1344034c321095d018603086f9023a018401a819d0a46147403a8069016d018601a800f035a00ec07c82af00fe005c0a0802700ce04c403086a7015d01860d68141006a148c007803b01f20abc345807f002e009c03381310dce1e840574035823a005c0d68141004e003c03381310366145c01a8553099e018434580af0f421b9c35340af86b247d41d04061801e06b408e8141006a154c02c8057004e03e405e806100d20a64342863d0baa0f2c2c480fe80d306b401380f906220d9435e40618df200d608e81ad0282009c007803b00ea11dc034807100c21af434886c109e64314283801500ae134425786170dd21e840578299079e177c01a40af80f6469c295801e80c3118c030809b09a24d9402c84af208e0a62034c11d035a003c4808017028204f4013803b00ea03e423b928b04e61a9c1ba80690bca02c40af80ae816309cc35380690bca0dbc945805700b201fc03c800909a207cc2c884af22523c32057c6a706de01a407c80952562056403c8311060a07cc34c8341225202c400f832104de459c05585ed1d8a38cc10d8e4a812b020419f838b1d61005e0d68141004e003c01d80670262) (q (ReplayFast.packedGroup 6 0x31fc6d08dc1003634fc14c802f012e36dc0e885610e661d4c16382c9054e0fb46a982451b25006e89e824d00350266074801c812f15b404380d30122022488b40958c5e35d2047cd67072a3622034c03d0531015e3ae8c76808b0844043403981ea003a00dc2d10cbe007200cc03d0072003403481ad02620064033817523ea0d6c0f54019807a00e4108800f035a04c415d800d00360064034816701320d6c0228a4509ce19cc04a83f4808b01a401c835b007a02e201cc039007a01a40228019035a04c402b901b23ea019c04c808d81e2024c06b83e7253d015e006844b14a9011600c808f01220e040324039803220ec00d80850d2a0574034800d143e0114033803923ea01e409881ad01ea2aa40468fde808b01a400c801b010a1a5411c836d001a287c01e81ad001e04c415d80e9203647d400e8a8b078a476494f80d7000212c402b403980ce00e414091f5026206b40d880cb0a2e177200dc00d008a087c00d801900d207ac1b5823906aa47e403380988037011400c801d0452179404c828900d2019c0488f950471006604b80bd023e025c00c804516510066006801914b6025c58783c5003604c4034814716ae231480d862302da0d6c5ad8067155a07040ae814301ae112c06d80c102c60f44254401b80322c3c006801914b6025c1e28069028e2d5c3118b5b0382035c00d9257003a185408284aa8033025c08f8069012e003400d801d2482495c52a835f013a02cc52b80e9007a006406185f721b2403c06b84eb24a2017a061c09d00360074006809714724904074803d035e0e6c198835d143e0da40f480b7249d02ce06d80c714ed0276034809d012f02cc120401b8c3a1a7400d80bd04e6047c5ab85e50986373c8da856d0ad636ec6e984e1012d02f60068a5b01674904037409780d2047c0a3861d203605b41a6835b00ce2ab409f806507da41d200dc069048200340f5861d04e6490405981b10a36006c1148353012d02ce0c5852900363f5a04ec35f1fee19e463484ed16721aa2046c03f019901a603189f70166089408f89fd044a01144f286950372027400e87f90df2023416d89d9072e46dc33e867f06da188c05e86c300d227e204ec225013a27e400689a7025e276204ec0b3044a27dc06185f7013a3782061c225023e27f4067804513ca0db496a89f71b9a06fc06b80e1025a11240f480c281c3036c06084ac819f089408f89fd13ee01144f2836d0d2a179426185110a26122c37a86df1ac219cc03c817b08060b0c4dc40c38b2226e2059c00d134d027616089d880af05ac27284e708061b6402b8078813302cc04c801d0426018c112800d03d6051c10f929f03760cfc288815d22560a14061809d01de03b42fc82eb0045030e25880c11fd608a2059c099042600340f580d701c20a1400e809d018208a42f28288813b00f40004099842600340f58063044a087c04c809d253e03841ec8284813b0ee4079833e8133041400c822925960a12032c0f10165011601e800d1df6011404c811f13fa231c0324099808a003404c4045801a00f477d831d035a01d409890c1134e139c3398691018627dc00e8ef113720e04022409994b619e49578a5a810f00f4007406f807a06b2036c1e9029a02a2032c02114b5002603c80db001101160f4812d00f2023c360401d801a0074037804500ca0662022c09900de007404e806d010e01140ca8fd903fd01b603781ff00de027400e8147060e0c0c1e69009253e14440c6818f01ba033c03c806d05961c1c25f841b0e3e11e2067c01d00de02741e6929f01ba035c91e829d2012063c28891b30d6606541838303019e04c409a82d30e3e1da4165803d017e0edc9628cb519821b7428c86e909c2374425540cf803a01bc04e81470d2205bc273834d06aa19cc3608265019e023a083c0db0951000608c800081830304000401980320002048c091000101fe03f8000820b13340004103820e0002080c10d000103f6085800081ef045400040f582220002044c089000103c6166800080fb01f400040ef81e20002076c0ed000103ae0848000801b003400040e985aa0002072c1db052d030e37c80c281c708740fe40df95e60f1a068ca7d0bd1033621f8422801311b400440c988ca0022063c4c9001103062658008816f16cc004409181220022056c463001101fe03f8008813f10dc00440798a0e0022037c06f010e0074032807904e629f49768b5c80f301bc043801d013202747e78829256e01bc043801d00023f3c4148b55015a01e40988fd7253e062c288818f036a146458680d7026a230445f80010c4603745ac82d3203e1c7c246800880f3051c80d816d06b6019c04f8aaa80df000403c835100dd01e600e8001015a128c0a783c307760fd485b82bb09aa027461d817301ae019c08d84b10042103447c8f0109c50076000801d00df135404e401d816e002403c8087082e00740378a2514de3d5453a8381049102de20b8079010e018c04e8a410c160f0473182bb144a000413881e901ca02b400b80a914ea15b46e3401d8292007203cc0c104e6011420b80c107ca027400080b700f2177c1388a251e622902060cdab016f105c1da882914b1027e1b681e90b7e0b3405b825480b7016c630409b8c3a09ca047c5b500110236308860d05ce0b6a03bc08d000101ae0f4926c80cb) (ReplayFast.packedGroup 6 0x2aa06dc02f0aae079c39c872101f2000a014c11d02ae12c42c58cd10332155c8c191911a36001407591b1005103262238138805703242c584190962110409c8555023a055c3b980db04fa09ec6698cd11926457464e821903a21cec3bd802b0d3e026a06dc0c902ae05642aa84410ee600f465240c9888215540ac811d04fe1d743b98ca70eba44f413f858b083212c4220813902b2046c08b814901b6032403c8151013648e47128ca91bd608642428776822f046c22084b10266052408b8106834315b40ad419f807a04da061c5f708e203ea00ec0c3003902de05b801c833b124400e415582aa00720a9c153003901b6036801c805300a400e40b181620072020c041003901c6038801c802f005c00e40a981520072041c083003905960b2801c833706dc00e4127824e007203dc07b00390666179801c815702ac00e414b829600720a4c1490039065e778801c832b1bd400e4193851200720c5d1d9003906266f0801c830f483c00e41438286007209fc13f003906166f8801c83074de400e41819e6a0072094c129003905f6813801c82f3466c00e417795ba007208dc11b003905d6953801c822b045400e4173988a00720b8c4b7003905be8fe801c82db453400e4105820a00720b5c5fd003905a6313801c82cf163c00e4163858600720b0c62d0039057e2f2801c82bb178400e415b9e7200720acc6310039055e315801c823b189400e40f989860072076c633003903a631a801c81af164400e40d58b1a007204dc09b003902f62ff801c81330afc00e40618582007202ac639003901161848018803b007404c800d01f200f40d6806105320a3c25291ad008a17e42f980b300aa04d404080e91c0a3b9c66280bd1a2d011604c8299001e011403e80d5012a01740494061807a0264030401d807a026400785f1007a01d404c800f0d3a03b406b811d003a01540f4800a81f300f407c409f879a4c9200ec037003900d604f8034816f0e3405b41558c3a08120a9c61d22c901b630e806c81631874617401981620062020c0190c3a010206cc0d9003101c630e8070802f187400b40a98c3a02a2041c61d010501ee30e807a82a305f400c414f871a0e9206fc38d073d02ae30e80aa803b007406f8018829b0b8c00c414b803218740eb41498c3a214a0a3c15b003105161bc80188287187411f413f8c3a0b7a09dc38d116904de8818018826b0e3419f4133871a452a097c38d224504b64b88018825318749b2412584c60062090c2fb00310476930801c823718747f64119a346006208bc38d0bb5045630e92688227484400c411190520062086d0990031042e7d58018821329f400c41058c3a3d2a079c38d075503be367801881db11f400e40e98ca20072070c38d04f1035e22f801c81ab193400e40d3833a0062067c3a3003102061c68080819711145fe40c78522088c35881288187368c6b986271b4d02f62b09182817309b400c40b7a41e0e92059c26b003102767d48018812f00f40d681310832139204ac259001d023e157868e808b01f406940438b72006201bc3dd003100a6633862b18c5002e1c685388003371400d808f1ace010c022800b00021cc43a380371b2600a483f915d007a37040d68f7b049e33a2014c0371b2600a435b8272806f000439887470016010c022801b011e34fc6b3822f042a36f46a9915d1d7a37047bd8ce88003023c69f8001081236da005c043008a0844014808f1a7e00046db80370036359c608800b042e02e41168d5319d2364c2c086b71f0a3d9c6df8dc311621cc43a382b30ff636b2021c01b1ace368404a80431af236c40478d3f000236dc00d81d10e621d1c6b3840b1ef6354c6748ebd01d6002a021c08f00360aec01e828e8053023c69f80011b6e006c6b3861d01d201146bc80d503a21cc43be80291b7a371431d8dc10542172c2bc86048053023c00d80e901aa192c6e24001812e159c00d808f1a7e2e7c22e8c11000203540088dbf0086445c6e286550052393404e4029811e006c00080d5012e34fc22e8c11005236fc2ad81e70e621d1c3a08d671b42084412882431b26354c100840b1b61000604b8567011e006c000864f051e021c0219117016d000604b845d1822159c00d808f1a7e359c6d080bd051631fc053800119d202e475e872b1aa61cc46a487471b8202cc1c88b3c817b006c04791af051d025e00d808f1a7e36f404b8d7901aa0a3c2b68043222e43ac6e28dc10c7644a204bc08f0036025c008856d218606b2059c2690b8617b204bc0e9051636fc00e8dbd0c3e370459e801b1ace368404ac3b9072249f400c408f812a0a1c00d8da1035a0c14047805180a20062005cdbd1822002c6db409583d2021a00dc03d18fe006c04a8d3f012e09fc0228d7900aa034c29c8087071a450c39b876b016636f43138dc1071a36847b68b3c816736841298f531b25025e00d80951a7e00f463f8dbf0532025c608800119d202e492487390e4200f463f80b3000502e610b82311aa63af46de40b39eca006a04ec1891aa5000606b8000812f006c04a803d053236fc63f8d3f005e03ac67480a322c2006c04a8d3f0ab600f463f802f03cd025601e827b227a35e40698dbf010e093404a401b803a006c0748d788037006c01e82bb010e07a415d801d053218ec6e2401b807a0aec0698045010e))) (q (q (ReplayFast.packedGroup 6 0x3e4023815f0016006c0278f1b07861444289817d09161b6c3398a9503d20c6c27081412182278a027c04f0036002c583404f8136042200dc00901f2011c04d815f02ee018407480550bee162c084801a8057057c07c806101d205ac02a83c51e2e398c2888513031e122c24786db0062157405f871f0f12106c2cc401b824a1a6c01e8efb071603c4035400b823e0026006815f00121b240b7810f0db500260058009013600f477d89a3205a042451b400b8012003452140098012011c00681ed00c626c40c18a4f03020102004c00d008e026c004816f009d00260af80f900ae011c04d800904c2002c2fb80ed0b160192005c09b01f200240af805704c2011c01e80f10016006c0328053023600aa02bc09902ce0152029c0c104ee11cc05e8171091e43f4635404f81f2057c0308127007a05e40c480550bee162c0b3804f1df60104303404f82e63afc07880c11445011e1a68043008e00fc03081890bee0fd41dc814a808f011c025808a808f011c025c0f902be44b2023c15f001a03e40f68175053e064c0608000808705bc021800d0d92011c33c8194808f018c062404382de010c33c808a80871b240ca403f82de0444006803d1df600fc0218a37205a290c1c08a1b030a011c0be404382de0444006803d1df600fc08f804b00860e0458388950041012e0b1844d008f06241dc85f70295010e4178021010900fe4d189d7037a065c4f18381136900160028da2807702cc047403580fe00d2016c02d01ee2a8201cc301008500ce06080fa8057158c0584029827e3bea012c30f00dd007e2b5815a803717c40074013895e054a005c00900be3334747800b00260a3c00285d502523bf2009cc610aea44f473280a7004a1c7c38d87090e8e038c44b8e471e0a32b402d813880173a3c5f58ccd0012017c781801f053206740b080b50aea3bf477987f30ad2050c18680d1081a156415e8003041a391c33282d702ba1c840fd87108013000401e8067001a03dc00781ad012201dc0448131019a36ec20d80af05d900163ae8009000a05a400585570456004c310802b0066006c6668cd5012e332c0e887310e661d043a988d70052327c66281050b0600dc06092390195006e009800b000a1d7400d809704fe44f43ae80170066002c2ab80050456004c31086e90072330c66480291eae3dc201cc557045618840e887330ea600a463e40338016155c002822b002618843ae8c7a8057002c2ab80050456004c31081690eba00cc0158cbf1982025c65b81d10e621ccc3a087230ea6235c64d86e9020a32d424a82a901ce0efc16240338eba44f413f80168057002c2ab80050456004c310875d227a162c019834d07da078c0158737199e04543b28363063a04ba019c0330016155c002822b002618843ae8f71003600ac398873319661d043a988d70052327c6628333027500ce0058557000a08ac00986210eba335c015c75d00260014005822b0aae460c0f187330ea6006c01486e918f900a61f48f628037155c8c181691905004e00281690026006c07e8ceb003609fc0098005001600e4044807d01fa025c3ae913d03ba00a40598023024600ac6398d0b1fd2005c3988d130eae138466c812b23263422015c22b0aae33b439a83b707d21ba467240298036004c002800b0456155c07e875d18da166c05080f280371d7413f80930eba09fc2c5800f0eba44f413f8259145e017412f80b50236083c19981210299004e004801a8017002c00980910eba09fc00740138012006c0028169227a35142ea81a1227a34f400980050eba44f40148d33005631d2014d13d001603f466d4013801609fc01c808900fa01dc07e85d50342019c002913d048a412c0728d3d19b60c7406a80d70eba44f413f8d470dd21e8400982a903de075401981ac802732346f7917f0ec60d8a005c00502d21d7489e827f0b16002c00980970b8e024c7e980948027002c89e85d50012304422281a11c0d002e2ea858b0016068409c400b800a1d7489e827f0b16025c060800b0052041460e801317fe308c5fa8c1b005700c445e8f6e8027162c40b801319fa31bc677802b02fe33da015c2a30dd233d2009d1690e2a1c5c3a0871d1ede004a014c1691c1630a467d8c95006208dc873400b8eba44f413f803a800b09fc002913d1a69001613f80570baa09fc2c5800b005200ac050827f0016025c051803f000a35da01fd13d0baa09fc2c582110462035c3ce8c01018245d48a080e10139001605180050b1609fc005803f088a302201fc75d227a09fc0608073180200ee0078259001a4502005d13d0eba09fc00b800a8057155c8c8400b8aae460c004827f0baa0684015855719be00bc3ae913d04fe077407e80b51d1a22c48c88731000e1d5c02984e11a5200ec011812b1cd2199c00582ee805739fc07e8d0680130564015800904fe17540d08d768053068402c400982b200ac0ab80091d0615d40344009805609f413d802902ae00246638e090aae00fc075915d1a32390c05182190b3500fe0ab84b10b16032462f400981e209f413d802902ae0024649803f17f646c4025804f22b6327201fc27b04fa00a4258803f01d611dc21380cd020e02aa004c009008e155c8c1404784f6055c6a1400984fa09ec01481570962162c06d8e1519f203ac6138447035a011c213809b0012) (ReplayFast.packedGroup 5 0xf400b80010f42003c01b801a8003000c07c8001000612c415d815f0086000c00583b5007a04040118015000e005c02080f701e211dc00480111efe0124279807922f6004a008c003001603c401e81ad062203dc15d83b5000e002400b8063026e145c3488041094a0c24063810b0772004200bc003007a04dc28b81ad028e03bc0048691004a0e0435b86b903c20c2c089800f0032042c059827f0dd217e40268145012e15da008c00300121a7c0428011001b000c005800d1f9200ac4cf401180160ed40068085105e286c01089b4800f000c004800300160ed4096815f007a06b400880cf002e00941c0830b001e09fc6698f131c2a3a94017855f1162199c8c88731000e465a00bc0030016057c353827f1b9d004601e805103be00f409b81ad060a1a440928011023605b42e780390ac603fa005c063002e0034005801f01e2053a00bc0170006002c00682bb003e057c3648187005207bc0e781650322037c0c485150182030a014c00300160aec006815f030e084401d801f0d9203e401881890bee1b6c02a86730b163d040408135231a075469b81650a4a00cc06f4017842200a4005c03d0006021c018838103d201b400580170262112c0bd403b8006057c00f803100f2142c05b401f8222067c037803b008a04a403d811b0356012c13f801e809700c4007838124d9007e01d803100de0114094801f0356011c08d8083007203c407b8101041201240114047800603e40004045800600ec08d806f01de03e405c80190602067c0d580d901e20824000800300760aec0378031003e177c07c80f70202008c02480438b16015200fc0ef003e02e4022403b807a000c0d6813109ca1074273815f1b4a32041db86d709021db428a8721014a02fa011c0d300ea04640d68477094a04f401d802280630024001401b83d2002e14c80a90236158c9364003807a06b4098801b001a002c86080031496406c8fa835b00ce023404240038006026c006800b0062002c51f8181022100c634f819b0221000e01e800b012e36ec6d583b5035a3214001871f1e2a10246a3830500a209ec18586a6803700f477d800b007a003400d869f135a066c08889eb13be065c0bb818b137e0d34078845b065e033c06c401b801a00f477d800b135a047c509400b807a002c00682ed035a04c40a08257003647d41a6836700ce03c40f48f610125006e006901b05d9002e005806304ad002e00d851d001a0bb4005810c80370034176803d026e002e7ec820c8013010c025800b0136002408481a88013002c17f82fd001203e40af808b079a3c5c04f8511031e063406e848b091e00c47e5400b8012)) (q (ReplayFast.packedGroup 3 0x57c0008da5000a056c2ea811b00160024081800f0006057c0008da5000a056c2ea811b000e002c004810303d20a3a005c0f5015a0a3c1268154801300f404940078006057c0008da5000a05b404b8007004e03dc00e40078006057c0008da5000a056c2ea803d0016174c04b800900f23dfc01a80068017002c00181ad02de00e409b4007807a06b42a384a50bf201c4157810101750016001800902be00046d2856b0ac6001c7bf80790a6a00f400680f1000a020a006c097007a003c07b8026800f000c005815f000236942b1856f0236002434f803f07060e041b68061041200b404283c1001900060058007076a) (ReplayFast.packedGroup 0 0x11c00180070b16057c258800105760152000c003000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25975 : (runProg 6 (evenMask 217) (s25975,get4 s25975 0) p25975).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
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
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4481 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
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
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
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
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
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
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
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
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h42 h48 h62 h64 h78 h80 h87 h90 h94 h102 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u26 := (R u90 Z1307 90)
  have u106 := (R u42 Z2155 42)
  have u43 := Z2208
  have u107 := Z2209
  have u44 := (R u48 (R u43 (R u42 Z2243 42) 43) 48)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u48 (R u45 (R u42 Z2330 42) 45) 48)
  have u47 := (R u48 (R u45 (R u43 Z2383 43) 45) 48)
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u112 := (R u48 Z2435 48)
  have u176 := (R (R u48 (R (R (R (R Z2458 u16 16) u44 44) u46 46) u47 47) 48) u64 64)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have u206 := (R u176 Z3758 176)
  have u208 := (R u176 Z3759 176)
  have u210 := (R u176 Z3760 176)
  have u213 := (R u176 Z3762 176)
  have u214 := (R u213 Z3763 213)
  have u181 := (R Z3808 u214 214)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u205 := (R u206 Z3881 206)
  have u41 := (R u45 (R u43 (R u42 Z2103 42) 43) 45)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3434 u209 209)
  have u143 := (R Z3460 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3618 u214 214)
  have u164 := (R Z3654 u209 209)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have good : Claims4 f s25975 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4088,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z962,(R Z5013 u102 102),Z962,Z962⟩,⟨(R (R Z1672 u80 80) u94 94),Z6736,(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨Z2803,(R Z7459 u94 94),Z2803,Z2803⟩⟩,⟨⟨Z175,(R Z4360 u22 22),Z175,Z175⟩,⟨Z1127,(R (R Z5319 u22 22) u102 102),Z1127,Z1127⟩,⟨Z1950,(R (R Z6928 u16 16) u80 80),Z1950,Z1950⟩,⟨(R (R Z2993 u106 106) u126 126),Z7668,(R (R Z2993 u106 106) u126 126),(R (R Z2993 u106 106) u126 126)⟩⟩,⟨⟨(R Z352 u87 87),Z4664,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u90 Z1336 90),(R (R Z5524 u87 87) u102 102),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u107 Z2239 107),(R Z7098 u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R Z3316 u112 112) u126 126),Z7838,(R (R Z3316 u112 112) u126 126),(R (R Z3316 u112 112) u126 126)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4859 u8 8),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u90 Z1454 90),Z5986,(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u113 Z2605 113),(R (R Z7341 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4228,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z997,Z5198,Z997,Z997⟩,⟨(R (R Z1778 u102 102) u106 106),(R Z6784 u94 94),(R (R Z1778 u102 102) u106 106),(R (R Z1778 u102 102) u106 106)⟩,⟨Z2843,Z7507,Z2843,Z2843⟩⟩,⟨⟨Z194,Z4478,Z194,Z194⟩,⟨Z1152,Z5359,Z1152,Z1152⟩,⟨(R (R Z2020 u47 47) u167 167),(R Z6973 u94 94),(R (R Z2020 u47 47) u167 167),(R (R Z2020 u47 47) u167 167)⟩,⟨Z3067,Z7719,Z3067,Z3067⟩⟩,⟨⟨(R Z405 u80 80),(R (R Z4769 u8 8) u22 22),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1364,Z5653,Z1364,Z1364⟩,⟨(R u109 Z2323 109),(R (R Z7182 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3378⟩,⟨⟨(R u109 Z659 109),(R Z4922 u22 22),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1490 u157 157),(R Z6314 u94 94),(R Z1490 u157 157),(R Z1490 u157 157)⟩,⟨Z2662,(R (R (R Z7364 u16 16) u80 80) u94 94),Z2662,Z2662⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4280,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1021,(R Z5231 u87 87),Z1021,Z1021⟩,⟨Z1849,Z6819,Z1849,Z1849⟩,⟨Z2872,(R Z7545 u64 64),Z2872,Z2872⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),Z4539,(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,⟨Z1210,(R Z5393 u102 102),Z1210,Z1210⟩,⟨Z2061,(R (R Z7008 u64 64) u94 94),Z2061,Z2061⟩,⟨Z3102,(R Z7762 u64 64),Z3102,Z3102⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R (R Z4791 u8 8) u102 102),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1407,Z5702,Z1407,Z1407⟩,⟨(R u113 Z2513 113),(R (R Z7302 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3501⟩,⟨⟨(R (R (R Z749 u16 16) u47 47) u143 143),Z4948,(R (R (R Z749 u16 16) u47 47) u143 143),(R (R (R Z749 u16 16) u47 47) u143 143)⟩,⟨Z1577,(R Z6490 u64 64),Z1577,Z1577⟩,⟨Z2680,(R (R Z7385 u16 16) u80 80),Z2680,Z2680⟩,(R Z4001 u8 8)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4327 u22 22),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1042,Z5270,Z1042,Z1042⟩,⟨Z1881,(R Z6873 u64 64),Z1881,Z1881⟩,⟨Z2891,(R Z7617 u64 64),Z2891,Z2891⟩⟩,⟨⟨Z320,Z4579,Z320,Z320⟩,⟨(R Z1250 u87 87),(R (R Z5456 u22 22) u102 102),(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨(R u42 Z2175 42),(R (R Z7058 u16 16) u80 80),(R u42 Z2175 42),(R u42 Z2175 42)⟩,⟨(R (R (R u62 (R Z3184 u46 46) 62) u64 64) u190 190),(R (R Z7793 u64 64) u94 94),(R (R (R u62 (R Z3184 u46 46) 62) u64 64) u190 190),(R (R (R u62 (R Z3184 u46 46) 62) u64 64) u190 190)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4819 u8 8) u87 87),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1433,Z5754,Z1433,Z1433⟩,⟨(R u49 Z2532 49),(R (R Z7322 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3581⟩,⟨⟨(R (R Z904 u22 22) u26 26),(R Z4975 u87 87),(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨(R u127 Z1617 127),(R Z6590 u94 94),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u62 Z2736 62),Z7424,(R u62 Z2736 62),(R u62 Z2736 62)⟩,(R Z4024 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4108,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z984 u87 87),(R Z5021 u102 102),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R (R Z1677 u80 80) u94 94),(R (R Z6767 u16 16) u80 80),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨(R Z2811 u63 63),Z7470,(R Z2811 u63 63),(R Z2811 u63 63)⟩⟩,⟨⟨Z179,(R Z4386 u87 87),Z179,Z179⟩,⟨Z1134,(R Z5328 u87 87),Z1134,Z1134⟩,⟨Z1962,Z6934,Z1962,Z1962⟩,⟨(R u43 Z3009 43),Z7674,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z385,(R Z4735 u8 8),Z385,Z385⟩,⟨(R u90 Z1343 90),(R Z5532 u87 87),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u107 Z2277 107),(R Z7119 u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3322,Z7843,Z3322,Z3322⟩⟩,⟨⟨(R Z617 u80 80),(R Z4865 u8 8),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1459,Z6022,Z1459,Z1459⟩,⟨Z2626,(R (R Z7347 u16 16) u80 80),Z2626,Z2626⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4254 u22 22),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1001,(R (R Z5208 u22 22) u87 87),Z1001,Z1001⟩,⟨Z1784,Z6790,Z1784,Z1784⟩,⟨Z2850,Z7523,Z2850,Z2850⟩⟩,⟨⟨(R u1 Z201 1),(R Z4484 u102 102),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1156,(R Z5365 u102 102),Z1156,Z1156⟩,⟨(R Z2044 u111 111),(R Z6981 u64 64),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R (R (R Z3078 u44 44) u64 64) u188 188),(R Z7734 u94 94),(R (R (R Z3078 u44 44) u64 64) u188 188),(R (R (R Z3078 u44 44) u64 64) u188 188)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4774 u8 8),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1382 u155 155),Z5660,(R Z1382 u155 155),(R Z1382 u155 155)⟩,⟨(R u109 Z2327 109),Z7232,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3390⟩,⟨⟨(R u78 Z702 78),Z4927,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R Z1513 u94 94),(R Z6366 u94 94),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨Z2667,(R (R (R Z7368 u16 16) u80 80) u94 94),Z2667,Z2667⟩,(R Z3918 u87 87)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4302,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1027,Z5249,Z1027,Z1027⟩,⟨(R (R Z1858 u44 44) u164 164),Z6823,(R (R Z1858 u44 44) u164 164),(R (R Z1858 u44 44) u164 164)⟩,⟨Z2876,(R Z7560 u64 64),Z2876,Z2876⟩⟩,⟨⟨Z276,Z4544,Z276,Z276⟩,⟨(R (R Z1227 u8 8) u22 22),(R (R Z5420 u22 22) u87 87),(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨Z2081,Z7020,Z2081,Z2081⟩,⟨(R u62 (R u45 Z3115 45) 62),(R Z7771 u94 94),(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4801 u8 8) u22 22),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1411,Z5713,Z1411,Z1411⟩,⟨(R u113 Z2518 113),(R (R Z7307 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3519⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R Z4955 u22 22),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1584,Z6522,Z1584,Z1584⟩,⟨(R u49 Z2688 49),(R (R Z7389 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩,(R Z4005 u8 8)⟩⟩,⟨⟨⟨Z149,(R Z4331 u22 22),Z149,Z149⟩,⟨(R Z1067 u22 22),Z5278,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1886,(R Z6880 u64 64),Z1886,Z1886⟩,⟨(R (R Z2916 u41 41) u185 185),Z7637,(R (R Z2916 u41 41) u185 185),(R (R Z2916 u41 41) u185 185)⟩⟩,⟨⟨(R Z325 u8 8),Z4596,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R Z1275 u26 26),(R Z5464 u22 22),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u43 Z2222 43),(R (R Z7062 u16 16) u80 80),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u127 Z3246 127),Z7803,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨Z573,(R Z4839 u8 8),Z573,Z573⟩,⟨(R u90 Z1441 90),(R Z5765 u102 102),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u113 Z2552 113),(R (R Z7329 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3601⟩,⟨⟨(R u90 Z920 90),Z4993,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1627,Z6646,Z1627,Z1627⟩,⟨Z2764,Z7431,Z2764,Z2764⟩,(R Z4039 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4196 u22 22),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z989,(R Z5032 u102 102),Z989,Z989⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z6773 u16 16) u80 80),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u127 Z2818 127),(R Z7482 u64 64),(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨Z186,(R Z4396 u87 87),Z186,Z186⟩,⟨(R Z1143 u94 94),(R (R Z5332 u87 87) u102 102),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R (R Z1968 u46 46) u166 166),Z6941,(R (R Z1968 u46 46) u166 166),(R (R Z1968 u46 46) u166 166)⟩,⟨(R u127 (R u107 Z3031 107) 127),Z7678,(R u127 (R u107 Z3031 107) 127),(R u127 (R u107 Z3031 107) 127)⟩⟩,⟨⟨Z392,(R Z4740 u8 8),Z392,Z392⟩,⟨(R u90 Z1353 90),(R Z5542 u87 87),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u45 Z2310 45),(R Z7142 u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3327,(R Z7850 u64 64),Z3327,Z3327⟩⟩,⟨⟨(R u45 Z634 45),(R Z4873 u8 8),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1468,(R Z6066 u94 94),Z1468,Z1468⟩,⟨Z2647,(R (R Z7355 u16 16) u80 80),Z2647,Z2647⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4260 u87 87),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1005,(R Z5213 u22 22),Z1005,Z1005⟩,⟨(R u43 Z1804 43),Z6796,(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨Z2859,(R Z7530 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z221 65),Z4504,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1161,(R Z5374 u102 102),Z1161,Z1161⟩,⟨Z2049,Z6997,Z2049,Z2049⟩,⟨Z3090,(R Z7747 u64 64),Z3090,Z3090⟩⟩,⟨⟨Z459,(R Z4780 u8 8),Z459,Z459⟩,⟨Z1388,Z5668,Z1388,Z1388⟩,⟨(R u49 Z2505 49),Z7279,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3488⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),Z4934,(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨(R Z1517 u94 94),Z6394,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨Z2672,(R (R Z7373 u16 16) u80 80),Z2672,Z2672⟩,(R Z3982 u8 8)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4315 u22 22) u87 87),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1033,Z5258,Z1033,Z1033⟩,⟨Z1867,Z6843,Z1867,Z1867⟩,⟨Z2880,Z7584,Z2880,Z2880⟩⟩,⟨⟨(R u78 Z287 78),Z4556,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1241,(R Z5444 u22 22),Z1241,Z1241⟩,⟨(R (R Z2096 u102 102) u112 112),Z7031,(R (R Z2096 u102 102) u112 112),(R (R Z2096 u102 102) u112 112)⟩,⟨(R u109 Z3150 109),(R Z7779 u94 94),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u43 Z532 43),(R (R (R Z4805 u8 8) u22 22) u102 102),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1419,Z5721,Z1419,Z1419⟩,⟨Z2522,(R (R Z7312 u16 16) u80 80),Z2522,Z2522⟩,Z3545⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4959 u22 22),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1601,Z6550,Z1601,Z1601⟩,⟨(R u113 Z2712 113),(R (R (R Z7396 u16 16) u64 64) u80 80),(R u113 Z2712 113),(R u113 Z2712 113)⟩,(R Z4009 u8 8)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4338 u22 22) u102 102),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1089 u87 87),(R Z5289 u102 102),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1890,Z6889,Z1890,Z1890⟩,⟨Z2942,(R Z7651 u64 64),Z2942,Z2942⟩⟩,⟨⟨Z333,Z4609,Z333,Z333⟩,⟨(R u90 Z1281 90),(R Z5470 u22 22),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u107 Z2226 107),Z7070,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u127 (R Z3260 u111 111) 127),Z7821,(R u127 (R Z3260 u111 111) 127),(R u127 (R Z3260 u111 111) 127)⟩⟩,⟨⟨(R (R Z589 u44 44) u140 140),(R Z4845 u8 8),(R (R Z589 u44 44) u140 140),(R (R Z589 u44 44) u140 140)⟩,⟨Z1446,(R Z5789 u102 102),Z1446,Z1446⟩,⟨(R u113 Z2556 113),(R (R Z7333 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3632⟩,⟨⟨(R u90 Z924 90),Z4999,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R (R (R Z1648 u16 16) u64 64) u160 160),Z6690,(R (R (R Z1648 u16 16) u64 64) u160 160),(R (R (R Z1648 u16 16) u64 64) u160 160)⟩,⟨(R (R Z2784 u102 102) u126 126),Z7448,(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩,(R Z4064 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4212,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z993,(R Z5193 u22 22),Z993,Z993⟩,⟨Z1731,(R (R (R Z6778 u16 16) u64 64) u80 80),Z1731,Z1731⟩,⟨(R u127 Z2830 127),(R Z7500 u64 64),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨Z190,Z4470,Z190,Z190⟩,⟨(R Z1147 u94 94),Z5353,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2008,Z6949,Z2008,Z2008⟩,⟨(R u107 Z3041 107),(R Z7686 u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z401 u80 80),(R Z4744 u8 8),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z5548 u87 87),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u109 Z2315 109),Z7154,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3357⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4885 u8 8),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1473,(R (R Z6242 u16 16) u80 80),Z1473,Z1473⟩,⟨Z2652,(R (R Z7360 u16 16) u80 80),Z2652,Z2652⟩,Z3820⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4268,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1009,(R Z5224 u87 87),Z1009,Z1009⟩,⟨(R u107 Z1827 107),(R Z6805 u64 64),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R (R Z2866 u64 64) u184 184),(R Z7536 u94 94),(R (R Z2866 u64 64) u184 184),(R (R Z2866 u64 64) u184 184)⟩⟩,⟨⟨(R u65 Z239 65),Z4520,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1168,(R Z5382 u102 102),Z1168,Z1168⟩,⟨(R u48 Z2054 48),(R Z7003 u94 94),(R u48 Z2054 48),(R u48 Z2054 48)⟩,⟨Z3097,Z7754,Z3097,Z3097⟩⟩,⟨⟨(R u78 Z486 78),(R Z4787 u8 8),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1395,Z5676,Z1395,Z1395⟩,⟨(R u113 Z2509 113),(R (R (R Z7298 u16 16) u80 80) u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3495⟩,⟨⟨Z724,Z4941,Z724,Z724⟩,⟨Z1572,Z6466,Z1572,Z1572⟩,⟨Z2676,(R (R Z7379 u16 16) u80 80),Z2676,Z2676⟩,(R (R Z3990 u8 8) u22 22)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4323 u22 22),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1038,Z5264,Z1038,Z1038⟩,⟨Z1876,(R Z6851 u94 94),Z1876,Z1876⟩,⟨Z2886,(R Z7601 u94 94),Z2886,Z2886⟩⟩,⟨⟨Z314,Z4573,Z314,Z314⟩,⟨Z1245,(R Z5450 u22 22),Z1245,Z1245⟩,⟨(R (R Z2101 u102 102) u112 112),(R Z7044 u94 94),(R (R Z2101 u102 102) u112 112),(R (R Z2101 u102 102) u112 112)⟩,⟨(R u62 Z3176 62),(R Z7784 u94 94),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4815 u8 8) u87 87),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1423,Z5734,Z1423,Z1423⟩,⟨(R u49 Z2528 49),(R (R Z7317 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3555⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4968 u87 87),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u127 Z1608 127),(R Z6574 u94 94),(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R u113 Z2725 113),(R Z7402 u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩,(R Z4014 u8 8)⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z4355 u22 22),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R Z1094 u87 87),(R Z5315 u22 22),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u109 Z1930 109),(R (R Z6922 u16 16) u80 80),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u62 (R u42 Z2958 42) 62),(R Z7657 u94 94),(R u62 (R u42 Z2958 42) 62),(R u62 (R u42 Z2958 42) 62)⟩⟩,⟨⟨(R Z347 u87 87),(R Z4635 u102 102),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u90 Z1287 90),(R Z5503 u22 22),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u107 Z2232 107),Z7078,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u127 Z3295 127),Z7833,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z605,(R (R Z4851 u8 8) u102 102),Z605,Z605⟩,⟨(R u90 Z1450 90),Z5799,(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u49 Z2576 49),(R (R Z7337 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3694⟩,⟨⟨Z941,Z5005,Z941,Z941⟩,⟨Z1656,Z6724,Z1656,Z1656⟩,⟨Z2790,(R Z7455 u94 94),Z2790,Z2790⟩,Z4078⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4092 u102 102),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z970,Z5014,Z970,Z970⟩,⟨(R Z1673 u94 94),(R Z6739 u94 94),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R Z2808 u63 63),(R (R Z7460 u64 64) u94 94),(R Z2808 u63 63),(R Z2808 u63 63)⟩⟩,⟨⟨Z176,(R Z4376 u87 87),Z176,Z176⟩,⟨Z1128,(R Z5320 u22 22),Z1128,Z1128⟩,⟨Z1955,(R (R Z6929 u16 16) u80 80),Z1955,Z1955⟩,⟨Z2999,Z7669,Z2999,Z2999⟩⟩,⟨⟨Z380,Z4710,Z380,Z380⟩,⟨(R u90 Z1337 90),(R Z5525 u87 87),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u107 Z2240 107),(R Z7109 u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3317,(R Z7839 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4860 u8 8) u102 102),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u90 Z1455 90),Z5990,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u113 Z2614 113),(R (R (R Z7342 u16 16) u64 64) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4238,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z998,Z5201,Z998,Z998⟩,⟨(R (R Z1779 u102 102) u106 106),Z6786,(R (R Z1779 u102 102) u106 106),(R (R Z1779 u102 102) u106 106)⟩,⟨Z2844,Z7509,Z2844,Z2844⟩⟩,⟨⟨(R u1 Z195 1),Z4480,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1153,Z5360,Z1153,Z1153⟩,⟨(R (R Z2021 u47 47) u167 167),Z6977,(R (R Z2021 u47 47) u167 167),(R (R Z2021 u47 47) u167 167)⟩,⟨(R (R (R Z3073 u44 44) u64 64) u188 188),(R Z7722 u64 64),(R (R (R Z3073 u44 44) u64 64) u188 188),(R (R (R Z3073 u44 44) u64 64) u188 188)⟩⟩,⟨⟨Z406,(R (R Z4770 u8 8) u87 87),Z406,Z406⟩,⟨Z1365,Z5654,Z1365,Z1365⟩,⟨(R u109 Z2324 109),(R (R (R Z7187 u16 16) u64 64) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3382⟩,⟨⟨(R u109 Z660 109),(R Z4923 u87 87),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1503,Z6354,Z1503,Z1503⟩,⟨Z2663,(R (R (R Z7365 u16 16) u80 80) u94 94),Z2663,Z2663⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4284 u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1022,(R Z5232 u87 87),Z1022,Z1022⟩,⟨Z1850,(R Z6820 u94 94),Z1850,Z1850⟩,⟨Z2873,Z7548,Z2873,Z2873⟩⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u22 22),Z4540,(R (R (R Z271 u8 8) u14 14) u22 22),(R (R (R Z271 u8 8) u14 14) u22 22)⟩,⟨Z1219,(R Z5394 u102 102),Z1219,Z1219⟩,⟨(R u48 Z2063 48),Z7009,(R u48 Z2063 48),(R u48 Z2063 48)⟩,⟨Z3103,Z7764,Z3103,Z3103⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R Z4795 u8 8),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1408,Z5708,Z1408,Z1408⟩,⟨(R u113 Z2515 113),(R (R Z7303 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3505⟩,⟨⟨(R (R Z750 u47 47) u143 143),Z4949,(R (R Z750 u47 47) u143 143),(R (R Z750 u47 47) u143 143)⟩,⟨Z1578,Z6494,Z1578,Z1578⟩,⟨Z2681,(R (R Z7386 u16 16) u80 80),Z2681,Z2681⟩,(R Z4002 u8 8)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4328 u22 22),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1063 u22 22),Z5273,(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1882,Z6875,Z1882,Z1882⟩,⟨Z2892,Z7619,Z2892,Z2892⟩⟩,⟨⟨(R Z321 u8 8),Z4580,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1252 u87 87),(R Z5457 u22 22),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨(R (R (R (R u42 (R Z2176 u41 41) 42) u44 44) u46 46) u170 170),(R (R (R Z7059 u16 16) u80 80) u94 94),(R (R (R (R u42 (R Z2176 u41 41) 42) u44 44) u46 46) u170 170),(R (R (R (R u42 (R Z2176 u41 41) 42) u44 44) u46 46) u170 170)⟩,⟨(R u127 Z3239 127),(R Z7794 u94 94),(R u127 Z3239 127),(R u127 Z3239 127)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4822 u8 8) u87 87),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1435 u26 26),Z5757,(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u113 Z2549 113),(R (R (R Z7323 u16 16) u80 80) u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3582⟩,⟨⟨(R (R Z905 u22 22) u26 26),(R Z4976 u87 87),(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨(R Z1619 u87 87),(R Z6594 u94 94),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u62 Z2745 62),(R Z7425 u94 94),(R u62 Z2745 62),(R u62 Z2745 62)⟩,(R Z4035 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4112,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z985 u87 87),Z5022,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1678,(R (R Z6769 u16 16) u80 80),Z1678,Z1678⟩,⟨(R Z2812 u63 63),Z7471,(R Z2812 u63 63),(R Z2812 u63 63)⟩⟩,⟨⟨Z180,(R Z4387 u87 87),Z180,Z180⟩,⟨Z1137,(R Z5329 u87 87),Z1137,Z1137⟩,⟨(R (R Z1964 u46 46) u166 166),(R Z6937 u94 94),(R (R Z1964 u46 46) u166 166),(R (R Z1964 u46 46) u166 166)⟩,⟨(R u43 Z3015 43),Z7675,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z386,(R (R Z4736 u8 8) u22 22),Z386,Z386⟩,⟨(R u90 Z1347 90),(R Z5533 u87 87),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u107 Z2278 107),(R Z7138 u94 94),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3323,Z7844,Z3323,Z3323⟩⟩,⟨⟨Z618,(R (R Z4868 u8 8) u102 102),Z618,Z618⟩,⟨Z1464,Z6046,Z1464,Z1464⟩,⟨Z2628,(R (R (R Z7352 u16 16) u64 64) u80 80),Z2628,Z2628⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4256 u22 22),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1002,(R Z5210 u22 22),Z1002,Z1002⟩,⟨(R u43 Z1789 43),(R Z6792 u64 64),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2852,Z7524,Z2852,Z2852⟩⟩,⟨⟨(R u1 Z206 1),Z4488,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1158,Z5369,Z1158,Z1158⟩,⟨(R Z2046 u111 111),(R Z6992 u94 94),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z3083,(R Z7735 u94 94),Z3083,Z3083⟩⟩,⟨⟨(R u65 Z440 65),(R Z4775 u8 8),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1383 u155 155),Z5663,(R Z1383 u155 155),(R Z1383 u155 155)⟩,⟨(R (R u109 Z2328 109) u111 111),(R Z7258 u94 94),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,Z3412⟩,⟨⟨(R u78 Z715 78),Z4928,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R Z1514 u94 94),Z6374,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨Z2668,(R (R (R (R Z7369 u16 16) u64 64) u80 80) u94 94),Z2668,Z2668⟩,(R Z3974 u8 8)⟩⟩,⟨⟨⟨Z88,Z4304,Z88,Z88⟩,⟨Z1028,(R Z5250 u102 102),Z1028,Z1028⟩,⟨(R (R Z1859 u44 44) u164 164),Z6824,(R (R Z1859 u44 44) u164 164),(R (R Z1859 u44 44) u164 164)⟩,⟨Z2877,(R Z7563 u64 64),Z2877,Z2877⟩⟩,⟨⟨(R u78 Z281 78),Z4553,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1238,(R (R Z5421 u22 22) u87 87),Z1238,Z1238⟩,⟨Z2082,(R Z7021 u64 64),Z2082,Z2082⟩,⟨(R u127 (R u109 Z3143 109) 127),(R Z7772 u94 94),(R u127 (R u109 Z3143 109) 127),(R u127 (R u109 Z3143 109) 127)⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4802 u8 8) u22 22),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1412,Z5714,Z1412,Z1412⟩,⟨(R u113 Z2519 113),(R (R Z7308 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3521⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R Z4956 u22 22),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1586,Z6526,Z1586,Z1586⟩,⟨(R u49 Z2694 49),(R (R (R Z7391 u16 16) u64 64) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩,(R Z4006 u8 8)⟩⟩,⟨⟨⟨Z155,(R Z4332 u22 22),Z155,Z155⟩,⟨Z1076,Z5281,Z1076,Z1076⟩,⟨Z1887,(R Z6882 u64 64),Z1887,Z1887⟩,⟨(R u113 Z2921 113),(R Z7643 u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z328,Z4605,Z328,Z328⟩,⟨(R Z1276 u26 26),(R (R Z5465 u22 22) u102 102),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u43 Z2223 43),(R (R Z7065 u16 16) u80 80),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u127 Z3252 127),(R Z7811 u64 64),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z579,(R Z4840 u8 8),Z579,Z579⟩,⟨(R u90 Z1442 90),Z5770,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u113 Z2553 113),(R (R Z7330 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3602⟩,⟨⟨Z921,(R Z4994 u102 102),Z921,Z921⟩,⟨Z1630,(R Z6670 u64 64),Z1630,Z1630⟩,⟨Z2773,(R Z7433 u64 64),Z2773,Z2773⟩,(R Z4040 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4200 u87 87),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z990,(R Z5033 u102 102),Z990,Z990⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z6775 u16 16) u80 80),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2819,Z7483,Z2819,Z2819⟩⟩,⟨⟨Z187,(R Z4408 u87 87),Z187,Z187⟩,⟨Z1144,(R Z5336 u87 87),Z1144,Z1144⟩,⟨(R (R Z1969 u46 46) u166 166),Z6942,(R (R Z1969 u46 46) u166 166),(R (R Z1969 u46 46) u166 166)⟩,⟨(R u107 Z3033 107),Z7679,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z395,(R Z4741 u8 8),Z395,Z395⟩,⟨(R (R u90 Z1354 90) u94 94),(R (R Z5543 u87 87) u102 102),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u45 Z2311 45),(R Z7143 u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3328,(R Z7851 u64 64),Z3328,Z3328⟩⟩,⟨⟨(R u45 Z637 45),(R (R Z4876 u8 8) u102 102),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1469,Z6094,Z1469,Z1469⟩,⟨Z2648,(R (R Z7356 u16 16) u80 80),Z2648,Z2648⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4265,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1006,(R Z5218 u22 22),Z1006,Z1006⟩,⟨(R u107 Z1815 107),(R Z6797 u94 94),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R (R Z2861 u64 64) u184 184),(R Z7532 u94 94),(R (R Z2861 u64 64) u184 184),(R (R Z2861 u64 64) u184 184)⟩⟩,⟨⟨(R u65 Z226 65),Z4514,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1162,Z5375,Z1162,Z1162⟩,⟨Z2050,(R Z7000 u64 64),Z2050,Z2050⟩,⟨Z3091,Z7748,Z3091,Z3091⟩⟩,⟨⟨(R u42 Z463 42),(R Z4781 u8 8),(R u42 Z463 42),(R u42 Z463 42)⟩,⟨Z1391,Z5669,Z1391,Z1391⟩,⟨(R u113 Z2506 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3489⟩,⟨⟨(R (R (R u78 Z721 78) u80 80) u94 94),(R Z4937 u22 22),(R (R (R u78 Z721 78) u80 80) u94 94),(R (R (R u78 Z721 78) u80 80) u94 94)⟩,⟨Z1518,Z6450,Z1518,Z1518⟩,⟨Z2673,(R (R Z7375 u16 16) u80 80),Z2673,Z2673⟩,(R Z3983 u8 8)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4316 u22 22) u87 87),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1035,Z5259,Z1035,Z1035⟩,⟨Z1869,(R Z6847 u64 64),Z1869,Z1869⟩,⟨Z2883,(R Z7588 u94 94),Z2883,Z2883⟩⟩,⟨⟨(R u78 Z290 78),(R Z4557 u102 102),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1242,(R Z5445 u22 22),Z1242,Z1242⟩,⟨(R (R Z2097 u102 102) u112 112),(R Z7033 u64 64),(R (R Z2097 u102 102) u112 112),(R (R Z2097 u102 102) u112 112)⟩,⟨(R u109 Z3151 109),(R (R Z7781 u64 64) u94 94),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4809 u8 8) u22 22),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1420,Z5722,Z1420,Z1420⟩,⟨(R u49 Z2523 49),(R (R Z7314 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3546⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4962 u22 22),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u127 Z1602 127),Z6554,(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u113 Z2713 113),(R (R (R Z7397 u16 16) u64 64) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩,(R Z4010 u8 8)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4340 u22 22) u102 102),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1090 u87 87),Z5295,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u45 Z1892 45),(R Z6892 u94 94),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2946,(R Z7653 u94 94),Z2946,Z2946⟩⟩,⟨⟨Z335,Z4611,Z335,Z335⟩,⟨(R u90 Z1283 90),(R Z5477 u22 22),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u107 Z2228 107),(R Z7073 u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u127 (R Z3261 u111 111) 127),(R Z7822 u64 64),(R u127 (R Z3261 u111 111) 127),(R u127 (R Z3261 u111 111) 127)⟩⟩,⟨⟨(R (R (R Z590 u16 16) u44 44) u140 140),(R Z4846 u8 8),(R (R (R Z590 u16 16) u44 44) u140 140),(R (R (R Z590 u16 16) u44 44) u140 140)⟩,⟨Z1447,(R Z5792 u102 102),Z1447,Z1447⟩,⟨(R u113 Z2557 113),(R (R (R Z7334 u16 16) u80 80) u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3635⟩,⟨⟨(R u90 Z927 90),Z5002,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R (R (R Z1649 u16 16) u64 64) u160 160),Z6694,(R (R (R Z1649 u16 16) u64 64) u160 160),(R (R (R Z1649 u16 16) u64 64) u160 160)⟩,⟨(R (R Z2785 u102 102) u126 126),(R Z7452 u64 64),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩,(R Z4068 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4216,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z994,(R Z5194 u87 87),Z994,Z994⟩,⟨(R u42 Z1742 42),Z6779,(R u42 Z1742 42),(R u42 Z1742 42)⟩,⟨(R Z2836 u87 87),Z7502,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z191,Z4472,Z191,Z191⟩,⟨Z1149,Z5354,Z1149,Z1149⟩,⟨Z2012,(R Z6950 u94 94),Z2012,Z2012⟩,⟨(R u127 (R u107 Z3042 107) 127),(R Z7701 u94 94),(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩,⟨⟨Z402,(R Z4747 u8 8),Z402,Z402⟩,⟨(R (R u90 Z1359 90) u94 94),(R Z5552 u87 87),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u109 Z2316 109),Z7167,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3372⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4886 u8 8),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1474,(R (R Z6254 u16 16) u80 80),Z1474,Z1474⟩,⟨Z2659,(R (R (R Z7361 u16 16) u64 64) u80 80),Z2659,Z2659⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4270,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1016,(R Z5225 u87 87),Z1016,Z1016⟩,⟨(R u107 Z1828 107),Z6806,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2868,(R Z7537 u94 94),Z2868,Z2868⟩⟩,⟨⟨Z244,(R Z4524 u102 102),Z244,Z244⟩,⟨Z1201,Z5383,Z1201,Z1201⟩,⟨Z2055,(R Z7004 u94 94),Z2055,Z2055⟩,⟨Z3099,Z7755,Z3099,Z3099⟩⟩,⟨⟨(R u90 Z488 90),(R Z4788 u8 8),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1397,Z5677,Z1397,Z1397⟩,⟨(R u113 Z2510 113),(R (R Z7299 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3496⟩,⟨⟨(R (R (R Z746 u16 16) u47 47) u143 143),Z4942,(R (R (R Z746 u16 16) u47 47) u143 143),(R (R (R Z746 u16 16) u47 47) u143 143)⟩,⟨Z1573,Z6470,Z1573,Z1573⟩,⟨Z2677,(R (R (R Z7382 u16 16) u64 64) u80 80),Z2677,Z2677⟩,(R (R Z3992 u8 8) u22 22)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4324 u22 22),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1039,Z5265,Z1039,Z1039⟩,⟨Z1878,(R Z6853 u94 94),Z1878,Z1878⟩,⟨Z2887,(R Z7602 u94 94),Z2887,Z2887⟩⟩,⟨⟨Z315,Z4575,Z315,Z315⟩,⟨Z1246,(R Z5451 u22 22),Z1246,Z1246⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7053 u16 16) u80 80),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R (R (R u62 (R Z3179 u46 46) 62) u64 64) u190 190),(R (R Z7786 u64 64) u94 94),(R (R (R u62 (R Z3179 u46 46) 62) u64 64) u190 190),(R (R (R u62 (R Z3179 u46 46) 62) u64 64) u190 190)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4816 u8 8) u87 87),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1430,Z5735,Z1430,Z1430⟩,⟨(R u49 Z2529 49),(R (R (R Z7319 u16 16) u64 64) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3557⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4969 u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1610,(R Z6578 u94 94),Z1610,Z1610⟩,⟨(R u113 Z2726 113),Z7406,(R u113 Z2726 113),(R u113 Z2726 113)⟩,(R (R Z4019 u8 8) u102 102)⟩⟩,⟨⟨⟨Z172,(R Z4356 u22 22),Z172,Z172⟩,⟨Z1122,(R Z5316 u22 22),Z1122,Z1122⟩,⟨(R u109 Z1931 109),(R (R (R Z6923 u16 16) u80 80) u94 94),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u62 (R u42 Z2963 42) 62),(R (R Z7659 u64 64) u94 94),(R u62 (R u42 Z2963 42) 62),(R u62 (R u42 Z2963 42) 62)⟩⟩,⟨⟨(R Z349 u87 87),(R Z4636 u102 102),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1292,(R Z5521 u87 87),Z1292,Z1292⟩,⟨(R u107 Z2233 107),Z7079,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u127 Z3297 127),Z7834,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z606,(R Z4852 u8 8),Z606,Z606⟩,⟨(R u90 Z1451 90),Z5811,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u49 Z2579 49),(R (R Z7338 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3756⟩,⟨⟨Z954,Z5008,Z954,Z954⟩,⟨Z1658,Z6727,Z1658,Z1658⟩,⟨Z2791,(R Z7456 u94 94),Z2791,Z2791⟩,Z4080⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4096,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z971,Z5017,Z971,Z971⟩,⟨(R (R Z1674 u80 80) u94 94),(R (R Z6765 u16 16) u80 80),(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨(R Z2809 u63 63),(R Z7467 u64 64),(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨Z177,(R Z4380 u87 87),Z177,Z177⟩,⟨Z1131,(R Z5323 u22 22),Z1131,Z1131⟩,⟨Z1956,(R (R (R Z6931 u16 16) u64 64) u80 80),Z1956,Z1956⟩,⟨(R u43 Z3002 43),(R Z7672 u64 64),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z382,Z4712,Z382,Z382⟩,⟨(R u90 Z1341 90),(R Z5528 u87 87),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R (R u107 Z2241 107) u111 111),Z7110,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z3319,(R Z7841 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z615,(R Z4861 u8 8),Z615,Z615⟩,⟨Z1457,(R Z5994 u94 94),Z1457,Z1457⟩,⟨(R u113 Z2616 113),(R (R (R Z7344 u16 16) u80 80) u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4240,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z999,Z5204,Z999,Z999⟩,⟨(R Z1780 u102 102),Z6788,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2846,(R Z7511 u64 64),Z2846,Z2846⟩⟩,⟨⟨(R u1 Z199 1),(R Z4481 u102 102),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1154,Z5363,Z1154,Z1154⟩,⟨Z2032,Z6978,Z2032,Z2032⟩,⟨(R (R (R Z3075 u44 44) u64 64) u188 188),(R Z7729 u64 64),(R (R (R Z3075 u44 44) u64 64) u188 188),(R (R (R Z3075 u44 44) u64 64) u188 188)⟩⟩,⟨⟨(R (R Z429 u41 41) u137 137),(R Z4772 u8 8),(R (R Z429 u41 41) u137 137),(R (R Z429 u41 41) u137 137)⟩,⟨Z1371,(R Z5655 u102 102),Z1371,Z1371⟩,⟨(R u109 Z2325 109),(R Z7193 u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3385⟩,⟨⟨(R u109 Z663 109),Z4925,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1506,Z6358,Z1506,Z1506⟩,⟨Z2665,(R (R (R Z7366 u16 16) u80 80) u94 94),Z2665,Z2665⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4288,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1023,Z5247,Z1023,Z1023⟩,⟨Z1853,Z6821,Z1853,Z1853⟩,⟨Z2874,Z7552,Z2874,Z2874⟩⟩,⟨⟨(R (R (R Z273 u8 8) u14 14) u22 22),Z4542,(R (R (R Z273 u8 8) u14 14) u22 22),(R (R (R Z273 u8 8) u14 14) u22 22)⟩,⟨(R (R Z1222 u8 8) u22 22),Z5412,(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R u48 Z2066 48),(R Z7015 u64 64),(R u48 Z2066 48),(R u48 Z2066 48)⟩,⟨Z3104,(R Z7765 u64 64),Z3104,Z3104⟩⟩,⟨⟨Z512,(R Z4796 u8 8),Z512,Z512⟩,⟨Z1409,(R Z5709 u102 102),Z1409,Z1409⟩,⟨(R u113 Z2516 113),(R (R Z7304 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3506⟩,⟨⟨Z767,(R (R Z4952 u22 22) u87 87),Z767,Z767⟩,⟨Z1580,Z6514,Z1580,Z1580⟩,⟨(R u49 Z2682 49),(R (R (R Z7387 u16 16) u64 64) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩,(R Z4003 u8 8)⟩⟩,⟨⟨⟨Z139,(R Z4329 u22 22),Z139,Z139⟩,⟨(R Z1064 u22 22),Z5274,(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1884,(R Z6877 u64 64),Z1884,Z1884⟩,⟨Z2893,(R Z7622 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R Z323 u8 8),(R Z4592 u102 102),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1254,(R Z5460 u22 22),Z1254,Z1254⟩,⟨(R (R (R (R u42 (R Z2177 u41 41) 42) u44 44) u46 46) u170 170),(R (R Z7060 u16 16) u80 80),(R (R (R (R u42 (R Z2177 u41 41) 42) u44 44) u46 46) u170 170),(R (R (R (R u42 (R Z2177 u41 41) 42) u44 44) u46 46) u170 170)⟩,⟨(R u127 Z3242 127),(R (R Z7795 u64 64) u94 94),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨Z559,(R (R Z4823 u8 8) u87 87),Z559,Z559⟩,⟨(R Z1437 u26 26),Z5758,(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u113 Z2550 113),(R (R Z7324 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3585⟩,⟨⟨(R Z906 u22 22),Z4991,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1625,(R (R Z6598 u64 64) u94 94),Z1625,Z1625⟩,⟨(R u62 Z2748 62),Z7427,(R u62 Z2748 62),(R u62 Z2748 62)⟩,(R Z4036 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4192,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z986,Z5025,Z986,Z986⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R (R Z6770 u16 16) u80 80) u94 94),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u127 Z2815 127),Z7475,(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨Z184,(R Z4388 u87 87),Z184,Z184⟩,⟨Z1140,(R Z5330 u87 87),Z1140,Z1140⟩,⟨(R (R Z1965 u46 46) u166 166),Z6938,(R (R Z1965 u46 46) u166 166),(R (R Z1965 u46 46) u166 166)⟩,⟨(R u43 Z3019 43),Z7676,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨Z389,(R (R Z4737 u8 8) u87 87),Z389,Z389⟩,⟨(R u90 Z1348 90),(R Z5538 u87 87),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R (R Z2294 u106 106) u112 112),(R Z7139 u94 94),(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨Z3324,(R Z7845 u64 64),Z3324,Z3324⟩⟩,⟨⟨(R u45 Z631 45),(R Z4869 u8 8),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1466,Z6054,Z1466,Z1466⟩,⟨Z2645,(R (R (R Z7353 u16 16) u80 80) u94 94),Z2645,Z2645⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4258 u87 87),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1003,(R Z5211 u22 22),Z1003,Z1003⟩,⟨(R u43 Z1801 43),Z6793,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2853,Z7526,Z2853,Z2853⟩⟩,⟨⟨(R u1 Z207 1),Z4498,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1159,Z5370,Z1159,Z1159⟩,⟨(R Z2047 u111 111),Z6994,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z3085,(R Z7736 u94 94),Z3085,Z3085⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4776 u8 8) u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1385 u155 155),(R Z5664 u102 102),(R Z1385 u155 155),(R Z1385 u155 155)⟩,⟨(R u49 Z2495 49),(R Z7262 u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3417⟩,⟨⟨(R (R (R u78 Z718 78) u80 80) u94 94),(R Z4929 u102 102),(R (R (R u78 Z718 78) u80 80) u94 94),(R (R (R u78 Z718 78) u80 80) u94 94)⟩,⟨(R Z1515 u94 94),Z6378,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨Z2669,(R (R Z7371 u16 16) u80 80),Z2669,Z2669⟩,(R Z3975 u8 8)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4313 u22 22) u87 87),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1031,Z5254,Z1031,Z1031⟩,⟨(R (R Z1862 u44 44) u164 164),(R Z6828 u64 64),(R (R Z1862 u44 44) u164 164),(R (R Z1862 u44 44) u164 164)⟩,⟨Z2878,(R Z7569 u94 94),Z2878,Z2878⟩⟩,⟨⟨(R u78 Z284 78),Z4554,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1239,(R (R Z5428 u22 22) u87 87),Z1239,Z1239⟩,⟨Z2085,(R Z7026 u64 64),Z2085,Z2085⟩,⟨(R u127 (R u109 Z3145 109) 127),(R Z7773 u94 94),(R u127 (R u109 Z3145 109) 127),(R u127 (R u109 Z3145 109) 127)⟩⟩,⟨⟨(R u43 Z528 43),(R (R Z4803 u8 8) u22 22),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1413,(R Z5717 u102 102),Z1413,Z1413⟩,⟨(R u113 Z2520 113),(R (R Z7310 u16 16) u80 80),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3522⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R Z4957 u22 22),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1589,(R Z6534 u94 94),Z1589,Z1589⟩,⟨(R Z2705 u181 181),(R (R Z7392 u16 16) u80 80),(R Z2705 u181 181),(R Z2705 u181 181)⟩,(R Z4007 u8 8)⟩⟩,⟨⟨⟨Z156,(R Z4334 u22 22),Z156,Z156⟩,⟨Z1077,Z5282,Z1077,Z1077⟩,⟨Z1888,(R (R Z6885 u16 16) u80 80),Z1888,Z1888⟩,⟨(R u113 Z2928 113),Z7647,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z330,Z4607,Z330,Z330⟩,⟨(R Z1278 u26 26),(R Z5466 u22 22),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u43 Z2224 43),(R (R (R Z7067 u16 16) u64 64) u80 80),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u127 Z3255 127),(R Z7816 u64 64),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R (R Z587 u16 16) u44 44) u140 140),(R (R Z4841 u8 8) u102 102),(R (R (R Z587 u16 16) u44 44) u140 140),(R (R (R Z587 u16 16) u44 44) u140 140)⟩,⟨(R u90 Z1443 90),Z5771,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u113 Z2554 113),(R (R (R Z7331 u16 16) u64 64) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3603⟩,⟨⟨Z922,Z4995,Z922,Z922⟩,⟨Z1636,Z6674,Z1636,Z1636⟩,⟨(R (R Z2781 u102 102) u126 126),(R Z7444 u94 94),(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4206,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z991,Z5039,Z991,Z991⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z6776 u16 16) u80 80),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u127 Z2821 127),(R Z7485 u64 64),(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩,⟨⟨Z188,(R Z4411 u87 87),Z188,Z188⟩,⟨(R Z1145 u94 94),(R Z5337 u87 87),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1996,Z6943,Z1996,Z1996⟩,⟨(R u107 Z3035 107),Z7682,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z398,(R Z4742 u8 8),Z398,Z398⟩,⟨(R (R u90 Z1355 90) u94 94),(R Z5544 u87 87),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R (R (R (R u45 (R Z2312 u41 41) 45) u46 46) u47 47) u173 173),(R (R Z7144 u64 64) u94 94),(R (R (R (R u45 (R Z2312 u41 41) 45) u46 46) u47 47) u173 173),(R (R (R (R u45 (R Z2312 u41 41) 45) u46 46) u47 47) u173 173)⟩,⟨Z3351,(R Z7852 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u45 Z638 45),(R (R Z4879 u8 8) u102 102),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1471,Z6126,Z1471,Z1471⟩,⟨Z2650,(R (R Z7357 u16 16) u80 80),Z2650,Z2650⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4266,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1007,(R Z5219 u22 22),Z1007,Z1007⟩,⟨(R u107 Z1818 107),Z6798,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R (R Z2864 u64 64) u184 184),(R Z7533 u94 94),(R (R Z2864 u64 64) u184 184),(R (R Z2864 u64 64) u184 184)⟩⟩,⟨⟨(R u65 Z232 65),Z4516,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1164,Z5378,Z1164,Z1164⟩,⟨(R u48 Z2051 48),(R Z7001 u94 94),(R u48 Z2051 48),(R u48 Z2051 48)⟩,⟨Z3095,Z7750,Z3095,Z3095⟩⟩,⟨⟨(R u42 Z474 42),(R (R Z4784 u8 8) u22 22),(R u42 Z474 42),(R u42 Z474 42)⟩,⟨Z1393,(R Z5672 u102 102),Z1393,Z1393⟩,⟨(R u113 Z2507 113),(R (R Z7295 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3491⟩,⟨⟨(R (R u78 Z722 78) u94 94),(R Z4938 u87 87),(R (R u78 Z722 78) u94 94),(R (R u78 Z722 78) u94 94)⟩,⟨(R u62 Z1523 62),Z6454,(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨Z2674,(R (R (R Z7376 u16 16) u64 64) u80 80),Z2674,Z2674⟩,(R Z3984 u8 8)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4321 u22 22),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1036,(R Z5260 u102 102),Z1036,Z1036⟩,⟨Z1870,(R Z6849 u94 94),Z1870,Z1870⟩,⟨Z2884,(R Z7599 u94 94),Z2884,Z2884⟩⟩,⟨⟨(R Z296 u102 102),(R Z4560 u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1243,(R (R Z5446 u22 22) u102 102),Z1243,Z1243⟩,⟨(R (R Z2099 u102 102) u112 112),(R Z7035 u64 64),(R (R Z2099 u102 102) u112 112),(R (R Z2099 u102 102) u112 112)⟩,⟨(R u62 Z3163 62),(R Z7782 u94 94),(R u62 Z3163 62),(R u62 Z3163 62)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4810 u8 8) u22 22),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1421,(R Z5728 u102 102),Z1421,Z1421⟩,⟨(R u49 Z2525 49),(R (R Z7315 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3547⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4963 u22 22),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1604,Z6558,Z1604,Z1604⟩,⟨(R u113 Z2714 113),Z7399,(R u113 Z2714 113),(R u113 Z2714 113)⟩,(R Z4011 u8 8)⟩⟩,⟨⟨⟨Z165,(R Z4344 u22 22),Z165,Z165⟩,⟨(R Z1091 u87 87),Z5307,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u45 Z1898 45),(R (R Z6917 u16 16) u80 80),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u62 Z2947 62),(R Z7654 u94 94),(R u62 Z2947 62),(R u62 Z2947 62)⟩⟩,⟨⟨Z341,Z4612,Z341,Z341⟩,⟨(R u90 Z1284 90),(R Z5478 u22 22),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u107 Z2229 107),Z7074,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u127 (R Z3262 u111 111) 127),(R Z7829 u64 64),(R u127 (R Z3262 u111 111) 127),(R u127 (R Z3262 u111 111) 127)⟩⟩,⟨⟨(R (R (R Z591 u16 16) u44 44) u140 140),(R Z4849 u8 8),(R (R (R Z591 u16 16) u44 44) u140 140),(R (R (R Z591 u16 16) u44 44) u140 140)⟩,⟨Z1448,(R Z5793 u102 102),Z1448,Z1448⟩,⟨(R u113 Z2558 113),(R (R Z7335 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3639⟩,⟨⟨Z932,Z5003,Z932,Z932⟩,⟨(R (R (R Z1650 u16 16) u64 64) u160 160),Z6716,(R (R (R Z1650 u16 16) u64 64) u160 160),(R (R (R Z1650 u16 16) u64 64) u160 160)⟩,⟨(R (R Z2786 u102 102) u126 126),(R Z7453 u94 94),(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4220,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z995,Z5196,Z995,Z995⟩,⟨(R u42 Z1749 42),Z6781,(R u42 Z1749 42),(R u42 Z1749 42)⟩,⟨Z2840,(R Z7503 u94 94),Z2840,Z2840⟩⟩,⟨⟨Z192,Z4474,Z192,Z192⟩,⟨Z1150,(R Z5355 u102 102),Z1150,Z1150⟩,⟨(R (R Z2017 u47 47) u167 167),Z6955,(R (R Z2017 u47 47) u167 167),(R (R Z2017 u47 47) u167 167)⟩,⟨(R u127 (R u107 Z3044 107) 127),Z7708,(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩,⟨⟨(R Z403 u80 80),(R Z4748 u8 8),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1360,(R Z5555 u87 87),Z1360,Z1360⟩,⟨(R u109 Z2317 109),(R (R (R Z7179 u16 16) u80 80) u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3373⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4898 u8 8),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1477,(R (R (R Z6258 u16 16) u80 80) u94 94),Z1477,Z1477⟩,⟨Z2660,(R (R (R Z7362 u16 16) u80 80) u94 94),Z2660,Z2660⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4272,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1018,(R Z5226 u87 87),Z1018,Z1018⟩,⟨(R u107 Z1830 107),(R Z6809 u94 94),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2869,(R (R Z7538 u64 64) u94 94),Z2869,Z2869⟩⟩,⟨⟨Z247,Z4528,Z247,Z247⟩,⟨Z1206,Z5386,Z1206,Z1206⟩,⟨(R u48 Z2057 48),(R Z7005 u94 94),(R u48 Z2057 48),(R u48 Z2057 48)⟩,⟨Z3100,Z7757,Z3100,Z3100⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R Z4789 u8 8),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1400,(R Z5680 u102 102),Z1400,Z1400⟩,⟨(R u113 Z2511 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3498⟩,⟨⟨(R (R (R Z747 u16 16) u47 47) u143 143),Z4943,(R (R (R Z747 u16 16) u47 47) u143 143),(R (R (R Z747 u16 16) u47 47) u143 143)⟩,⟨Z1574,Z6478,Z1574,Z1574⟩,⟨Z2678,(R (R Z7383 u16 16) u80 80),Z2678,Z2678⟩,(R (R Z3995 u8 8) u87 87)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4325 u22 22),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1040,Z5268,Z1040,Z1040⟩,⟨Z1879,(R (R Z6855 u64 64) u94 94),Z1879,Z1879⟩,⟨Z2888,(R (R Z7604 u64 64) u94 94),Z2888,Z2888⟩⟩,⟨⟨Z317,Z4576,Z317,Z317⟩,⟨Z1247,(R Z5454 u22 22),Z1247,Z1247⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7054 u16 16) u80 80),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R (R u62 (R Z3181 u46 46) 62) u64 64) u190 190),(R Z7788 u94 94),(R (R (R u62 (R Z3181 u46 46) 62) u64 64) u190 190),(R (R (R u62 (R Z3181 u46 46) 62) u64 64) u190 190)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4817 u8 8) u87 87),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1431,Z5747,Z1431,Z1431⟩,⟨(R u49 Z2530 49),(R (R Z7320 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3559⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4970 u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u127 Z1611 127),(R Z6582 u94 94),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨Z2731,(R Z7410 u64 64),Z2731,Z2731⟩,(R (R Z4020 u8 8) u102 102)⟩⟩,⟨⟨⟨Z173,(R Z4358 u22 22),Z173,Z173⟩,⟨Z1124,(R Z5317 u22 22),Z1124,Z1124⟩,⟨(R Z1939 u102 102),(R (R Z6924 u16 16) u80 80),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u90 Z2976 90),(R Z7666 u64 64),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R Z350 u87 87),(R Z4640 u102 102),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1306,(R Z5522 u87 87),Z1306,Z1306⟩,⟨(R u107 Z2234 107),(R Z7081 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u127 Z3299 127),(R Z7836 u64 64),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z607,(R Z4855 u8 8),Z607,Z607⟩,⟨(R u90 Z1452 90),(R Z5819 u102 102),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u49 Z2588 49),(R (R Z7339 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3765⟩,⟨⟨Z959,Z5009,Z959,Z959⟩,⟨Z1660,(R Z6730 u64 64),Z1660,Z1660⟩,⟨Z2794,(R Z7457 u94 94),Z2794,Z2794⟩,Z4084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4106,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z983 u87 87),Z5018,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R (R Z1675 u80 80) u94 94),(R (R Z6766 u16 16) u80 80),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨Z2810,Z7468,Z2810,Z2810⟩⟩,⟨⟨Z178,(R Z4384 u87 87),Z178,Z178⟩,⟨Z1133,(R Z5324 u22 22),Z1133,Z1133⟩,⟨Z1959,Z6932,Z1959,Z1959⟩,⟨(R u43 Z3007 43),Z7673,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z383,(R Z4734 u8 8),Z383,Z383⟩,⟨(R u90 Z1342 90),(R Z5529 u87 87),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u107 Z2276 107),Z7111,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3321,(R Z7842 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R Z616 u80 80),(R Z4864 u8 8),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1458,Z6014,Z1458,Z1458⟩,⟨(R u113 Z2617 113),(R (R Z7345 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4244,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1000,Z5205,Z1000,Z1000⟩,⟨(R (R Z1782 u102 102) u106 106),Z6789,(R (R Z1782 u102 102) u106 106),(R (R Z1782 u102 102) u106 106)⟩,⟨Z2847,(R Z7522 u94 94),Z2847,Z2847⟩⟩,⟨⟨(R u1 Z200 1),(R Z4483 u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1155,Z5364,Z1155,Z1155⟩,⟨(R Z2043 u111 111),Z6979,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R (R (R Z3077 u44 44) u64 64) u188 188),(R Z7733 u94 94),(R (R (R Z3077 u44 44) u64 64) u188 188),(R (R (R Z3077 u44 44) u64 64) u188 188)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4773 u8 8),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1381 u155 155),Z5659,(R Z1381 u155 155),(R Z1381 u155 155)⟩,⟨(R u109 Z2326 109),(R Z7206 u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3388⟩,⟨⟨(R u109 Z664 109),Z4926,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1510,Z6362,Z1510,Z1510⟩,⟨Z2666,(R (R (R Z7367 u16 16) u80 80) u94 94),Z2666,Z2666⟩,(R Z3895 u8 8)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4300,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1024,Z5248,Z1024,Z1024⟩,⟨Z1856,Z6822,Z1856,Z1856⟩,⟨Z2875,(R Z7556 u64 64),Z2875,Z2875⟩⟩,⟨⟨(R u78 Z275 78),Z4543,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨(R (R Z1224 u8 8) u22 22),(R (R Z5419 u22 22) u87 87),(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R Z2072 u8 8),Z7018,(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z3105,(R Z7767 u64 64),Z3105,Z3105⟩⟩,⟨⟨(R u43 Z519 43),(R (R (R Z4799 u8 8) u22 22) u87 87),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1410,Z5710,Z1410,Z1410⟩,⟨(R u113 Z2517 113),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3517⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R Z4954 u22 22),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1583,Z6518,Z1583,Z1583⟩,⟨(R u49 Z2687 49),(R (R Z7388 u16 16) u80 80),(R u49 Z2687 49),(R u49 Z2687 49)⟩,(R Z4004 u8 8)⟩⟩,⟨⟨⟨Z141,(R Z4330 u22 22),Z141,Z141⟩,⟨(R Z1065 u22 22),(R Z5277 u102 102),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1885,Z6878,Z1885,Z1885⟩,⟨(R u49 Z2902 49),(R Z7626 u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z324 u8 8),Z4594,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1266,(R Z5461 u22 22),Z1266,Z1266⟩,⟨(R (R (R (R u42 (R Z2178 u41 41) 42) u44 44) u46 46) u170 170),(R (R Z7061 u16 16) u80 80),(R (R (R (R u42 (R Z2178 u41 41) 42) u44 44) u46 46) u170 170),(R (R (R (R u42 (R Z2178 u41 41) 42) u44 44) u46 46) u170 170)⟩,⟨(R u127 Z3244 127),(R Z7802 u64 64),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨Z565,(R Z4838 u8 8),Z565,Z565⟩,⟨(R u90 Z1440 90),(R Z5764 u102 102),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u113 Z2551 113),(R (R Z7326 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3598⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z4992,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1626,(R Z6626 u64 64),Z1626,Z1626⟩,⟨(R Z2757 u22 22),Z7429,(R Z2757 u22 22),(R Z2757 u22 22)⟩,(R Z4037 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4194 u22 22),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z988 u87 87),Z5026,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z6771 u16 16) u80 80),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2816,Z7476,Z2816,Z2816⟩⟩,⟨⟨Z185,(R (R Z4392 u87 87) u102 102),Z185,Z185⟩,⟨(R Z1142 u94 94),(R Z5331 u87 87),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R (R Z1967 u46 46) u166 166),Z6939,(R (R Z1967 u46 46) u166 166),(R (R Z1967 u46 46) u166 166)⟩,⟨(R u107 Z3028 107),(R Z7677 u64 64),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z391,(R Z4739 u8 8),Z391,Z391⟩,⟨(R u90 Z1349 90),(R Z5539 u87 87),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u45 Z2309 45),(R Z7140 u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3325,(R Z7848 u64 64),Z3325,Z3325⟩⟩,⟨⟨(R u45 Z633 45),(R Z4872 u8 8),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1467,Z6062,Z1467,Z1467⟩,⟨Z2646,(R (R Z7354 u16 16) u80 80),Z2646,Z2646⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4259 u87 87),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1004,(R Z5212 u22 22),Z1004,Z1004⟩,⟨(R u43 Z1802 43),Z6794,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2856,Z7527,Z2856,Z2856⟩⟩,⟨⟨(R u1 Z213 1),Z4500,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1160,Z5373,Z1160,Z1160⟩,⟨(R Z2048 u111 111),Z6995,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z3089,(R (R Z7740 u64 64) u94 94),Z3089,Z3089⟩⟩,⟨⟨Z455,(R Z4777 u8 8),Z455,Z455⟩,⟨Z1387,Z5665,Z1387,Z1387⟩,⟨(R u49 Z2499 49),(R (R Z7264 u64 64) u94 94),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3420⟩,⟨⟨(R (R u78 Z719 78) u80 80),Z4933,(R (R u78 Z719 78) u80 80),(R (R u78 Z719 78) u80 80)⟩,⟨(R Z1516 u94 94),Z6386,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨Z2671,(R (R Z7372 u16 16) u80 80),Z2671,Z2671⟩,(R Z3976 u8 8)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4314 u22 22) u87 87),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1032,Z5255,Z1032,Z1032⟩,⟨(R (R Z1863 u44 44) u164 164),(R Z6839 u94 94),(R (R Z1863 u44 44) u164 164),(R (R Z1863 u44 44) u164 164)⟩,⟨Z2879,Z7570,Z2879,Z2879⟩⟩,⟨⟨Z285,Z4555,Z285,Z285⟩,⟨Z1240,(R Z5443 u22 22),Z1240,Z1240⟩,⟨Z2094,(R Z7030 u64 64),Z2094,Z2094⟩,⟨(R u127 (R u109 Z3147 109) 127),(R Z7774 u94 94),(R u127 (R u109 Z3147 109) 127),(R u127 (R u109 Z3147 109) 127)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4804 u8 8) u22 22),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1418,Z5718,Z1418,Z1418⟩,⟨(R u113 Z2521 113),(R (R (R Z7311 u16 16) u80 80) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3525⟩,⟨⟨(R Z776 u111 111),(R (R Z4958 u22 22) u102 102),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1599,Z6542,Z1599,Z1599⟩,⟨(R u113 Z2708 113),(R (R (R Z7394 u16 16) u64 64) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R Z4008 u8 8)⟩⟩,⟨⟨⟨Z161,(R Z4336 u22 22),Z161,Z161⟩,⟨Z1078,(R Z5288 u102 102),Z1078,Z1078⟩,⟨Z1889,Z6886,Z1889,Z1889⟩,⟨(R u113 Z2937 113),Z7649,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z331,Z4608,Z331,Z331⟩,⟨(R Z1279 u26 26),(R Z5469 u22 22),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R (R (R (R u43 (R Z2225 u41 41) 43) u44 44) u47 47) u171 171),Z7068,(R (R (R (R u43 (R Z2225 u41 41) 43) u44 44) u47 47) u171 171),(R (R (R (R u43 (R Z2225 u41 41) 43) u44 44) u47 47) u171 171)⟩,⟨(R u127 (R Z3258 u111 111) 127),Z7819,(R u127 (R Z3258 u111 111) 127),(R u127 (R Z3258 u111 111) 127)⟩⟩,⟨⟨(R (R (R Z588 u16 16) u44 44) u140 140),(R Z4842 u8 8),(R (R (R Z588 u16 16) u44 44) u140 140),(R (R (R Z588 u16 16) u44 44) u140 140)⟩,⟨Z1445,Z5783,Z1445,Z1445⟩,⟨(R u113 Z2555 113),(R (R Z7332 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3613⟩,⟨⟨(R u90 Z923 90),Z4998,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R (R Z1647 u64 64) u160 160),Z6682,(R (R Z1647 u64 64) u160 160),(R (R Z1647 u64 64) u160 160)⟩,⟨(R Z2782 u126 126),Z7445,(R Z2782 u126 126),(R Z2782 u126 126)⟩,(R Z4062 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4208,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z992,Z5051,Z992,Z992⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6777 u16 16) u80 80),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u127 Z2827 127),(R Z7492 u94 94),(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨Z189,(R Z4412 u87 87),Z189,Z189⟩,⟨(R Z1146 u94 94),Z5352,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2006,Z6947,Z2006,Z2006⟩,⟨(R u127 (R u107 Z3037 107) 127),(R Z7684 u64 64),(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩,⟨⟨(R Z400 u80 80),(R (R Z4743 u8 8) u102 102),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R (R u90 Z1356 90) u94 94),(R Z5547 u87 87),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u109 Z2314 109),(R Z7151 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3352⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z4880 u8 8) u102 102),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1472,Z6154,Z1472,Z1472⟩,⟨Z2651,(R (R Z7358 u16 16) u80 80),Z2651,Z2651⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4267,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1008,(R Z5223 u87 87),Z1008,Z1008⟩,⟨(R u107 Z1819 107),Z6801,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R (R Z2865 u64 64) u184 184),(R Z7534 u94 94),(R (R Z2865 u64 64) u184 184),(R (R Z2865 u64 64) u184 184)⟩⟩,⟨⟨(R u65 Z237 65),Z4518,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1167,Z5379,Z1167,Z1167⟩,⟨Z2052,(R Z7002 u94 94),Z2052,Z2052⟩,⟨Z3096,(R Z7753 u64 64),Z3096,Z3096⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (R Z4785 u8 8) u87 87),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1394,Z5673,Z1394,Z1394⟩,⟨(R u113 Z2508 113),(R (R Z7297 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3493⟩,⟨⟨(R (R (R u78 Z723 78) u80 80) u94 94),Z4940,(R (R (R u78 Z723 78) u80 80) u94 94),(R (R (R u78 Z723 78) u80 80) u94 94)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),(R Z6458 u94 94),(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨Z2675,(R (R Z7377 u16 16) u80 80),Z2675,Z2675⟩,(R Z3988 u8 8)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4322 u22 22),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1037,Z5261,Z1037,Z1037⟩,⟨Z1873,(R Z6850 u94 94),Z1873,Z1873⟩,⟨Z2885,(R Z7600 u94 94),Z2885,Z2885⟩⟩,⟨⟨Z300,Z4564,Z300,Z300⟩,⟨Z1244,(R Z5447 u22 22),Z1244,Z1244⟩,⟨(R Z2100 u112 112),(R Z7036 u64 64),(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨(R u62 Z3165 62),(R Z7783 u94 94),(R u62 Z3165 62),(R u62 Z3165 62)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4814 u8 8) u87 87),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1422,(R Z5729 u102 102),Z1422,Z1422⟩,⟨(R u49 Z2526 49),(R (R Z7316 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3553⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4967 u87 87),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u127 Z1605 127),Z6562,(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u113 Z2720 113),Z7401,(R u113 Z2720 113),(R u113 Z2720 113)⟩,(R Z4012 u8 8)⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z4354 u22 22),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1093,(R (R Z5313 u22 22) u87 87),Z1093,Z1093⟩,⟨(R u45 Z1904 45),(R (R Z6920 u16 16) u80 80),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u62 (R u42 Z2952 42) 62),(R Z7655 u94 94),(R u62 (R u42 Z2952 42) 62),(R u62 (R u42 Z2952 42) 62)⟩⟩,⟨⟨Z344,(R Z4624 u102 102),Z344,Z344⟩,⟨(R u90 Z1286 90),(R (R Z5485 u22 22) u102 102),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u107 Z2230 107),Z7075,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z7832 u64 64),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨Z593,(R Z4850 u8 8),Z593,Z593⟩,⟨Z1449,Z5798,Z1449,Z1449⟩,⟨Z2574,(R (R Z7336 u16 16) u80 80),Z2574,Z2574⟩,Z3641⟩,⟨⟨Z936,(R Z5004 u102 102),Z936,Z936⟩,⟨(R (R (R Z1651 u16 16) u64 64) u160 160),(R Z6722 u94 94),(R (R (R Z1651 u16 16) u64 64) u160 160),(R (R (R Z1651 u16 16) u64 64) u160 160)⟩,⟨Z2787,(R Z7454 u94 94),Z2787,Z2787⟩,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4224 u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z996,Z5197,Z996,Z996⟩,⟨Z1754,Z6783,Z1754,Z1754⟩,⟨Z2841,Z7504,Z2841,Z2841⟩⟩,⟨⟨Z193,Z4476,Z193,Z193⟩,⟨Z1151,Z5356,Z1151,Z1151⟩,⟨(R (R Z2018 u47 47) u167 167),(R Z6958 u64 64),(R (R Z2018 u47 47) u167 167),(R (R Z2018 u47 47) u167 167)⟩,⟨Z3052,Z7718,Z3052,Z3052⟩⟩,⟨⟨(R Z404 u80 80),(R Z4768 u8 8),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1362,(R Z5556 u87 87),Z1362,Z1362⟩,⟨(R u109 Z2322 109),(R (R Z7180 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3375⟩,⟨⟨(R u109 Z657 109),Z4921,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1489 u157 157),(R (R Z6270 u16 16) u80 80),(R Z1489 u157 157),(R Z1489 u157 157)⟩,⟨Z2661,(R (R (R Z7363 u16 16) u80 80) u94 94),Z2661,Z2661⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4276,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1019,(R (R Z5227 u87 87) u102 102),Z1019,Z1019⟩,⟨Z1837,Z6810,Z1837,Z1837⟩,⟨Z2871,Z7540,Z2871,Z2871⟩⟩,⟨⟨(R (R (R Z268 u8 8) u14 14) u22 22),Z4537,(R (R (R Z268 u8 8) u14 14) u22 22),(R (R (R Z268 u8 8) u14 14) u22 22)⟩,⟨Z1208,Z5387,Z1208,Z1208⟩,⟨(R u48 Z2060 48),(R Z7006 u94 94),(R u48 Z2060 48),(R u48 Z2060 48)⟩,⟨Z3101,(R Z7758 u64 64),Z3101,Z3101⟩⟩,⟨⟨(R u78 Z496 78),(R Z4790 u8 8),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1403,(R Z5683 u102 102),Z1403,Z1403⟩,⟨(R u113 Z2512 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3500⟩,⟨⟨(R (R (R Z748 u16 16) u47 47) u143 143),(R Z4944 u102 102),(R (R (R Z748 u16 16) u47 47) u143 143),(R (R (R Z748 u16 16) u47 47) u143 143)⟩,⟨Z1575,Z6486,Z1575,Z1575⟩,⟨Z2679,(R (R Z7384 u16 16) u80 80),Z2679,Z2679⟩,(R (R Z3996 u8 8) u87 87)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4326 u22 22),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1041,(R Z5269 u102 102),Z1041,Z1041⟩,⟨Z1880,Z6865,Z1880,Z1880⟩,⟨Z2889,Z7608,Z2889,Z2889⟩⟩,⟨⟨Z318,Z4577,Z318,Z318⟩,⟨(R Z1249 u87 87),(R Z5455 u22 22),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7056 u16 16) u80 80),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R (R u62 (R Z3182 u46 46) 62) u64 64) u190 190),(R (R Z7790 u64 64) u94 94),(R (R (R u62 (R Z3182 u46 46) 62) u64 64) u190 190),(R (R (R u62 (R Z3182 u46 46) 62) u64 64) u190 190)⟩⟩,⟨⟨(R u107 Z556 107),(R (R (R Z4818 u8 8) u87 87) u102 102),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1432,(R Z5753 u102 102),Z1432,Z1432⟩,⟨(R u49 Z2531 49),(R (R Z7321 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3560⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4971 u87 87) u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u127 Z1614 127),(R Z6586 u94 94),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨Z2734,(R Z7414 u94 94),Z2734,Z2734⟩,(R Z4023 u8 8)⟩⟩,⟨⟨⟨Z174,(R Z4359 u22 22),Z174,Z174⟩,⟨Z1125,(R Z5318 u22 22),Z1125,Z1125⟩,⟨Z1949,(R (R Z6926 u16 16) u80 80),Z1949,Z1949⟩,⟨(R u90 Z2987 90),Z7667,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R Z351 u87 87),Z4660,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u90 Z1335 90),(R Z5523 u87 87),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u107 Z2238 107),(R Z7086 u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3308,Z7837,Z3308,Z3308⟩⟩,⟨⟨(R Z612 u80 80),(R Z4856 u8 8),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u90 Z1453 90),Z5974,(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u113 Z2602 113),(R (R Z7340 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3769⟩,⟨⟨Z960,Z5012,Z960,Z960⟩,⟨Z1669,Z6733,Z1669,Z1669⟩,⟨Z2797,(R Z7458 u94 94),Z2797,Z2797⟩,Z4086⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25975 ok25975)
