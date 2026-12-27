import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s19833 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 98965710602256) (lf 57349) (lf 57349)) (node (lf 123705863905425) (lf 950360687451242532) (lf 123705863905425) (lf 123705863905425)) (lf 59928551661581) (lf 14093884496544902529118)) (node (node (lf 92919001325703) (lf 9371810764144247308312) (lf 92919001325703) (lf 92919001325703)) (node (lf 828755251310133384) (lf 8560226073697495678984) (lf 828755251310133384) (lf 828755251310133384)) (lf 64327135043605) (lf 3260709)) (node (node (lf 10671480971) (lf 7822284265248361283614) (lf 10671480971) (lf 10671480971)) (node (lf 12148170917) (lf 127554087092272) (lf 12148170917) (lf 12148170917)) (lf 778319) (lf 3178861)) (node (node (lf 2080563207) (lf 139650460008506) (lf 2080563207) (lf 2080563207)) (node (lf 1581241) (lf 1044936275599491120) (lf 1581241) (lf 1581241)) (lf 860263) (lf 113261241024547))) (node (node (node (lf 1597575) (lf 9371783738148436525072) (lf 1597575) (lf 1597575)) (node (lf 10773348927599102173218) (lf 14160920624) (lf 10773348927599102173218) (lf 10773348927599102173218)) (lf 100949364644900102929432590) (lf 3195139)) (node (node (lf 2885804043) (lf 12080021532) (lf 2885804043) (lf 2885804043)) (node (lf 11611234445) (lf 801717707270930444) (lf 11611234445) (lf 11611234445)) (lf 974871) (lf 3195187)) (node (node (lf 88520417992845) (lf 7379535391378320605224) (lf 88520417992845) (lf 88520417992845)) (node (lf 3825541145) (lf 130852622024812) (lf 3825541145) (lf 3825541145)) (lf 843877) (lf 3187075)) (node (node (lf 101715094462613) (lf 139651802185806) (lf 101715094462613) (lf 101715094462613)) (node (lf 117111747289221) (lf 882806689819557944) (lf 117111747289221) (lf 117111747289221)) (lf 7449960491) (lf 13422362691))) (node (node (node (lf 9463472261) (lf 86871619387416) (lf 9463472261) (lf 9463472261)) (node (lf 1324114368224616482) (lf 7674485120582419595272) (lf 1324114368224616482) (lf 1324114368224616482)) (lf 53331750412305) (lf 3178765)) (node (node (lf 15944059559941) (lf 918844280247222300) (lf 15944059559941) (lf 15944059559941)) (node (lf 130854635782286) (lf 936836693356052500) (lf 130854635782286) (lf 130854635782286)) (lf 5973385241) (lf 3342661)) (node (node (lf 3422724115) (lf 13423181896) (lf 3422724115) (lf 3422724115)) (node (lf 94905178124557991190806554) (lf 7674647265562168016932) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 1990887) (lf 107212584484888)) (node (node (lf 2080612379) (lf 7822320312737077985344) (lf 2080612379) (lf 2080612379)) (lf 44535120437257) (lf 7449944113) (lf 900827140743299136))) (node (node (node (lf 11208351879) (lf 102264782405656) (lf 11208351879) (lf 11208351879)) (node (lf 26940786647049) (lf 747672308155727880) (lf 26940786647049) (lf 26940786647049)) (lf 123709085573265) (lf 3490073)) (node (node (lf 918828891648401546) (lf 7379508364282998194206) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1089970077883973778) (lf 7231952420594004721684) (lf 1089970077883973778) (lf 1089970077883973778)) (lf 1007699) (lf 3539285)) (node (node (lf 83418980840616371656237060) (lf 7600896326860307644468) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 69823350956063) (lf 828753594659766310) (lf 69823350956063) (lf 69823350956063)) (lf 6778560549) (lf 10940039198)) (node (node (lf 10551960965571011592206) (lf 950352988990685192) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 8560262142083443769540) (lf 13724904574675183108148) (lf 711647907975233552)))) (node (node (node (node (lf 155655) (lf 7600869285471334072336) (lf 155655) (lf 155655)) (node (lf 1008911880453030032) (lf 950352991003951142) (lf 1008911880453030032) (lf 1008911880453030032)) (lf 114912724082829) (lf 115457101795695841518534718)) (node (node (lf 92919001325701) (lf 9371873814539030609944) (lf 92919001325701) (lf 92919001325701)) (node (lf 1044936279962452104) (lf 720654015100207116) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 118761551708356) (lf 3211559)) (node (node (lf 13892837519) (lf 8265069173412979130398) (lf 13892837519) (lf 13892837519)) (node (lf 12416622741) (lf 828760198708920370) (lf 12416622741) (lf 12416622741)) (lf 1827023) (lf 3375473)) (node (node (lf 10671546515) (lf 116561118134336) (lf 10671546515) (lf 10671546515)) (node (lf 1614019) (lf 114356994572336) (lf 1614019) (lf 1614019)) (lf 7047028777) (lf 139651064365182))) (node (node (node (lf 1597587) (lf 8265006115321614434320) (lf 1597587) (lf 1597587)) (node (lf 99517413531813) (lf 116010422992946) (lf 99517413531813) (lf 99517413531813)) (lf 131405532717199) (lf 3260675)) (node (node (lf 10403029131) (lf 13422362652) (lf 10403029131) (lf 10403029131)) (node (lf 11476983951) (lf 87970460073998) (lf 11476983951) (lf 11476983951)) (lf 2023641) (lf 3391803)) (node (node (lf 114909770817679) (lf 8265006128515753967656) (lf 114909770817679) (lf 114909770817679)) (node (lf 864792845361676440) (lf 8560036937906308562980) (lf 864792845361676440) (lf 864792845361676440)) (lf 876647) (lf 3383707)) (node (node (lf 101715094446217) (lf 7379562422871689527354) (lf 101715094446217) (lf 101715094446217)) (node (lf 8412670170696942895236) (lf 1044936275868319800) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15772246187) (lf 14227767331))) (node (node (node (lf 10000375941) (lf 9371657641756916432920) (lf 10000375941) (lf 10000375941)) (node (lf 1035920284480454790) (lf 666607519426314248) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 6510223437) (lf 3244303)) (node (node (lf 9887797112474236461066) (lf 1144026463994478620) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 4362477585) (lf 6789140490831622602772) (lf 4362477585) (lf 4362477585)) (lf 729161) (lf 3244363)) (node (node (lf 12013756563) (lf 15033794656) (lf 12013756563) (lf 12013756563)) (node (lf 855786745484361882) (lf 801730901410463780) (lf 855786745484361882) (lf 855786745484361882)) (lf 1925315) (lf 10201096216)) (node (node (lf 10671579275) (lf 9371864829330008408128) (lf 10671579275) (lf 10671579275)) (lf 99135754527523827993837576) (lf 7315529777) (lf 1008916280780783688))) (node (node (node (lf 7305658333200028598407) (lf 116558433779736) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57727112224777) (lf 7674611221371986198536) (lf 57727112224777) (lf 57727112224777)) (lf 123709085524113) (lf 3440925)) (node (node (lf 43431850270727) (lf 102265185058846) (lf 43431850270727) (lf 43431850270727)) (node (lf 31339638579237) (lf 882786898610257940) (lf 31339638579237) (lf 31339638579237)) (lf 104576584825608356753915930) (lf 3318163)) (node (node (lf 117108257235077) (lf 7600923348458071916596) (lf 117108257235077) (lf 117108257235077)) (node (lf 12819325087) (lf 8560118003799113007142) (lf 12819325087) (lf 12819325087)) (lf 1892455) (lf 11274616867)) (node (node (lf 105014166282395) (lf 950352989259120652) (lf 105014166282395) (lf 105014166282395)) (lf 1663051) (lf 17114783987) (lf 1008885487810871312)))) (node (node (node (node (lf 77978150488493595035746308) (lf 109960827043856) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 417827) (lf 950367284923760682) (lf 417827) (lf 417827)) (lf 936861435992506508) (lf 1148553160883421374)) (node (node (lf 110512261243017) (lf 954849988058529820) (lf 110512261243017) (lf 110512261243017)) (node (lf 1342130966965346338) (lf 87970325856268) (lf 1342130966965346338) (lf 1342130966965346338)) (lf 729159) (lf 3244331)) (node (node (lf 26939175854089) (lf 102265856147496) (lf 26939175854089) (lf 26939175854089)) (node (lf 35737953542185) (lf 101165808123960) (lf 35737953542185) (lf 35737953542185)) (lf 12986944728738600517712) (lf 3252619)) (node (node (lf 10330428896601853558792) (lf 116561655005256) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 46734412161093) (lf 828760195219259442) (lf 46734412161093) (lf 46734412161093)) (lf 128108541542568) (lf 1144013272338382900))) (node (node (node (lf 2483101701) (lf 9371864802941729341456) (lf 2483101701) (lf 2483101701)) (node (lf 99517413499013) (lf 122607895478328) (lf 99517413499013) (lf 99517413499013)) (lf 8781650092566125297806) (lf 3350935)) (node (node (lf 11476787339) (lf 15033171996) (lf 11476787339) (lf 11476787339)) (node (lf 16040419471) (lf 6789203537927871021070) (lf 16040419471) (lf 16040419471)) (lf 2023623) (lf 3408193)) (node (node (lf 114909770817673) (lf 7822338313941447966760) (lf 114909770817673) (lf 114909770817673)) (node (lf 105565532782744) (lf 801730896981262372) (lf 105565532782744) (lf 105565532782744)) (lf 876611) (lf 3506559)) (node (node (lf 119307817394313) (lf 9371810782835944980538) (lf 119307817394313) (lf 119307817394313)) (lf 6912811079) (lf 8523735119) (lf 15033720928))) (node (node (node (lf 13221666949) (lf 11543969816) (lf 13221666949) (lf 13221666949)) (node (lf 22542605918217) (lf 936836692550746120) (lf 22542605918217) (lf 22542605918217)) (lf 53331750363153) (lf 3195157)) (node (node (lf 112709673787531) (lf 92369580261406) (lf 112709673787531) (lf 112709673787531)) (node (lf 11289668610479358230546) (lf 765693308298412052) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 14564368585) (lf 3359055)) (node (node (lf 29139004497941) (lf 109963242962996) (lf 29139004497941) (lf 29139004497941)) (node (lf 1532077) (lf 8560118002699601379364) (lf 1532077) (lf 1532077)) (lf 1876069) (lf 13087637532)) (node (node (lf 837756402512576650) (lf 9371900858127027437632) (lf 837756402512576650) (lf 837756402512576650)) (lf 128107132035271) (lf 7852679219) (lf 1144030866671910996))) (node (node (node (lf 40133852274697) (lf 7379535382582227583000) (lf 40133852274697) (lf 40133852274697)) (node (lf 101716168335525) (lf 6789203534629336137736) (lf 101716168335525) (lf 101716168335525)) (lf 1008921229322158224) (lf 3408159)) (node (node (lf 87420906365067) (lf 116558836432926) (lf 87420906365067) (lf 87420906365067)) (node (lf 64324987412517) (lf 801730904363253796) (lf 64324987412517) (lf 64324987412517)) (lf 122059885199514) (lf 3473761)) (node (node (lf 954862087250813074) (lf 9371864822732938641460) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 35738356228145) (lf 6789203553321033809962) (lf 35738356228145) (lf 35738356228145)) (lf 16040927463) (lf 927833893154439208)) (node (node (lf 8191210140627843104910) (lf 950352989795991572) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 15772262603) (lf 1693418338862825560) (lf 7084261372214724771856)))) (node (node (node (node (lf 1335429) (lf 7084387473004291375120) (lf 1335429) (lf 1335429)) (node (lf 1466531) (lf 1071972721200316458) (lf 1466531) (lf 1466531)) (lf 1695823) (lf 1843393)) (node (node (lf 7379454317793767399558) (lf 900812289282998300) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 15772000427) (lf 6789140486433576091660) (lf 15772000427) (lf 15772000427)) (lf 974931) (lf 3211569)) (node (node (lf 44533509398537) (lf 113260972589096) (lf 44533509398537) (lf 44533509398537)) (node (lf 3825639449) (lf 1044949473497514064) (lf 3825639449) (lf 3825639449)) (lf 1585320401457315920) (lf 3449251)) (node (node (lf 10330573028832560988168) (lf 123158993305676) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 117111747322053) (lf 936846586813218866) (lf 117111747322053) (lf 117111747322053)) (lf 1925227) (lf 13087752250))) (node (node (node (lf 4630618117) (lf 864774695634042904) (lf 4630618117) (lf 4630618117)) (node (lf 8412526037914533249156) (lf 14160920684) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 5436465229) (lf 3178761)) (node (node (lf 7453250302387237781643) (lf 954865381221548060) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16040583311) (lf 936826795603918862) (lf 16040583311) (lf 16040583311)) (lf 1777753) (lf 3547567)) (node (node (lf 936836693155233932) (lf 954862088592457780) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 11584834533905444192282) (lf 90167738499108) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 1990885) (lf 864780748316999696)) (node (node (lf 7969822186296669536392) (lf 7600977394952135344186) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 8486430125394151096454) (lf 1144045712696983758) (lf 918836589504331834))) (node (node (node (lf 2617319431) (lf 7527082313574408159256) (lf 2617319431) (lf 2617319431)) (node (lf 57727649128487) (lf 6789140484234552836104) (lf 57727649128487) (lf 57727649128487)) (lf 123709085573325) (lf 3375385)) (node (node (lf 112711552868493) (lf 11544018974) (lf 112711552868493) (lf 112711552868493)) (node (lf 133603213615283) (lf 81371645476884) (lf 133603213615283) (lf 133603213615283)) (lf 14564270233) (lf 3375445)) (node (node (lf 46731190509573) (lf 123157382692916) (lf 46731190509573) (lf 46731190509573)) (node (lf 1482925) (lf 855774096939008036) (lf 1482925) (lf 1482925)) (lf 7315693637) (lf 116559171977244)) (node (node (lf 1279072873654468620) (lf 8265069196502723313736) (lf 1279072873654468620) (lf 1279072873654468620)) (lf 128107668906181) (lf 7852679221) (lf 83572547584016))) (node (node (node (lf 79791760605869320014209030) (lf 7527136356769936703512) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 128104447402121) (lf 828737105475076104) (lf 128104447402121) (lf 128104447402121)) (lf 1728707) (lf 3522847)) (node (node (lf 113809185431687) (lf 7379535385880762466334) (lf 113809185431687) (lf 113809185431687)) (node (lf 64325255864341) (lf 828755800662409258) (lf 64325255864341) (lf 64325255864341)) (lf 6241820749) (lf 3162467)) (node (node (lf 1677910035) (lf 112162668904506) (lf 1677910035) (lf 1677910035)) (node (lf 1441187619047669808) (lf 828755797709619242) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 16040911047) (lf 107214464712756)) (node (node (lf 106113677910169) (lf 116009886548010) (lf 106113677910169) (lf 106113677910169)) (lf 1679437) (lf 1693417238545760312) (lf 6862945479326081286160))))) (node (node (node (node (node (lf 90117) (lf 6862999522521609830416) (lf 90117) (lf 90117)) (node (lf 864779649745617040) (lf 1004403882979688484) (lf 864779649745617040) (lf 864779649745617040)) (lf 100344827939109294114947140) (lf 14093884496544902398014)) (node (node (lf 110511187370119) (lf 7527172385566955733016) (lf 110511187370119) (lf 110511187370119)) (node (lf 1044936279962468516) (lf 936823496532164616) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 102762974726248130400632900) (lf 3309861)) (node (node (lf 113810124955787) (lf 8265006123018195828766) (lf 113810124955787) (lf 113810124955787)) (node (lf 12148170901) (lf 10738303024) (lf 12148170901) (lf 12148170901)) (lf 1040479) (lf 3244397)) (node (node (lf 10268893331) (lf 109964048269376) (lf 10268893331) (lf 10268893331)) (node (lf 1581217) (lf 101162317971504) (lf 1581217) (lf 1581217)) (lf 860261) (lf 113261241024579))) (node (node (node (lf 1204363) (lf 7379562399781945344016) (lf 1204363) (lf 1204363)) (node (lf 10773348921001831055364) (lf 950360688390766642) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 100949364644899552838074382) (lf 3219847)) (node (node (lf 5033287691) (lf 864790088797028380) (lf 5033287691) (lf 5033287691)) (node (lf 11611185293) (lf 828739304498331660) (lf 11611185293) (lf 11611185293)) (lf 103367511432038938879508502) (lf 3227955)) (node (node (lf 114908697059469) (lf 7600896320263237877800) (lf 114908697059469) (lf 114908697059469)) (node (lf 11511056563710483300376) (lf 747687701318516772) (lf 11511056563710483300376) (lf 11511056563710483300376)) (lf 876645) (lf 3219847)) (node (node (lf 88520954929289) (lf 123159530176596) (lf 88520954929289) (lf 88520954929289)) (node (lf 8412670172896167502018) (lf 8560226100085774745656) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7181262891) (lf 13423370312))) (node (node (node (lf 10000343173) (lf 6862900447727854010392) (lf 10000343173) (lf 10000343173)) (node (lf 10847144904496058220550) (lf 6567707497755597504520) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 5436465169) (lf 3195149)) (node (node (lf 42333143965709) (lf 927851479636181020) (lf 42333143965709) (lf 42333143965709)) (node (lf 130854635749518) (lf 1044923084413141012) (lf 130854635749518) (lf 130854635749518)) (lf 6510288969) (lf 3408201)) (node (node (lf 10403094675) (lf 13691617356) (lf 10403094675) (lf 10403094675)) (node (lf 12819325107) (lf 8560090981101837107236) (lf 12819325107) (lf 12819325107)) (lf 1892547) (lf 810731499300347928)) (node (node (lf 3959660571) (lf 7600977398250670227520) (lf 3959660571) (lf 3959660571)) (lf 57729259970569) (lf 7449747505) (lf 927847087293972544))) (node (node (node (lf 13355835527) (lf 105563317338136) (lf 13355835527) (lf 13355835527)) (node (lf 57727649128485) (lf 6789149491433807593480) (lf 57727649128485) (lf 57727649128485)) (lf 123709085556937) (lf 3522841)) (node (node (lf 918828891648401540) (lf 7527082316872943042590) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8929061900174174208146) (lf 7674674278363839266836) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 1007691) (lf 3424599)) (node (node (lf 99516071190675) (lf 9371783757939645825076) (lf 99516071190675) (lf 99516071190675)) (node (lf 69823216705567) (lf 1044926379994775590) (lf 69823216705567) (lf 69823216705567)) (lf 15638241477) (lf 13087522846)) (node (node (lf 10551960982613777399830) (lf 950373879711924232) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 7969930299079227113608) (lf 2023543) (lf 756683904920027152)))) (node (node (node (node (lf 155659) (lf 9371756716550672252944) (lf 155659) (lf 155659)) (node (lf 303139) (lf 116009885630506) (lf 303139) (lf 303139)) (lf 112713566560397) (lf 17114783983)) (node (node (lf 92919001391241) (lf 756691601501437980) (lf 92919001391241) (lf 92919001391241)) (node (lf 1400875) (lf 6567707499954620760076) (lf 1400875) (lf 1400875)) (lf 972894631594852500) (lf 3227943)) (node (node (lf 1187857) (lf 9371873817837565493278) (lf 1187857) (lf 1187857)) (node (lf 101716973625493) (lf 97867273240626) (lf 101716973625493) (lf 101716973625493)) (lf 2089183) (lf 3457393)) (node (node (lf 10671546503) (lf 123158187999296) (lf 10671546503) (lf 10671546503)) (node (lf 1630403) (lf 7010591508201761865778) (lf 1630403) (lf 1630403)) (lf 128108608430249) (lf 12080021539))) (node (node (node (lf 7158066364012550996100) (lf 7527172381168909221904) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 95119098552453) (lf 116010423058482) (lf 95119098552453) (lf 95119098552453)) (lf 131405532684431) (lf 3293443)) (node (node (lf 11476770955) (lf 13690830876) (lf 11476770955) (lf 11476770955)) (node (lf 16040419495) (lf 6567779558648170446862) (lf 16040419495) (lf 16040419495)) (lf 1777815) (lf 3162431)) (node (node (lf 88520417976457) (lf 7527172394363048755240) (lf 88520417976457) (lf 88520417976457)) (node (lf 105565532881064) (lf 6567806592340562624548) (lf 105565532881064) (lf 105565532881064)) (lf 942183) (lf 3408255)) (node (node (lf 119307280490633) (lf 7527136375461634375738) (lf 119307280490633) (lf 119307280490633)) (node (lf 8412670172895966150788) (lf 101162855268408) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1639370194860933196) (lf 14228414548))) (node (node (node (lf 11074117765) (lf 92369177608216) (lf 11074117765) (lf 11074117765)) (node (lf 1384489) (lf 87970057420808) (lf 1384489) (lf 1384489)) (lf 53331750395921) (lf 3457297)) (node (node (lf 9887797112474035109892) (lf 1008919572671741980) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1369129474381381648) (lf 738671710534139924) (lf 1369129474381381648) (lf 1369129474381381648)) (lf 5973286937) (lf 3391821)) (node (node (lf 1220629) (lf 17047060606) (lf 1220629) (lf 1220629)) (node (lf 1581243) (lf 7010591500505180471332) (lf 1581243) (lf 1581243)) (lf 1925283) (lf 13087473688)) (node (node (lf 12550660251) (lf 8265069192104676802624) (lf 12550660251) (lf 12550660251)) (lf 99135754527527676485877768) (lf 7047094321) (lf 1144024269602144328))) (node (node (node (lf 1122313) (lf 123155503644696) (lf 1122313) (lf 1122313)) (node (lf 31339370061833) (lf 828737101985349640) (lf 31339370061833) (lf 31339370061833)) (lf 1008921229322191048) (lf 3490077)) (node (node (lf 43432789811215) (lf 105563719991326) (lf 43432789811215) (lf 43432789811215)) (node (lf 31339638579221) (lf 936830094138802196) (lf 31339638579221) (lf 31339638579221)) (lf 1728715) (lf 3375457)) (node (node (lf 117110136316053) (lf 8265006135112823734324) (lf 117110136316053) (lf 117110136316053)) (node (lf 17114325151) (lf 828753598149492774) (lf 17114325151) (lf 17114325151)) (lf 7449944167) (lf 11274838056)) (node (node (lf 105014032031895) (lf 950357387305697292) (lf 105014032031895) (lf 105014032031895)) (lf 5302231115) (lf 17114783975) (lf 6641539514444890226704)))) (node (node (node (node (lf 1106053) (lf 116557896908816) (lf 1106053) (lf 1106053)) (node (lf 1351843) (lf 950373881993625642) (lf 1351843) (lf 1351843)) (lf 114362968260748) (lf 2089185)) (node (node (lf 6198790635083801870468) (lf 1008893184392282140) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1342130965958639626) (lf 828750301762093068) (lf 1342130965958639626) (lf 1342130965958639626)) (lf 974937) (lf 3309867)) (node (node (lf 26939175837705) (lf 105564391079976) (lf 26939175837705) (lf 26939175837705)) (node (lf 35737953542169) (lf 882809991307231294) (lf 35737953542169) (lf 35737953542169)) (lf 12986944728738600517712) (lf 3375481)) (node (node (lf 10330573011789929414664) (lf 123158724870216) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 97926681079912863791333380) (lf 828760195756130354) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1049465172316979368) (lf 1144021519816441908))) (node (node (node (lf 4630585349) (lf 9371873810140984098832) (lf 4630585349) (lf 4630585349)) (node (lf 6641602578041397330052) (lf 116011631018052) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 8781650092016033906830) (lf 3482023)) (node (node (lf 13624270987) (lf 17046683676) (lf 13624270987) (lf 13624270987)) (node (lf 12819161231) (lf 801718806782558222) (lf 12819161231) (lf 12819161231)) (lf 1630359) (lf 3440961)) (node (node (lf 720655664502898824) (lf 7822347321140702724136) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 864792845361676440) (lf 828752495148138532) (lf 864792845361676440) (lf 864792845361676440)) (lf 106994141370981130044981282) (lf 3539327)) (node (node (lf 6789122479188201341064) (lf 7527172404258653405242) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 13893181639) (lf 17114718443) (lf 15033983072))) (node (node (node (lf 13221798021) (lf 98966247473176) (lf 13221798021) (lf 13221798021)) (node (lf 57727112241189) (lf 6125057697579801018376) (lf 57727112241189) (lf 57727112241189)) (lf 5436416017) (lf 3227925)) (node (node (lf 112711552835723) (lf 7084306415907579953182) (lf 112711552835723) (lf 112711552835723)) (node (lf 11289920815357093109794) (lf 801722100888240148) (lf 11289920815357093109794) (lf 11289920815357093109794)) (lf 14564368537) (lf 3408207)) (node (node (lf 46731190542357) (lf 112162266251316) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953493677) (lf 828752498637864996) (lf 12953493677) (lf 12953493677)) (lf 7852597349) (lf 1335324)) (node (node (lf 1279038238836817932) (lf 7600977402648716738632) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 128106595147913) (lf 16577880243) (lf 5829855753602429288464))) (node (node (node (lf 40134926016521) (lf 7600896311467144855576) (lf 40134926016521) (lf 40134926016521)) (node (lf 128104447402149) (lf 7674647250169005228040) (lf 128104447402149) (lf 128104447402149)) (lf 1008921229187940496) (lf 3440927)) (node (node (lf 9731956875) (lf 123155906297886) (lf 9731956875) (lf 9731956875)) (node (lf 64324987412501) (lf 828752502127525924) (lf 64324987412501) (lf 64324987412501)) (lf 6510321749) (lf 3490145)) (node (node (lf 954862087049461892) (lf 9371873829932193398836) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1441187619047669808) (lf 801734199945347114) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 16577798375) (lf 954855490918711336)) (node (node (lf 8191210140627843072142) (lf 116008409235476) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 13758980235) (lf 1693418338862825528) (lf 7379409277394614468624)))) (node (node (node (node (lf 1597573) (lf 7379535378184181071888) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 116009886187562) (lf 1351717) (lf 1351717)) (lf 100949364644900102929465414) (lf 17047486656)) (node (node (lf 7379454317793767399556) (lf 954855485616750620) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 129204227498123) (lf 738667312487628812) (lf 129204227498123) (lf 129204227498123)) (lf 778263) (lf 3244337)) (node (node (lf 10035389090457605750796) (lf 116559507521576) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 35737953443865) (lf 114359947657296) (lf 35737953443865) (lf 35737953443865)) (lf 15101272273) (lf 3473785)) (node (node (lf 10330573028832560971784) (lf 139651667968076) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 112713432342661) (lf 97864320385074) (lf 112713432342661) (lf 112713432342661)) (lf 7449976939) (lf 12886237248))) (node (node (node (lf 2483200005) (lf 918817891967795224) (lf 2483200005) (lf 2483200005)) (node (lf 8412526040113556504708) (lf 720652915320127496) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 53331750412361) (lf 3211529)) (node (node (lf 1155085) (lf 954868679756480540) (lf 1155085) (lf 1155085)) (node (lf 104465014505614) (lf 738678309751390228) (lf 104465014505614) (lf 104465014505614)) (lf 6510288981) (lf 3178821)) (node (node (lf 936836693155233928) (lf 1008905284121002036) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 11585104751532957909034) (lf 6789203550022498926628) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 1876163) (lf 900827137522073616)) (node (node (lf 7969822190145161576584) (lf 9371900854828492554298) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1646665) (lf 7449976937) (lf 918841538850160698))) (node (node (node (lf 2617368583) (lf 7600869289869380583448) (lf 2617368583) (lf 2617368583)) (node (lf 57728185999399) (lf 7674584199774221926408) (lf 57728185999399) (lf 57728185999399)) (lf 114912858316945) (lf 3408153)) (node (node (lf 112711552835717) (lf 98966650126366) (lf 112711552835717) (lf 112711552835717)) (node (lf 133603213598867) (lf 6789203541226405904404) (lf 133603213598867) (lf 133603213598867)) (lf 761931) (lf 3391829)) (node (node (lf 46732801187861) (lf 139650057355316) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564735) (lf 882795694703280164) (lf 1564735) (lf 1564735)) (lf 7315693605) (lf 116561319460892)) (node (node (lf 10478164980977407000588) (lf 9371900862525073948744) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 128106595131529) (lf 7852564565) (lf 6862873421732043227152))) (node (node (node (lf 79791760605869320014209028) (lf 7600923333064909127704) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 128105521160357) (lf 828737106011947016) (lf 128105521160357) (lf 128105521160357)) (lf 1990867) (lf 3178789)) (node (node (lf 10671497359) (lf 7527109338470707314718) (lf 10671497359) (lf 10671497359)) (node (lf 64324987297813) (lf 97867272699952) (lf 64324987297813) (lf 64324987297813)) (lf 6241820701) (lf 3228003)) (node (node (lf 2080579607) (lf 113262180548666) (lf 2080579607) (lf 2080579607)) (node (lf 175926222979120) (lf 828760191729549360) (lf 175926222979120) (lf 175926222979120)) (lf 16040911015) (lf 1409059)) (node (node (lf 123705863954585) (lf 950352990869733412) (lf 123705863954585) (lf 123705863954585)) (lf 59928820162629) (lf 8523833451) (lf 9371702673355143708688))))) (node (node (node (node (node (lf 155653) (lf 7379508356586416799760) (lf 155653) (lf 155653)) (node (lf 1008911880453079192) (lf 116009483534372) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 100344237589254090412032012) (lf 14093884496544365527102)) (node (node (lf 84122371432581) (lf 7600959361861928157208) (lf 84122371432581) (lf 84122371432581)) (node (lf 1044928033423917192) (lf 8781587002582412951560) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 102762089264516544363790356) (lf 3326245)) (node (node (lf 10671480967) (lf 9371846796239801221150) (lf 10671480967) (lf 10671480967)) (node (lf 99517816152213) (lf 130852622024752) (lf 99517816152213) (lf 99517816152213)) (lf 778271) (lf 3342701)) (node (node (lf 10671562903) (lf 112163071557696) (lf 10671562903) (lf 10671562903)) (node (lf 565315) (lf 101162854842416) (lf 565315) (lf 565315)) (lf 860233) (lf 123156846370912))) (node (node (node (lf 1597579) (lf 7527136352371890192400) (lf 1597579) (lf 1597579)) (node (lf 88255274414891845003001860) (lf 1004403883919212594) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 131405666967751) (lf 3227907)) (node (node (lf 5033517067) (lf 12482723868) (lf 5033517067) (lf 5033517067)) (node (lf 95119165653132) (lf 8781478918390379118604) (lf 95119165653132) (lf 95119165653132)) (lf 1777875) (lf 3211577)) (node (node (lf 88520417992841) (lf 8264979106917989695528) (lf 88520417992841) (lf 88520417992841)) (node (lf 101716973658265) (lf 6567788577942053109796) (lf 101716973658265) (lf 101716973658265)) (lf 942181) (lf 3416479)) (node (node (lf 88520954912905) (lf 139652204838996) (lf 88520954912905) (lf 88520954912905)) (node (lf 7822338331541218279556) (lf 936849884811231288) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16040943819) (lf 13691805772))) (node (node (node (lf 11074084997) (lf 7084261376612771282968) (lf 11074084997) (lf 11074084997)) (node (lf 10847144904496058220550) (lf 6789068426640514777096) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 53331750395977) (lf 3244301)) (node (node (lf 9887580933094851559428) (lf 1144024264971190300) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 35737416572945) (lf 87970863284244) (lf 35737416572945) (lf 35737416572945)) (lf 794713) (lf 3424585)) (node (node (lf 12013707411) (lf 13825835086) (lf 12013707411) (lf 12013707411)) (node (lf 12550824107) (lf 801730900873592868) (lf 12550824107) (lf 12550824107)) (lf 1892515) (lf 810731500307120152)) (node (node (lf 3959676955) (lf 7822338327135587500096) (lf 3959676955) (lf 3959676955)) (lf 57729796874249) (lf 7315726417) (lf 918844288233209928))) (node (node (node (lf 11208417415) (lf 109961363914776) (lf 11208417415) (lf 11208417415)) (node (lf 31338833158153) (lf 7674593206973476683784) (lf 31338833158153) (lf 31338833158153)) (lf 114912724066449) (lf 3375389)) (node (node (lf 1171471) (lf 7600869293167915466782) (lf 1171471) (lf 1171471)) (node (lf 1089973376418857106) (lf 828743702544842772) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 614427) (lf 3359067)) (node (node (lf 117108257235091) (lf 7379562419573154644020) (lf 117108257235091) (lf 117108257235091)) (node (lf 1432179870104240158) (lf 6789203551122010554406) (lf 1432179870104240158) (lf 1432179870104240158)) (lf 15638241445) (lf 954870333990141982)) (node (node (lf 10551960982613777399822) (lf 1004417075240370184) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 8560262138234951729288) (lf 1040503) (lf 9663905808)))) (node (node (node (node (lf 548875) (lf 102264245534736) (lf 548875) (lf 548875)) (node (lf 319523) (lf 950357389318963242) (lf 319523) (lf 319523)) (lf 114912724033677) (lf 17114783935)) (node (node (lf 110511187435657) (lf 10603446300) (lf 110511187435657) (lf 110511187435657)) (node (lf 58827831861259) (lf 6789068428839538032652) (lf 58827831861259) (lf 58827831861259)) (lf 118761551708308) (lf 3162411)) (node (node (lf 9346855575561) (lf 11544100904) (lf 9346855575561) (lf 9346855575561)) (node (lf 12148056213) (lf 1044936279357980728) (lf 12148056213) (lf 12148056213)) (lf 1826975) (lf 3482023)) (node (node (lf 1253401) (lf 139650862661696) (lf 1253401) (lf 1253401)) (node (lf 1663171) (lf 7231952437086679138354) (lf 1663171) (lf 1663171)) (lf 128108474212521) (lf 12080144436))) (node (node (node (lf 1089541) (lf 8265042144118633463824) (lf 1089541) (lf 1089541)) (node (lf 99517145063557) (lf 122607492825138) (lf 99517145063557) (lf 99517145063557)) (lf 8781650092566125297862) (lf 3318163)) (node (node (lf 13624254603) (lf 13825064988) (lf 13624254603) (lf 13624254603)) (node (lf 12819193999) (lf 6789140487533087719438) (lf 12819193999) (lf 12819193999)) (lf 1728663) (lf 3350935)) (node (node (lf 114908697043081) (lf 7600959370658021179432) (lf 114908697043081) (lf 114908697043081)) (node (lf 105565532881048) (lf 6789167521225479897124) (lf 105565532881048) (lf 105565532881048)) (lf 843843) (lf 3441023)) (node (node (lf 119309428007061) (lf 7600923351756606799930) (lf 119309428007061) (lf 119309428007061)) (node (lf 1630279) (lf 8560226106682844512324) (lf 1630279) (lf 1630279)) (lf 1957999) (lf 14227767363))) (node (node (node (lf 13221601413) (lf 7822176175558769311768) (lf 13221601413) (lf 13221601413)) (node (lf 26940786663461) (lf 828750301493657608) (lf 26940786663461) (lf 26940786663461)) (lf 5436448785) (lf 3522833)) (node (node (lf 9887797112474236461060) (lf 1008922871206674460) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1466419) (lf 6567806583544469602324) (lf 1466419) (lf 1466419)) (lf 729113) (lf 3457357)) (node (node (lf 15944596496403) (lf 102266661453876) (lf 15944596496403) (lf 15944596496403)) (node (lf 12550840493) (lf 7231952429390097743908) (lf 12550840493) (lf 12550840493)) (lf 1990851) (lf 1144021517937393688)) (node (node (lf 12550627475) (lf 9371873836529263165504) (lf 12550627475) (lf 12550627475)) (lf 99135754527527676485861384) (lf 1657385142991847472) (lf 1008919579315667022))) (node (node (node (lf 13745036271623) (lf 139648178307096) (lf 13745036271623) (lf 13745036271623)) (node (lf 57728186064937) (lf 936823494652854280) (lf 57728186064937) (lf 57728186064937)) (lf 941365585509941392) (lf 3522845)) (node (node (lf 43432789794823) (lf 109961766567966) (lf 43432789794823) (lf 43432789794823)) (node (lf 64325255864371) (lf 81371645968404) (lf 64325255864371) (lf 64325255864371)) (lf 1728667) (lf 3408225)) (node (node (lf 810731505810817156) (lf 9371810779537410097204) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1144019871287689374) (lf 828753598686363686) (lf 1144019871287689374) (lf 1144019871287689374)) (lf 7047274535) (lf 837761900606865448)) (node (node (lf 8191075032088930599054) (lf 116007872921612) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 99740291179273090748661770) (lf 139654554599654) (lf 86871082516496)))) (node (node (node (node (lf 1138821) (lf 123154966773776) (lf 1138821) (lf 1138821)) (node (lf 1368227) (lf 1044951123436044330) (lf 1368227) (lf 1368227)) (lf 112713499443340) (lf 2089153)) (node (node (lf 7379382255801213173892) (lf 11274616860) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10994736881380117200906) (lf 882793497290637324) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 729111) (lf 3326251)) (node (node (lf 44531361882121) (lf 109962437656616) (lf 44531361882121) (lf 44531361882121)) (node (lf 4362543157) (lf 1044939577892864062) (lf 4362543157) (lf 4362543157)) (lf 1585320401457348696) (lf 3408249)) (node (node (lf 10330573028832560988180) (lf 139651399532616) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 97926681115941660810297348) (lf 855781793520402482) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 128108541313192) (lf 12482723875))) (node (node (node (lf 1409392645) (lf 711652306021744664) (lf 1409392645) (lf 1409392645)) (node (lf 8412526040113757855906) (lf 1071984262045827155) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 1712209) (lf 3514795)) (node (node (lf 11476885643) (lf 864793387331960860) (lf 11476885643) (lf 11476885643)) (node (lf 16040583335) (lf 7674674275065304383502) (lf 16040583335) (lf 16040583335)) (lf 2023575) (lf 3506497)) (node (node (lf 7674566190327676371080) (lf 9371900844932887904296) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1531963) (lf 936838887815643172) (lf 1531963) (lf 1531963)) (lf 1892581) (lf 878285499884830736)) (node (node (lf 7969714099905612644488) (lf 7600959380553625829434) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 13490512007) (lf 17114718439) (lf 900822190994817082))) (node (node (node (lf 7231862348606289805445) (lf 6862999526919656341528) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 31339370061863) (lf 738665108900970504) (lf 31339370061863) (lf 31339370061863)) (lf 6510223377) (lf 3277077)) (node (node (lf 95117487743109) (lf 7822176178857304195102) (lf 95117487743109) (lf 95117487743109)) (node (lf 11289920812058490978322) (lf 828743699055116308) (lf 11289920812058490978322) (lf 11289920812058490978322)) (lf 15101272265) (lf 3440975)) (node (node (lf 46732801155093) (lf 113261777895476) (lf 46732801155093) (lf 46732801155093)) (node (lf 1581237) (lf 8781478931584518651940) (lf 1581237) (lf 1581237)) (lf 7047258149) (lf 1597468)) (node (node (lf 10478164980977407000588) (lf 8265060189303468556360) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 128107132035269) (lf 135256239390898) (lf 774702708455309328))) (node (node (node (lf 79790579942186610048679940) (lf 9371783742546483036184) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 101716168335497) (lf 801715508247674888) (lf 101716168335497) (lf 101716168335497)) (lf 696403) (lf 3473695)) (node (node (lf 87420906365063) (lf 139648580960286) (lf 87420906365063) (lf 87420906365063)) (node (lf 31339638464533) (lf 1044925284241702948) (lf 31339638464533) (lf 31339638464533)) (lf 6510321741) (lf 3514795)) (node (node (lf 954862087250813060) (lf 105565599039546) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 175926223028280) (lf 828755797172748330) (lf 175926223028280) (lf 175926223028280)) (lf 15638257863) (lf 954870334661230632)) (node (node (lf 8191210140077751713934) (lf 950367283447365652) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 15772278987) (lf 1693418338862694456) (lf 7600770206279531741200)))) (node (node (node (node (lf 1138823) (lf 7527109330774125920272) (lf 1138823) (lf 1138823)) (node (lf 55528894308389) (lf 116010422517808) (lf 55528894308389) (lf 55528894308389)) (lf 100948774286038799349235726) (lf 3162371)) (node (node (lf 1006739467) (lf 1008898681950502940) (lf 1006739467) (lf 1006739467)) (node (lf 8633913990596238000266) (lf 828739301008605196) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 974919) (lf 3309873)) (node (node (lf 10035389090457605750792) (lf 123156577386536) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 4362543145) (lf 127554087125096) (lf 4362543145) (lf 4362543145)) (lf 15101206689) (lf 3506553)) (node (node (lf 88520954929301) (lf 116562057658446) (lf 88520954929301) (lf 88520954929301)) (node (lf 125908377215173) (lf 1071954575634579506) (lf 125908377215173) (lf 125908377215173)) (lf 7315742763) (lf 13087801408))) (node (node (node (lf 4630683653) (lf 954846689523630104) (lf 4630683653) (lf 4630683653)) (node (lf 1368103) (lf 7674476113383164837896) (lf 1368103) (lf 1368103)) (lf 5436465225) (lf 3227913)) (node (node (lf 15944059559947) (lf 1008911876090232860) (lf 15944059559947) (lf 15944059559947)) (node (lf 130854635782310) (lf 801728704534691860) (lf 130854635782310) (lf 130854635782310)) (lf 5973385289) (lf 3227973)) (node (node (lf 936836693155217544) (lf 12483657786) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 11585104751532957909018) (lf 7010564478907416199204) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1876131) (lf 1144003925214478352)) (node (node (lf 7969822190145161560200) (lf 7527172407557188288576) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 40136939708425) (lf 7449976913) (lf 927843788759089210))) (node (node (node (lf 9597689991) (lf 7822230218754297856024) (lf 9597689991) (lf 9597689991)) (node (lf 57727112241161) (lf 8560027915313891016712) (lf 57727112241161) (lf 57727112241161)) (lf 123709085573321) (lf 3424537)) (node (node (lf 774698310208405636) (lf 6862999530218191224862) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 837768498751226002) (lf 801722104780570644) (lf 837768498751226002) (lf 837768498751226002)) (lf 1007709) (lf 3424597)) (node (node (lf 83418980840614172431630340) (lf 7379535397975390371892) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 35738356244511) (lf 936838890231824420) (lf 35738356244511) (lf 35738356244511)) (lf 7852564549) (lf 139651063988252)) (node (node (lf 1279072873654419468) (lf 8265069198701746569292) (lf 1279072873654419468) (lf 1279072873654419468)) (lf 128107668971721) (lf 7852564533) (lf 7526956208386795044880))) (node (node (node (lf 84122371432583) (lf 7822284261949826400280) (lf 84122371432583) (lf 84122371432583)) (node (lf 128104447385737) (lf 7674701293364533772296) (lf 128104447385737) (lf 128104447385737)) (lf 1728659) (lf 3195173)) (node (node (lf 113810124972175) (lf 7600896314765679738910) (lf 113810124972175) (lf 113810124972175)) (node (lf 12416622771) (lf 101165807632432) (lf 12416622771) (lf 12416622771)) (lf 6241755165) (lf 3309923)) (node (node (lf 1677910023) (lf 116560715481146) (lf 1677910023) (lf 1677910023)) (node (lf 12953575609) (lf 97864319909936) (lf 12953575609) (lf 12953575609)) (lf 15503777959) (lf 1409091)) (node (node (lf 106113677910161) (lf 950357388916310052) (lf 106113677910161) (lf 106113677910161)) (lf 44535388872717) (lf 8523833403) (lf 11543904272))))) (node (node (node (node (node (lf 90119) (lf 7527082309176361648144) (lf 90119) (lf 90119)) (node (lf 1008911880453079184) (lf 122606553301028) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 114912724082885) (lf 14093884494345342271550)) (node (node (lf 92918464454789) (lf 9371846792941266337816) (lf 92918464454789) (lf 92918464454789)) (node (lf 1044936279962468488) (lf 936823497069035528) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 102762974726248130400632852) (lf 3162407)) (node (node (lf 113810124955783) (lf 8265060166213724373022) (lf 113810124955783) (lf 113810124955783)) (node (lf 12416622757) (lf 10738368560) (lf 12416622757) (lf 12416622757)) (lf 1843423) (lf 3285391)) (node (node (lf 10268893319) (lf 113262583201856) (lf 10268893319) (lf 10268893319)) (node (lf 614467) (lf 936853181466918960) (lf 614467) (lf 614467)) (lf 860201) (lf 123158389948512))) (node (node (node (lf 1335443) (lf 7600923328666862616592) (lf 1335443) (lf 1335443)) (node (lf 10773348927598900822020) (lf 950367285460631602) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 131405666967695) (lf 3252619)) (node (node (lf 9597722763) (lf 12885426204) (lf 9597722763) (lf 9597722763)) (node (lf 12819194023) (lf 828739305035202572) (lf 12819194023) (lf 12819194023)) (lf 1777863) (lf 3359035)) (node (node (lf 114908697059465) (lf 9371783751342576058408) (lf 114908697059465) (lf 114908697059465)) (node (lf 106115288604825) (lf 6789149506826970382372) (lf 106115288604825) (lf 106115288604825)) (lf 827459) (lf 3359103)) (node (node (lf 101715631349909) (lf 139653010145376) (lf 101715631349909) (lf 101715631349909)) (node (lf 8412634141899923931268) (lf 936849885348102200) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16040943787) (lf 13826023502))) (node (node (node (lf 13221568645) (lf 7379409281792660979736) (lf 13221568645) (lf 13221568645)) (node (lf 11342766215) (lf 7674512142180183867400) (lf 11342766215) (lf 11342766215)) (lf 5436448841) (lf 3293453)) (node (node (lf 9887797105876965343236) (lf 927853678659469340) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 4362477609) (lf 6567779561946705330196) (lf 4362477609) (lf 4362477609)) (lf 6510288921) (lf 3457353)) (node (node (lf 12013723795) (lf 14228488276) (lf 12013723795) (lf 12013723795)) (node (lf 12550824091) (lf 8781451909986754379812) (lf 12550824091) (lf 12550824091)) (lf 1990891) (lf 10200834072)) (node (node (lf 10671579283) (lf 8265060184905422045248) (lf 10671579283) (lf 10671579283)) (lf 99135754527527676485877828) (lf 7315726385) (lf 954873085252239432))) (node (node (node (lf 13356032135) (lf 112160387203096) (lf 13356032135) (lf 13356032135)) (node (lf 57728185999397) (lf 8560036922513145774088) (lf 57728185999397) (lf 57728185999397)) (lf 123709085556881) (lf 3391773)) (node (node (lf 17043571204103) (lf 9371756724247253647390) (lf 17043571204103) (lf 17043571204103)) (node (lf 1482805) (lf 828743703081713684) (lf 1482805) (lf 1482805)) (lf 1007643) (lf 3391835)) (node (node (lf 99516071190661) (lf 7527136372163099492404) (lf 99516071190661) (lf 99516071190661)) (node (lf 12953575583) (lf 801732000922091558) (lf 12953575583) (lf 12953575583)) (lf 15369543845) (lf 1144021518340046878)) (node (node (lf 10551960982613777367054) (lf 950340894631034892) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 8560262142083443769480) (lf 8523800691) (lf 927820693310242832)))) (node (node (node (node (lf 548883) (lf 105562780467216) (lf 548883) (lf 548883)) (node (lf 352291) (lf 950360687853895722) (lf 352291) (lf 352291)) (lf 114362968260804) (lf 17114718399)) (node (node (lf 110512261177481) (lf 864777994168942620) (lf 110512261177481) (lf 110512261177481)) (node (lf 1342104577679573002) (lf 666609718449569804) (lf 1342104577679573002) (lf 1342104577679573002)) (lf 117112082825364) (lf 3195179)) (node (node (lf 26939175854093) (lf 98967321215016) (lf 26939175854093) (lf 26939175854093)) (node (lf 1515577) (lf 101165808058424) (lf 1515577) (lf 1515577)) (lf 1843297) (lf 3277173)) (node (node (lf 31337759285257) (lf 112163608428616) (lf 31337759285257) (lf 31337759285257)) (node (lf 1613893) (lf 7674674294856513683506) (lf 1613893) (lf 1613893)) (lf 128108541542600) (lf 13087703092))) (node (node (node (lf 872488965) (lf 9371846788543219826704) (lf 872488965) (lf 872488965)) (node (lf 125906229469349) (lf 116010825711672) (lf 125906229469349) (lf 125906229469349)) (lf 8191291231262545068174) (lf 3326211)) (node (node (lf 10403045515) (lf 14227767324) (lf 10403045515) (lf 10403045515)) (node (lf 16040583339) (lf 738668411999256590) (lf 16040583339) (lf 16040583339)) (lf 1826967) (lf 3375425)) (node (node (lf 114909770817677) (lf 9371846801737359360040) (lf 114909770817677) (lf 114909770817677)) (node (lf 101716906541208) (lf 765702104391434276) (lf 101716906541208) (lf 101716906541208)) (lf 942187) (lf 3473791)) (node (node (lf 101715631349897) (lf 7822284280641524072506) (lf 101715631349897) (lf 101715631349897)) (node (lf 5302198343) (lf 8781695128555888640080) (lf 5302198343) (lf 5302198343)) (lf 8523735147) (lf 14228676692))) (node (node (node (lf 11074183301) (lf 810742501127651352) (lf 11074183301) (lf 11074183301)) (node (lf 31338833174565) (lf 855771899257929736) (lf 31338833174565) (lf 31338833174565)) (lf 6510223433) (lf 3178773)) (node (node (lf 95117487743115) (lf 1144037459110920220) (lf 95117487743115) (lf 95117487743115)) (node (lf 32439150206995) (lf 6789167512429386874900) (lf 32439150206995) (lf 32439150206995)) (lf 15101272277) (lf 3490125)) (node (node (lf 46731190509587) (lf 105565196386356) (lf 46731190509587) (lf 46731190509587)) (node (lf 1532085) (lf 7674674287159932289060) (lf 1532085) (lf 1532085)) (lf 8929278100447367282850) (lf 107212987154460)) (node (node (lf 12550627467) (lf 8265096213702441074752) (lf 12550627467) (lf 12550627467)) (lf 128106595147973) (lf 1990771) (lf 1008922877850550356))) (node (node (node (lf 13745036271621) (lf 7084387477402337886232) (lf 13745036271621) (lf 13745036271621)) (node (lf 57727649128457) (lf 1044909887320358920) (lf 57727649128457) (lf 57727649128457)) (lf 1008921229322190992) (lf 3359007)) (node (node (lf 9961593089371192508422) (lf 112160789856286) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 29140480991253) (lf 90170691289124) (lf 29140480991253) (lf 29140480991253)) (lf 1663131) (lf 3440993)) (node (node (lf 954846693886673028) (lf 9371846808334429126708) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1581121) (lf 828755793683021866) (lf 1581121) (lf 1581121)) (lf 7449927719) (lf 900812295390167080)) (node (node (lf 8191210140627843104918) (lf 950352989393338382) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 13893214411) (lf 7852597305) (lf 6862900443329807499280)))) (node (node (node (node (lf 1204357) (lf 139647641436176) (lf 1204357) (lf 1204357)) (node (lf 1400995) (lf 116009886122026) (lf 1400995) (lf 1400995)) (lf 114362968211596) (lf 17114603713)) (node (node (lf 7379454313395251101828) (lf 864783491727163420) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11611234443) (lf 6567779557548658819084) (lf 11611234443) (lf 11611234443)) (lf 680007) (lf 3178801)) (node (node (lf 44533509398541) (lf 112161460944936) (lf 44533509398541) (lf 44533509398541)) (node (lf 3825639465) (lf 936856485370658884) (lf 3825639465) (lf 3825639465)) (lf 1585320401457348688) (lf 3424633)) (node (node (lf 84628054252196339615170568) (lf 116561923440716) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 97926681115943859833552900) (lf 882803391284674610) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 128108407095464) (lf 12483584058))) (node (node (node (lf 2483134469) (lf 10200776728) (lf 2483134469) (lf 2483134469)) (node (lf 8412490009117514285188) (lf 1071984268823871592) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 53331750412365) (lf 3547567)) (node (node (lf 13624500363) (lf 918836583665713180) (lf 13624500363) (lf 13624500363)) (node (lf 16040386703) (lf 828740404546830350) (lf 16040386703) (lf 16040386703)) (lf 9076798002143725928598) (lf 3522881)) (node (node (lf 936828446616682632) (lf 12081004596) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 34638576115755) (lf 1044925280483147812) (lf 34638576115755) (lf 34638576115755)) (lf 1925349) (lf 13087408144)) (node (node (lf 7969822190145161576596) (lf 9371846811632964010042) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 13893165191) (lf 17114718415) (lf 900827140340645946))) (node (node (node (lf 1006706695) (lf 7379508360984463310872) (lf 1006706695) (lf 1006706695)) (node (lf 26940786663433) (lf 6567779555349635563528) (lf 26940786663433) (lf 26940786663433)) (lf 114912858317001) (lf 3293461)) (node (node (lf 112709673787525) (lf 9371702681051725103134) (lf 112709673787525) (lf 112709673787525)) (node (lf 92487031319405306755432466) (lf 936830091722620948) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 15101272217) (lf 3457359)) (node (node (lf 29139004465157) (lf 116560312827956) (lf 29139004465157) (lf 29139004465157)) (node (lf 1581229) (lf 828752499174735908) (lf 1581229) (lf 1581229)) (lf 7852630117) (lf 109964249595932)) (node (node (lf 1279072873654468628) (lf 7822347338732888768584) (lf 1279072873654468628) (lf 1279072873654468628)) (lf 114912455598217) (lf 7852679253) (lf 6641512492847125954576))) (node (node (node (lf 79791760605864921497911300) (lf 7379562404179991855128) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128105521160359) (lf 7674674271766769500168) (lf 128105521160359) (lf 128105521160359)) (lf 1745107) (lf 3490079)) (node (node (lf 9731956871) (lf 7084387480700872769566) (lf 9731956871) (lf 9731956871)) (node (lf 64325255864357) (lf 90170691846180) (lf 64325255864357) (lf 64325255864357)) (lf 6510321693) (lf 3539297)) (node (node (lf 1237015) (lf 109963645616186) (lf 1237015) (lf 1237015)) (node (lf 175926223028272) (lf 8781478934883053535274) (lf 175926223028272) (lf 175926223028272)) (lf 15638257831) (lf 98967589773364)) (node (node (lf 88521357598865) (lf 116008409726996) (lf 88521357598865) (lf 88521357598865)) (lf 8634004080183119200394) (lf 1693418338057388088) (lf 92368640737296)))) (node (node (node (node (lf 1204359) (lf 7600896307069098344464) (lf 1204359) (lf 1204359)) (node (lf 10773132748219717271556) (lf 116010825220144) (lf 10773132748219717271556) (lf 10773132748219717271556)) (lf 100949364644900102929465358) (lf 3187075)) (node (node (lf 2885787659) (lf 1409052) (lf 2885787659) (lf 2885787659)) (node (lf 11611234469) (lf 6789203536828359393292) (lf 11611234469) (lf 11611234469)) (lf 581655) (lf 3162419)) (node (node (lf 79724190736521) (lf 139649252048936) (lf 79724190736521) (lf 79724190736521)) (node (lf 4362543129) (lf 1071984265401319528) (lf 4362543129) (lf 4362543129)) (lf 1013431976446263456) (lf 3539321)) (node (node (lf 84122774184073) (lf 123159127523406) (lf 84122774184073) (lf 84122774184073)) (node (lf 117111478853765) (lf 855785092055285816) (lf 117111478853765) (lf 117111478853765)) (lf 7449960523) (lf 13422362659))) (node (node (node (lf 4630814725) (lf 6641539518842936737816) (lf 4630814725) (lf 4630814725)) (node (lf 1324080283297005574) (lf 720654014831771656) (lf 1324080283297005574) (lf 1324080283297005574)) (lf 6510223439) (lf 3293449)) (node (node (lf 42333143932939) (lf 1144019866924613660) (lf 42333143932939) (lf 42333143932939)) (node (lf 130853293572238) (lf 828750302298963988) (lf 130853293572238) (lf 130853293572238)) (lf 729173) (lf 3293509)) (node (node (lf 1204243) (lf 12886310976) (lf 1204243) (lf 1204243)) (node (lf 11585104751532957843482) (lf 7231925407792333471780) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 1925351) (lf 1144021517400522768)) (node (node (lf 1269787) (lf 7600959383852160712768) (lf 1269787) (lf 1269787)) (lf 57729796874309) (lf 7449976881) (lf 900825489529700416))) (node (node (node (lf 11208302727) (lf 9371756720948718764056) (lf 11208302727) (lf 11208302727)) (node (lf 31339370061861) (lf 738665113464373256) (lf 31339370061861) (lf 31339370061861)) (lf 114912858284177) (lf 3473689)) (node (node (lf 918813498284261508) (lf 7084360459103108497438) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1089973376486105250) (lf 801722105317441556) (lf 1089973376486105250) (lf 1089973376486105250)) (lf 761883) (lf 3473749)) (node (node (lf 83418980840616371454885892) (lf 7527109350565335220276) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 69823350956091) (lf 90167738990628) (lf 69823350956091) (lf 69823350956091)) (lf 7852564517) (lf 810737553727979550)) (node (node (lf 1302559) (lf 9371954912317672259668) (lf 1302559) (lf 1302559)) (lf 128107132035209) (lf 7852433461) (lf 9371630615761105649680))) (node (node (node (lf 92918464454791) (lf 8265006119719660945432) (lf 92918464454791) (lf 92918464454791)) (node (lf 128105521160329) (lf 7674728314962298044424) (lf 128105521160329) (lf 128105521160329)) (lf 1744981) (lf 3227941)) (node (node (lf 13892722831) (lf 9371783745845017919518) (lf 13892722831) (lf 13892722831)) (node (lf 101716973740181) (lf 104464342564912) (lf 101716973740181) (lf 101716973740181)) (lf 794719) (lf 3342691)) (node (node (lf 2080563219) (lf 123157785346106) (lf 2080563219) (lf 2080563219)) (node (lf 12953575609) (lf 936849882931986480) (lf 12953575609) (lf 12953575609)) (lf 1908841) (lf 1597612)) (node (node (lf 123705863954577) (lf 1004400584444756004) (lf 123705863954577) (lf 123705863954577)) (lf 59928820162573) (lf 2089087) (lf 918828891647868944))))))
set_option maxRecDepth 524288 in
private def p19833 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17844f189e508fe120453f83a9079e3052215c48102b90ae619a80b114b6082c1488c06851b02c452d868714ca082c2948240850f082c147427189a212da11dc067049108d615b8a40816302c4543400d8526003429940b1846a02c41388a7704e6193a0e7c1cf039a00aa058c23517ca02c45328a69041e08d412582870aca0ae411d8a7304821a24311868f0d420a340588a69041e10ac6018a470282307c16a428d816229a42b48bfe84770ae40588a6514d2083c11a824b04821a24311868f04760a8c51e8a83013e1674149423b860208d41258a65051a10ac0588a69041e0ae412086870c3e1a24311868f0d760a1c2b282130eee08ec15e802d0096014c0278571147a29fc5238bdb013e0eec149852317d114b60038292851b02b40588a69041e189c5fd8705051a14b2382c0b114d2083c3138bee8c871c8c3214627846a0ae40588a6514d2092c34786230d122f84382452d816229a41078bec857314b40588a69057215a604f8c12857308d4532856f150a14a40588a69041e092c149868f0c461a2411f805b14820ae453e82350a5a08a453b842b14da0dc45288383129d14b62b4852d0a52148411a80b114d2083c313802d0096014c0278a3d14fe291c04f82930d1a187c35d8bdb07762fa61ca8481150d189e2958235050e15940588a6514d2083c125842b042608ec1808c0314e6291c3138141000e2fa25f6c29301421c12313c0b114ca29a41078235049610ac294852b05261a3c34886230c4e1a243518bed047d2ffe0588a69041e2fbe5ff829297d30b545f7823e845f187400840b1846a092c2158a6d184a29dc14f8c27045e02c41b88a7d18060c045238a8714e605042e882111852299416a86a10c461a245f48240816308d412580b10c3e1a1c6148c1d14c930a611a827318432a0453680dd85563082058c69701ba08d41258a6d015602c451e8a41045b043c16540dd8d2e08d4613822d053e092c53682cb015a042c15880dd1482043c51e4c27853e10ac49b4c2597ca08d2611c621002130862e08a84983f17445434be98ade2fa260ec20d048208fc2b7805b150a0ac45204c1b8e221c0a60bc3850aba12041cb4c038426013c186823a9803134424646638e421a7a31bc6370cc52fa61578a8487571a8c388869086430e241d54235950e084c11a830714ee0c8402582a3046e1594327c5ef15010c8651e8c0117d229fc543855d046a0c345238035070a1204215830114e60c1c53b8c0d072e05045368c030c3e193c34b815d02be030c190831f0595300e11a830d148e0c045398141150e1744108842b180530360a085d104221aec30f8c038d3e0b52600c235061a291c1808a7302822a1c2e8821108560a7c5348a830b3a027c14986910c4e1a8c16a423594da08d42b28c008fff084c02582a3046508d65438c1114fe15741c28213046a08e414f82a3005a013c5348a3d1506291c107809f0b3a10042408293072e1a3439086ba88572a1c173842b0426305c11c804f148e012c51e802d181a304453f83851806157414f8a6915061ffc04f840105262fc40654c0d88563032382c2b9148118c6318870498331c843434c03841e29a414f821114e6083c6018a68982f2a0c5368565182b171c5404c13854628f2608c21300a6159c11c4c0f8aae10042d54c0d95060b9c1098be9046629fc0258c0d14791ffe54182e714da084c2cd859d150a29a414f8be9046629fc0258a3d082e0ac420087fe97fb15c42c8442b97fa29cc5f2842b14ed303620b84011285302e313868a98131a5437fc5330c621bfa215c2ed150d018e1c58063085615e41dc4c07868a29a25fecbfd148e084c173804f180e08ec29c8bb4980f0d445fe8a47028a0b9c10982dc980b1a1c390869698070b9c1098c030a6e14e41a282e300460a72601c2e7042608ec00a8017068a0b8c2a3829c97cb09ec5408be514d92ff65368bfd14ee09ec600cbe515012ffe2ce8a8297fb0be45434bfb950616741484bf98e461a3a5fbc38900a6159c1d34bf58c1e186a5f9c38900a6159c1d44657841a0902316c62d0cad2fc6390868c97df1a2439186a097db002416a46478dd2191a5f5c7110d792fa610980530ace08da5f3c7110cfd19062ad803b044d032e32086bb0196056c1cb46fb8c4e1bec2994be58b8e2a0a3ffca3d148204dc08787fe97c7133c28f4be1841e016c1214bdf8e5219ba5eec5710b1d212e18e831f10952f5e02c8bd697b70a1c14085650b1d02de05b84f08c6b17942fb83790e2e1c6435946338e361c7431986350d8e19841e5849f032d2ea638686c69707141c26a84690a3d165e2c288e08b2b165c29a859494bb09641268a5c87b3141c22c83ef085d0f3e1ec83cf096d17162e285cb0b922ea22e2cb810b8a2e0a5ecc1c900552f5e2b6824497ab183430d45a58b4a13c25e9c4d903712f4626c81ba979f1bb45e6c7250db52f2e36e87190cd12f2633387250dd9126e250849b0c052f1e28483b307de115c2174bc58766141c22e842e978719bc3948658978314140e285fd03ca06f630186770dea1cc20d9c1bd095606ca5dfc189038e07d25dec31506e9046e164844d0186046a5ddc1cb03dd2ee60da81b701160caa5dbc4ff097613cc28a40ad950a2a0c2df8a6c815302a405684f0976b05141704bb38416088a5d8c04901bd) (ReplayFast.packedGroup 6 0x128430142d3890e1b7438c866903ad0b4637a8676859f2f240eb42b98e4a199a15ac5f505671bcc37a871c85230dd4147c66f050f1ca4357424383ae0906337823b8e521992111c185177503762838be2816307240f740ad807e088a055c3990915003e18f84cd0331003610a857d047500160558a6d001a29cc0588a5b041602b41208a65000a2a041318555057219ec390868d0d3e1be406e82d7001e002c1438a6905562a142b585330b362a0a06ec0ad14da02c452d80051502098c15c867b0e421a341208a650156082c297829101ba29a210ec71d01c71bd43304005815a001408580ab14da0a3c53e80b114b6038c53b825f06e20ae433d867d0e421c8c35586a506ca0c8c0ef818d14a20e0c10140e3815a02ac0068a730162296c1058a870abe17440718309148e00ec0a082b281c702b41208a6504ee0e0419540ad8162296c00680e314e50016536828f14fa02b41b7837114ee29440028a65043a090653680b114b609340068a730156082c15c867b0e421a1c34f823f00120b4210ec00d14e602c410e8a5a800b02b415a828f14fa29b4528837114ee0dbc055800d14e602c452d82411502090c3888005043b0b9c177821d0659090e0558a6d0162296c34885c1150a0aac15b8a690a622902120c00d14e602c452d820b04ee090412182b9148e19ec0a087210d3e307c16b42b5851e29f45368a5106e229dc1b780ab001a29cc0588a5b0416092c1208243148e00ec0a08a870abe1744159c22705ae198c33d42438612090a120c00d14e602c452d82e705de0ccc10ec1a7148d02b60558a6d001a29cc0588a5b0482290410e80ad14c9087612682cb0d361c4410e852c848329b40588a5b04160904532824d00b60b2c602823e8483003453980b114b6090438880e30009090605580b114b61a44298839714d10016055800d14e602c452d820b0cfe1a8c543855f0ba2089c00282d681570a3c53e800d14e60cdc5348397051e29f40068a73066e29a453680b114b6082c532824d015629041588a850ade148c12040ab94da02c452d8a65049a0034539828f14fa0cdc53483350416039402d82c3047e169c34386890e421c8c33d862105720b3c0558a3d006e02741118527002102ae10b80ab05420a7210ec5250a42082c34586a304820874169428f851e0acc534428f851e02c452d82a714da093453242b3851e02c452d820b05fe1c443488a6d049a299415a82b3065d0bfe33f828f049602c452d8a6d04be29dc5418a87001a29cc0588a5b04160bc43208a4706fe0c24195428f801a29cc0588a5b04160a3c53282a7056a0acc5348a8514820bfc34887110cfe0d12147c0b114b6082c2948a691506156c2ce852d0e221a441498003000e088c147823e8a5b082c33f868b0446000411f4529855e2a142b786570a471a1c390867b001a29cc0588a5b068b0ae4071c2f1150d00362918a65068a038c33d87210d1a1a1c0068a770162296c536825f04163074120823f14d214a42964523872e29a42918a41015b0adc0564523868a038c33d87210d1a02c452d820b01422fba1cbc2ab0159038e0068a770162296c536825f05710386070801501c50ae60588a5b04160ae41104345801a29dc0588a5b05ee2a1a197ca8514820bfe2d080a105250b6e1c28401072d0b6637486be851f306433d4243834e0cca11ac04902d904fe2ce85aa80cf0ed4015400d843202c452d820b13c62794536800d049609341318a65150215dc124801f00ca019c16e82e505ce0bfc29c85d3148e2a1c01d855f044e1a0c2c986e907760f3c35f8a7f01cf0e14240839480cf29b40588a5b001a0934532824b0432098c540857704920194033801f13c627942f085390ba60b6425b832f09b2164a006c2190162296c105824301ce0cd41a28a69027e1874124827705fa148c540828f0a9a173c16d861f0cf61c8434686f9050e003405082351509187e0588a5b0416278c4f28223005a00dc01580a914790a3e0588a5b0432082c5da861f148e2a1401d82b70446290433d80a10e421a34147461d8162296c2a0857b0aee2a1454085550c3d04fe19a89e313ca004c00f806700ca018430e8a410ba60b6425b813f150d0d161a280e68c3f08640588a5b0416168414886910e2219fc110822305ce00ec5da8a468c3b086400f85e185fa0b82298c0a1050d04fe0588a5b0abe082c050828f0d221c4433f822105f6291c0d6816c81cf086409f80e7003e178209fc2190a820bf416f40e794da090c10c80b114b6082c4f2824904ee2a042aa861f14d20bf416f82dd0b9e04fc0a48147028a2a1c523803b05f6087c33d867d0e421c8c30e868d0df21a640068a85056a0adc53e81f51482028414982870a62004431182cb01ce0e0446f462386ba236a006c5a10ad6003230fcc210485178617e82dc848708640588a5b0416278c4f282430e4219ec17e8523044600b401f803b006e29fc5238a3d071205140b681ad034215a429c85d3015212dc01583b5074e102c278834705b915a610c8bb48a4702c452d82b98abe2a1a121c2fd04850a3604e810f0189090e5328219051a0b740588a5b066a082c603868d0d0e0a441478529000e090a146c68d14da08640588a5b0416005c0148147028a291c01d828d05720b7c29c85cf0ba62a1c2af82fb044a1a04383870f1506)) (q (ReplayFast.packedGroup 6 0x82c11042278416089a20ec5010839121e23a8486890711d4241451789fe145a301c5030c05078628281e083cf14140f346058a061812300c5030c01182628186088847140421144218a02108220dc5010835107e280841e844b082c112421f8416087a335c6f50cd5189638886248ca71c44329463d8e2218f2366c7231845194639186508cfb1c8c33e46cb8e1a1b32325c70d0c95128e38c84a28d931c6438b462f8e4a18ba360c7250d9513a639484e88d4f1ca435346ad8d5a1b0231fc6e90c7d19563838654845f1c8411745338dfa14ca274c6e509d118be37384e889471b8c25143ed8d920fb2008c62f002118a631480108c4b18940084c498bca2ed62fe81c51769311e2b68245841a0912288c4ff0a21078e28281e2988b131c289c4ff0a2519de26886768c0f140c30346a58a0e1a92618c4d9186102c628680b08c4308643104c17807a305a11cc21304710e8e1c483a287530e241d44237842608da119c2130465092610a82488a3f141c28f448f88ee123a245c47709150fde1c683f6874b0e241d243a787120e9a217c509085d0ee61c583b8853b085c14e44318a1210c2216c509085910ce28484328c23142c30842e384320b8a172c21905c90b8610c82e085bb086416e42df84320b7a0f9c50d03e507b628681ec83df14340f741f18a1a07c260dc4d5183517562f485d4977f14345df4c43830606d21ecc0ff07b107d628681f498830ecc22f83e6987f15042c8439d88ee0e7261ec509076612da61dc1b703760594520452d8a1a14b261cc38f082d306e28384630a3d1af660d86bc8d9f1bd43674c378382075a197c32f078d0e0e27f83828d8f1c3424e86c7079503c607880f50055145627f8514986b18740c84c33833208742fb4bcb8a0a05ec0f146f389f6054c30f44898de61bd435a831d06f5066e49f819b0912184c4a44489921a0c7427f8488833724fc486831d127e2f2c0cd466f86ba0a4424a866e979729cc4a5419b833624f2362c7190d89121623a81530c3e2f2c24246a18d42064235cc6b306e919b637b861f0d7219b22f0c4fb02a606442f0861e986306140fb808d036929ce28185fd14e530be2fb87130e4f1ca428187270c0530b615985f685af13dc2fe81c306c60b5c615c495092606f2343c50d0766117c343416b89a605aa06bc0d7005530a623a848498030544188cbfb06f50bfe0a884fb0bbe0bfa0cdc3110c26066c4a54a6d8a0a29b2337c50506f21abc35987290e3219bc38b81e314fb12842fb459b85721ac20cdc19b127e14144868361058e300424a84930b3629f2600c90d06c20c741638c00984f0ebc1e54a8189fa2a02612c201170530861c883c6983f056c0eb42d382b60b4a315c0110dd218aa355c4f7038214143554c1d82f60652246c477091930563fe80c31285199e37687250cce0762609c32b0365301e25981b497cb2ea432f419b8622066c46c4a1f8bee16c45f2871a8c9b1ae432646d18e521b420cdc93f121a0c7449f81cb0446066c0ff8a1e9803161c31a4a1f8a0e243419887fd058a147450f8b7f09e2110c226894507de250a0cdc90d06620b1c57e4191833612540c842238a0e07ec1114bff89ce13740eb4bfb832a2fbe32e86b297db11d425f815b0bbe13ec243467788ee19da055c47701550c4649f834f121a24dc4a484ff062212225f4c2c706f5149627f86f90a4a2ef25f2c5cd0e171c3438544898df20b1c5ed439d873a12225f1c6b306f52f8623b8c008e0b13043824bdb8de61bd435a837a85231414148416b88ee05aa147c35d02f60dd41478336977717840ca4bb586c606f628181bc950f291c2fa437f8a060dfa542c071150716141e546bf83861afa540c0c303a929fe1f784f0856b13145db85df056929f6337872703c6139c3014a7782b613ec2ef82d2837b06f40f14a738bca0d7c1bf4a6d83c60a3c1bc4287850e0dda534c14b03ad193e072864e94cb13fc16786f894b71c9433381d694a302345e84a47979a1c52520c08500fa00aa354c7250d5128f61cb87128bd717a42f5854e891b134c24649e58b0a2c3235bc6b90d6d278e39786d78e1a1b5a3bbc07103311c3e164837a8e0b054c0ca46f9898a13dc28a416b82d6123236ec4c90db716142fb45118986113c28846c3815200aa35fc15103ad08ee11d8726870713dc1c146bb81f608222bec6af0d6a1ca437a866f0de615f40f146ab870605ec37b81e30cf31ae433c46a588ce147a351c4f7098e0e0c0ca86a18dde197638c865c8d3f10d41e542918522078a143c2870e4d1a3e35783728d1b14341b48bba8d171434111c369044514be297866e8bab11ec2ea468781fa10ba33fc477091919de1cc84888cc30764327c0bb0265190623b84888c4f1bd43794621828a0b7230fc1c303ad18760eb85e18572196a2e7cbc3032916d60bd833681370d6c1bb40998132004c04d45b38cde166e39485938d5e0dda2bec4950a2914c62d985b50a9d0b4e23a82d285af140c16b452f8e521baa16bc5150dd61ca4337872705ad14b60e480f103d90bfe260847505fd14a65db852786ea149637986f50d69148e37583978e521c9a1c1c4c70a290dfe30187270e520d963578374868b0ecc1f343378a0a0d740e281e286670f34197c6db0e4a1b0a191c7190db90bfe24381950db61c9432d42d783c6) (q (ReplayFast.packedGroup 6 0x14b45204d0f827a04cc07f846a9a1b150c29d85909a17133c3204acb871a0e2c23080ff085d29be1c4838d08ce103a533c3890716150c29d84d508d20f841f1808f0b211b962328a6e833f067c25b425d89be2b9c1748aca84a3097412886e51652098453343e587120e2c26c83e49a130d8c3018d078942078a537c3890716023426c83e284a309745378b3704a22d8a55ec4f30cce326a391c72317921afa365cabd05e22aea15ac5e505690cee1d784fd09960e440a98c29065e1b6436886ca86730cec273833899e704446794d0586c624f2371c359127d083610686e29a07098c4864d0180ae01d431e86908ca7194c3484cff838a2f2a11bc56504fa011411b4cf984f233e267ec577049133ee1b1897499f315dc02f824899ef16741494c3382f630ca67ac10d19e7015c03a4cf186c20d7c474456f80b215ba050c0a1052533be02c824499db142c283861a99d70dbc30d492786c2249a674c05b048915be2b7824499cf070427b81d4993712ec64d4ce58a0e14341034cbf81422a2654482ca994700dc10f4ba5806e2eca544ca8905252c861b38b209747135c10086a496ff0ebc21d841c964307f465f49d38892274a582c439087a27524e9c43f089e274a1edc3db0ac6011c1d440af828602bc0154a6189861462297c491093e144c29781e2810b134c04281690369295627b85270a29294e5d28b7f0b8e2e8a137cb21160a171c58f42698b0e226212ec25d04c609641378a5284bb0974134825314c1097612e8a548f9b0eec1c947c98f92113c22487c48f931f2421e87cc982b305444f4c2d83f207ba5c9c58712212b7e04480810055097612e8b2295b713142c38c2d0a292b1e65186be89bf137c56d8b4905f22b1a56dc2f705ea2b7a26fcb9315b60bec59d41dd809205ca0e9c1d309be0772671c5730bd93386262851499bf041c081802a99bb013405380de99b708541098284896715fc2594cd9809e014c24546a3895605dc3518bc1829619fa36dc4c5089e2f0436d4cd7899a0652271c4e30835335636486dc99a7190433f805102d9334627781f4815713440554ccf8a7e163a666c049009a122a5ecc07f01ee04ca078cc9701e207c664b81f303e2062c5ec4ccb81e603dc0154cc9810e01fc0154cc7898e145265ec1fd197933160e581f0896712ac25983e481f30edc07c842e992f071c0c481ee8183325c1c94011818200425ddcbbb0d7d11be213846e9987010406f4c63897e318a660c4bf14ed31162d8860694fb062c6224717888e0fac1d787168d97111c1f58a7d0d9532fe07d81f0997b0d9c65dc0fb03e532e62c2896e996f1b242fb4cb5818613f40ec45cf82f6173c5e543dd89ba14521e8c3dd07a212da659c5750ae612da15fc5b9057d2f3e5e785129963179440b4caf872230a2656c5e513492fe62f2886c95531334364865d0bee12840ca4a8997f21a6251fca89147e044c5544cab88aa145a646c4c5191930de27b8c36994313dc65086e6995305443514ca7838607625e7c7270dd505d65e78bec82e305d400b81708dff054c35146fb89f632845db46ad82a20c643514011818602f41c986ad00210fb637d83ec80db1bfc0368010994b054c27d8c9e99472f241c14ca18dda0ae461b4c9f859e0e0a15ac319056932761c684f080e701cc08e4c9b89e6144a64cc5e50be9162e2c5858d0a9d325e3568684992b072408181ec9927161426485e50a060fac1d785b108361b5436b842d0e5e13843004c91948e17c254ac3911529318636a872d18c110b636486c5094617dc1e58177061e10b2647cc37191b2f2428a4c8b8d9217d2216c06b03750ece1d9842c991302040c381b4990f12a425a81b4990b01341d24c4b89e612ec22283911895320e0fa8101820204140154c81848e01a263fc08b036531f621081110b9931ee08582068643159c1904c79830a06ea21bc4370e4931de1c7864098cb030c6324333872213e41998c28950f2a1c2434c758b5a1802639c41b13c61802638c38f0296122a637c0bb0829025602e809498d317946344c6d812a007c0b64c6b894217d2634c5b10c01319627e82b90d823192633c1bf03a931960ea840589ca1012631cbed0bbe2a1a630c41b18bf138c3004c5d8bca180262dc1cb03e9316624085f098af17f462ac5e50c0510a62d2842907ed0fce1f9841098a7011c1d24c5182f607040f04c4f979e120a626c5230a291b7e07f81368d970e4461484030d961b7a600c4f30bbe3002625cc29179a1bb4289432f89f20e441978c2895070ebc5414c45831200aa61dc4ef0865308e05c802a981b128c1de8c289803144c5e784868a6718ac29943a78ac60e9a53ec5bb08351c1632e86c9099a29f438247298e520e3c247469d8d3a0b2a5ebc5a705392f06159851894bb16142fc47298d8a1b242c283c7093a17da392c3eb08351c8e27b8c448e431b4420d470d8e1a031a38cc3ef085d1c5e2d8841a8e23158c1d1470d8c4a1912383c043008e122a065c38501951bf62698c3a8df30c4c60042d389f60b4a351c4ff0d4515f627f857c8deb0bb46064633899618ca374c363178102b62b080ac8dcf13fc37c42db8ab20b6a372c25714b91b8e12e8bd683cb14140f2423f841a08fa28cc4ff0a310b5610882d48527083c1494295841e0a521c9c38507250e561c283948443) (ReplayFast.packedGroup 6 0x1fc046819912f2359c49e419980fe253426c808d0332052c65088a48333131427a85150dd62f7c3b18c87036a05dc0cc81e3038222920ccc4c509ea1454378870b06b6184448885ad089206626c6c31512b133c61b08cf09ab70b1c2c383789a83356c6a08d8b862a25426adcd5b00fd36262be83749ab735046ad8763029622a465089929ab70c7448a4d41932613144bb8d71115120ee293851880ff20ec03f88b99706219241dc31f02f601fc5c1883b1152215e0e0829090772e0c1b08613132901fe03f883b107b0d444a4456f84ae15ba41dc07f1a8221aa03fc83b00fe0d44428483b80fe215c41d86ed05721bac5ef88b910c207141ae81e501ca212c41b808f0cc313dc330483b898a1b9c5db8515107a13d433b883a91731bdc35b8d5b10c106662c382c70b9901fe42b88b9033201fc3738bb7115e361633b88aa83330c7c262817b0dd61bb43778bdf0572197460e8199029601ac5f08d8502f60c7c37f8d8786a2227a6c2c17b115e070427b8d6891730c7c1478d8500fe1b9c5db88b70cee22e26c2c31f098a1bbc32e8c1d02962f846c24d6788ca359a6c2c31f02f6229437f897c9b0703943304857932621946c2885702f6360c4544d8590ca0d3c18f828f12ed360e65489509a470c3c2fb4c0d8dda0ae461b4be5988600aa5e5c14b186d065e0cb8be5184d064e6918bcb0cb21b643398c0d03253606024816e9aff01ac613471988b61c62541c139026610d422d846500d6261c541898293af113c21f89d69afb332c099441187421042043c087026532be2238cae9af70174015423b8476187a6bcc10f03b135ae6b581d8850f0a1c68a4d7787ba31520b3c0f3026502260448167036532162068c849aeb119c06e4d7381a204d26b8c35d14a901f603e8d1f027135be1f7845b082535b60a58aa899b30b1c44d47078d6e0dda1cfc0e5027501561cf8707199a336402a4d6b817604e26b4c1d90c9e07826b3c0d9027935960a58ca09ac70b2407585b29ac3116428f4d5f8bbe17ca6a6c58512ed32de35b86e097c714cc393c2c917c50eae16a83ab052517ee18f8c1c8bbb128465b456b8992133c63b867f0cd229a2299c58509921b2463b849d0db902fe05f84951a99055e0a581b4817f13f40e083150bca0d843938d4d177a0dfc2ec85dd02fe060435786b10d6617ec1cb82b90d92181c0eb81d90bee15ac0ab80bf0a650b4e25f85df03820b4a6aec315063e214a6adc35d06e935661ae8bbc92370c7448d4d5786ba2532248c3eb058e12423fcc7f907d613e616385870921120e25f84f90905355624f81e29aa70c7448e466f858e161c18e866e9917019c25b472786c217943938375092a322c3594c6b899213e41c884830bde0f1a1b1c315038a0d741b1849505210d8e1ae81c5062a2ef41488c6b0d650d062f281c506c617f41a08c550e561cb435486c90be20bb419e4d51862a29ca43ecd5110f931ae3648c6a9aa30e443884643818a190c03a40678716019a6a7c319129d32be27c8585195e0cbc5e6849d0e2a1b726a6c5e50e4d190e321863a98ef1b1463b83c68e232c5c3888b188d8f30cc363865e892f125c3174d4b88c203e26a4c46101b9351e2c289be9a8b0fac3aa4d4386c2269a6a0c5ed12fd34ae1ae897e9a472f7c1cb8d2a8bdb0c7c147454d8a8615342f68d22857f085415f453b8a76150c2c74d3f9966163a2a2c53d0a8a164269ec53d0a8a0854109858f05052a1e25f8a868643014c1904d3b874a0e8c5fb80470ac60a221a0c5e50bfa0d8c617430b8a6e14fc2c842118616013c11c420f841e08441a04d39828a0b8a69bc59516190ed6267867e84e30ed41384a3d947a1b721d3c3d5074d34d604f8a889a6703940994bb58bca2ed2627c4c509ea177c6274d3192ee01c44064cc786c6315a627c4450722313c28945a589e216942db83f680ff13d4663406980fe01a2697c7070369215e18a831f10ad2ed60bd8bb49a5b16142164cf186ba26023adccf10eb623fa22ec4d508ba0d121bcc36106f2125431a466f838a19ba1b2c36106ca29b65ef83971a591c9e1b0829109ce0dfa1b2c31f06c90de62f2836106f229b435784e70e4d34b61b08d2b98aa139c5e54d2997be0e5c0f284e718a9349e266831f0bed30ce2668c329a4b0fac1d78d188a9717944c642bf8a8a085c2a582be9a470e2c23c84b69a43142c23b80a89a3f033c06a802a9887134c0b28c4280d303dc123813b00d20edc2354c81830e01a2603c0f7076a3202529c4a7180d287e1b0835f11b90f960468d0d07c91d6e1ae8a528eb313640da81b701220caa3aac47509f218ba390c7590eb600aa2fcc7550ea600aa134c58504d112462d8807b0b9a1244390870880f7179450f407980f2000403d45f38be6124c2fc4333888e161419944b3871e12ca3b1c32518fd1d863b08763005534760c380830369346e0488325036533161b48cc49a3317942fe85b118e5345e26a845d0a3d30b61af88b2885f118428f84a7095610bc27781ec980313e46574a5386be23d22e2c5c514a512f62628c00866712f4199432f897a0cba52ec4c314b92c1621f8b048417061461640ad841602b216dc03905b50e76268839c9a2b17f41af8c549a2716c427186048df7056c37d45b38b660792138c47704e110a627880b3085134460fb81850376)))) (q (q (ReplayFast.packedGroup 6 0x52c0ea422f845e01fa134c069131508be034898b02f61ab403481bd8dc6253a0b3c4fd0382196432d8bdf0572078432781d482af111c38b85b107d60ebc36a8c7309c2128a07bcaa90ddd03ce4e88c49135d02fe2278449137902ce4c18c21131101fe453806980fe1614134822f037a070405f84c900d2055c5d184d70a3e10d423080b306c2107418a895319262552059c1c112b6266c4d082d309fa0ebc2b589a480d306f403f858504d202fc117808b038213241dd850b0c260c8c0b3841d0f661ec46b38d2b08ee134c62180f300d212440a5816901662f6407b80bb0276074c21a85330cd112462698c8909160e84015415781160704191849105220dd40bb84a10d6a189c3738d67134e134c0ab842a892307041b08d4312b613dc3738ca105a61bac376814b134a2f7c15c84d31ad110ae1bf83bd8cc20dd2197c04f02e50c8e187831518fe35944ac426980fe161413480bf045e1d8c0a5832502d6022c1dd861b1746135c69d851f086a0d3c0ef8cf106da293c5898359077a251c197894284d301fc1178613037a02fc3b1814b02d607042648ca1134613ec0eb86650cd22f7c1918c011332184c1a7808b1a56079407288c3129108be1178315063e214c117831f06b22142117c22f037a070403f84c911320d84436858504d20704264817b0856054460e8aa90cbe18dc339866917521c7c0f081d309221b72215c36112b509a61a78cf0845f184c03f8585037a070405f824b0992042c26d8315063e09a43a3874910a613dc373844f0dd61bb43778bdf05721b24362869f0a5e078c0f283cb078e12840c0817f006617c403a86390c7608bc328809d0856339a34fc35d069e218226dc07f0b0a06f40e084c9083a01fc0de8167107a34aa248c0e501761274099813900d61a7a20dc4db0835059e2c281c1099213dc373844f0db61bac37686ef094212745ef82b90d8a059a134c31f10d506f603f81bd04d21e842488ba309ae147c21a8461116622ac64988ac892309a445840698116310c26986131a1e3334059818700d109a60de80bf00fe124418783150f3e13242ee86eb17be31fc0a5808b04d22284452816b038a22bc0f2889f1896039445588c381b204ca248c1bd00fe132446185850db6113c2ee849d0dde1b242488a5d0bbe22ba461c07f09921b6c2ee84a10dd62f7c19b88a50f3f0d3c45044918992134c63b41bd892220dc03f879f037a22ca460caa90d65212e22784c90e511e7e03f879f0f43184c458479f9b0e09a44528837099233fc5ef86eb0bbb113c28c421d843a1b72248c31f106d0666602823e817f06642ee80bf062a0d3c48740bf8332124403f80bf0c362e8c26b851f086a118448c891f1926245a248c4910332184c48e45dd80fe0eec2ca85dd0332077c3cf87a11182212c2c2836d162923063098d528f431e84309884b0382132444cc5850839212e1ae89268f43070426489250b0a0d7420e479f8bba066405f807f09220c54488890f06ba16140b5891b0dce1bbc36484c903821bac5ef81e3094217c40f280e5093e1b1437682b909ee32846b58481086a0f1a398c14b0c3d12462ee86e70dde1b1437682b90dd62f7c27b807f038213242c286db089e1242378c44518d517760cc889489bb0ebc53086eb0da210da248c4a1093a059e0f08167079510761ba82910bba1aca198c5e5185d0b4606c8d6e84d30d7445241bd8bca29b438986dc833301fc1dd85950b12321a05fc84b017e01fa0b3c06b1b0502fe1dd85950662279203fc07f02ce2e8c3098b8304d206644ca8d8b131e1e843cf80bf12a1066603f816709ae184c5c18199011609a40e083250ec606ec0a58177132a17941b081e3037a19c426e8a5a84d3059c5c188a88333059c03f84d70a3e118421a8b830c262e8c0cc81c105a20c745d186131706135c28f843508c206640e082d11706184c13442d1925e24b449585e506c216c4303872f0e621b5c1688d550e4909a66ad89948333231444c82691182230c18e849082cf059c30d40f381e602a409941679b0a01fc37881991aee34841a7841d1ace1ecc3d881669a4301fc3788d85033235dc1a78d211acf268c16989589a430e746b3891c816711dc28581cf005613c469080b30265059e0468c4300aa059a20ec08d0839301e2628c069b0b01fc3788d770dce1bb415c86eb17be13dc6b281c109b202346b4c1b502ee35a20b3c02b1a42059a6bbcd870331015626c816900a9359e046824b063a0cac52681b302d208e4579826115f91bc637889929a8329a433f4c078d5e1ad41cb86271aed1bc603f8c070de222a44a882d313211bc637887630b2a24542c38c87858e2c02603cc070de3052c3784c07891a01fa378cca1115110760c38c06848704cc09e80e5086a10720ccc07f1a8206644bf81c5011a22c4378830f1b1a29440d9816b02ee052c4d1833709f6090a378c35d038a1364148837502ee1ac40da82b90296187c27d84fd134619dc4cc46618d620d8e15c8bfe8333350430d807f011a06640e2835d0de219841b18d590a4a177c2be88af09ea3612330c4c50cc213dc450466186ba071428a86eb0dda2f7c15c81e51142039433046f1898a05ac378830f14a205dc19b8bdf0dd61b9c5db88ae8de335c41ae81c5115e13cc6c4419980fe13640cc88a505a632845e0897c8333) (ReplayFast.packedGroup 6 0x159411c460988fa11dc0b945f589a605a469745f3830a32f22eec1850a5a07b409d81c714810f2e24a849f079515ae266831f0be9139e0a583b484b32ccc5a88259164d13965778af304da2bd224ecac905e62d5a217c42f04c6097c586442f9602099c57e442389ea112c28b442186de01a20c5c0fb03ea04dc5df818b1a3d107e210841f093a317a0f3c0fd085d07960f381e5093e128427284e70846278c3044545830a07ec0f940cb8ab21004065452f838e3442284c2c917b632aa270c1530b9d136e27b8514896707141ae81e4894707142fe8c2b0a3101ce162807289230c4c147448799e21d6a217c1ff085d10b6264842c890710e46494433888631f2065c03901950eb61d6849d18ea10ca22fc1c5072e2f7c2fe8d0888af0d844d24445871e0c8a21bc7070ded10762288a6087cf2f7c1cb86050c0e139c68343dd87ba126a1ecc38d071210521e6c47d08f60b821d9c607093a344a0abc44f02ad0e866a7886283c30c940f0439f88f232721cdc4550a310cee227845510450c8e20a841707de11c2134c3ef086103e607c802a848f091c64041e181222f4a0cbc06b0371058e2848a7e81e70e8424540b3898a16142ee844f0dde35b4394407f87de115c1d9406980d203cc0598ba302c60eec0cb81e1011601fc4b589290b120c5c13481a9011634da134cba312520c5c2c488bd091a273c121c5df17da291c2f9407f81e601fc0f0c0b300d203cc5d1898b03c2065c034894f114e05d44c441e180d2229c0348163099203cc0f082430296113c27b8c0d0a25090e63f830f089e090c27b88a684871324289822f90961bba0f0c19702c603cc034832b0366052c0f088a6832f03cc0598ba300d2262c079819700ff022c03580b302c613241dd806900fe16542c284f70a2a1bbc362844f1632309c22d8986832f03cc0598ba300d2262c079816b02c61324034807f038213dc28a86ed0dde0ae436486c514d213241dd87630366165418785850bee17cc24e8989089e065c1e341e1899208720c9cc91090d058e07980b3174601a44c581630166107423280f300d2131445381c109ee145437586ed17be0ae45e5808d0eb205dc1cf81e082c702cc0798ba300d2262c03f81c101e6107404680b308ca01a426284f70a2a1bac3768bdf0572058c0a58ce7017604d407281e102ee12840c98a5082c7023426c816308ca1b943b18d1d036a294c0bb83e707c607842a2839b01ca35cc0154157887e26fa044c325011102ce07980690a0a02cc1348157099208bc4e389c509ae184c28f8475139210d423085e513860ebc2d88d2d18c108be079822f09ae055c309851f086a1184034824285ff12b40c386c284d301a44c2815700d203cc11780dd08c2037421a861309a6090e4c68c93130d08be059826882af01a40ab8b83130502ce0348985016608bc287815700d2313c4c4417582ea2eda117c069130a03cc2878157098a01a422284f5045e144a059c0690a1e02cc4a7422f8dda0ae4269867f029630dc453415780d2262c079806902ae02344c1415780d2055c4c2421d89ee323a0abc4c5016601a427a821d045e260c0ab85150dda0ae4121814b19ce02ec09e843505fd055e05980690892090c0a5815711750bfe4a784bd1311090e26284f50892144c079806918fe1d6418786ef0d921bb45e6894f1312177c24184b30be508be03484f5098a260c117814b00fe070428a86eb0dda2f7c36882b919ce02ec09e813308be03940f0849f130e0fac121422f891a03ca10ec0f301660cac0d9814b09ea13140348c8f114d055e25e88a2816701a44c5807f09ee055c26485150dde1b1436483bb01e605ac0348989130a312c1c8844502961d8c4898589079a02cc035849d1a4606ca0cbc4811585055e0ab861a83270c3c1928adb1225055e03f841d00d2055c4c541638306058c0da415781e6070403484c509ee145437586ed17be1b4415c819302ae01a448980690f361e7426285150dd62f7c079808d15b60c3c49f8a5102ee061c0c181e11a3e34ca0c9c5e3094212740f1898506b618442d685b7086e261a0abcbcb0ec503ce191815700fe01a410e8b8308ce1a9406e84a701e605c40c9898902a6065c560843d07b225a20c9c965032e2702079c34f00d201fc10e81571706184c23380dd130605ec0e080f309f6054c4c68cfb0bca11d4266817b0a0a064a0cbc17b032d0876034898b00d2055c03f84cd02f6070427b83830dd61bb43778bdf05721b140f080e503b202ec541419786320bfa0abc069045e2e0c0ab887910ee111c2c286131102065c43d846101ba21f20cbc4471a4a21bc0b3c351127d055e034898500d201fc1178b830c26059c4c184cd02f614142238585032e17940ab898708c21c441c88988832f111c4e8839106761c4423089cc82cf01fc117861302f601a424881671392179462489ab032e0d3c4b34197899a0c640a8821d1839059e248822f0c26136c1a7806902f6133406e846100fe2e0c0cb89691a8e273418c81510bca30740b38c32832f1414034817b099a037403f84350b0a065c251896c832f13340bd819689b703742308613099a05ec034850509b6152c0ab898c89b7273462489ac832f0c640a88c1d032e059e0358166894717940ab4491845e2e0c20ec06913050c8e0348862845f01a4117886283ab)) (q (ReplayFast.packedGroup 6 0xa40128021073e1c840df86e709ee1bb415c8c6f03b10cd63e783350eca0d7425187d10a161bd21ecc7a303a20f642708389071a105406c875089c30e241c68471081d0f660e883d888770dac65d43d98f66070c3d3843b157a02ec1ec44dd83ee32ea17fc43f19361bbc36286ed0d8213cc26183af07d60e4417f84dc83a3184c0e842878712342a0e8c3350052009414381d10a0e0e7a265c4e10ece0d742f68d630e9a19e439f42878f3a15242a185b90a0e14ec3d3838d08f213c40df851b0bfa34542d882870e5607fc4b28501071229bc68584cb0f89146e283838d08f213c40df87cb09921d741c48d0b0fa229dc3c984df86b201b2160c1850a990a1e68a872f0e161b5c39686c50b6217942808729050e0ebc21e858505822ebc51a87350a361474216428786be1cec1648286893b07fc6ba42c1888613242c283af0581097612e84df05da0bc424e44e1838a070c3a744cb87d61d543e343ab8dd60e5c35381c306be0cf419f86050c06027c2d085e70755116618d8be88867006c0148025004217e21f6c1c10c3a30721eec1c309ee299212ec4df04ba0bac1778b5684fb09f432743b1875e0ec41f642c38cca32d2160c433184d0aee0878a3a853b17f462a852319c100360fe850d01f622645908cbd057613b40e484ab096a003429f857b053a0b0215dc1fd01f6226459082bb058607245eb43a5842e085407d83670575065626383750d5e1acc35a83970cba189c1ee819486f307b4277868681c307fc44c406f8b0a0cc2036c06f0c3224fc1bc80e103fe1ff416481fb10a2227c394893d00da0d3c49b406d86d2133403686f9021205dc62d43798c26252a070c92501c21ff40f38945087a184c4a585b1113224f41af8d2510f2250c5d1885081c3249430982c91296179407088510d16107c49e40e1863e0f2a037c61911b2038449f889f00de24dc16486131296107c1a7893c80df0b240e083150e1e1abc35882b9196a250c309894b0aa624b40378d29128a16b407281ee81c30de407087fd040221421bcc8d9127e227c18f84cd06f2251c309855309ce1b1a1bcc31f09c2184c2a940e181c2236430c806881c3132c3fe84d70a3e10d430c893f0c2624941dd88d912960b242c2892b06f22514187831508b224dc0708943182a05ac4a383a51529132e30c8925127e23643fe84cb10a1154e1b0894a89c70ebc21e85b109c631721e5c0710b0a114c36e871b0e3a2ea407183ca87cf054427d879e80db1794324856b0bb2349c2a98151063e1334164870f0b021be435786b10d6605e41cb82b90cba074c5ff8191017a31742d885af0f061e040364159863e179421540a38bfa0f9c62486e905721aa4317817f0302187c19f80a302b2168c3884967849e2e024b2c585163d24be2f28315085521e62f2831f147a21e248dc91b08451a360c281f70d1924b6221892a87670e5c36885b108860eca495c36103c9249e0c280fb03d9125e68c84970e55107e1af828680bb0b243878377061e0d6c02e41e58b62107c07581e4924b250460d8619170603844a1889f0ffa24fc06182c915210e961d28c530365247e18f84e08483070461b824103c5246e5e48cb48e231c44149491996da2c9c1788b64922f29ac531824d14b1230e0218c6c9147029c5d845e98bd20b7a399cb6904c62d821d2c051074913860e084c109c11bd6012802903a20e7a363c1c10b9d1ae61a182fd05bd0e9e20683a681cf134c320403d807a039a159c14105651a3e24086f505b5132e0bd84cd063e161422980710d8e132a33cc20100d119d655486b887970f2c2654671811200aa24dc3131951107e33c87330cea1b5c07585b1083d0f9e39586710bfa126c19b406f86c20f9c347406d80de01b238fc5bf0b8e28da38ac1531851045e27b861e822b0544189811503a619a415c865d0d62064408c837a822b045c08a837b17de0642324c7150e3a1c7c15c80e30d6e054418981d311460642312c66505720e5c376860309261452077c6250c9203ba456c18506d2316a244ca690155065e24486e6824f06140fb852d024e290208ec37b023a0c3c0cb409b81ca043c04d81f49147044c1bd489981f6331243ec40d19b901760c2805c860b0c14310487b896e0f4c0dd48798bca181a1ccc399081d20ee1b5861090470c943d0c09117a11a8635085148f3f177c18c8a8686930ba45cd42198432085c1a4440388f60b8a17fc4030b760f1a086ca91021a292a0c1c18305fd169628585a48eef13ec60f476384ee33f2057c5e5015d1d6e0a88c9e84d30c746ad41ef88b209a202ec1fb09ae151402e81ee8e9313146268d148107061c0418bd08947128c22f86ea8e8f0c4c263883a8e530c7c539471782a20c4c5dd47118c561a4a2c9c36107ce164a35dc1ef0d7607d2383c563075102862ce80a0852b0bbc1798af680cb167414a400d801a092403284b6803b120458d4015803a005404b46e58ba20b52361c55f05f600ec11246ad8aaa0892352c24f0449132e26587768d3f06140dd8d11024f049c339c1c703d9198655f862116110fce04684d9073202ac232805507c6059403380d107e50df61be832c8cbf050c0e8465194ce1eca272c1ff170510be21784e4856730643318cef0a560b52057c4c50b0a144415985f080bb06ec0db805d008602ba327c0450473) (q (ReplayFast.packedGroup 6 0x1f7410180db02010026505825f044a13540168a0908ee27a401b821f0cf61a0c33186470c7e02e40b789e1022601e41dd80091422158c38383a300a20fe44f880c7031e001c03a4009806e135410f86830c7e0b6432386810caa19ec33182250016063c03a80070012031c1c8815c801727c41818a1b141a002c16d8a1680170e44063800b0dc901e6089807900ee063c00489f10606286c3728a0c82df086c13c82a5121902e64f4803709aa282c12f821f0d060b641878a15051205bc4f880b9142213cc1fe8c1714350ff61fc83fd142604c422844f3942200dc10f868305b20eec01e8a1a817300b4504805f042a13b4275847908fa011c01584f301710a2650a8a0b04360a241528d0289e7170415b8a18844b08944f0802d141233e417242658bde286a112c22513e213541878477095a12940358265031e06e442e8a1b0d8612043418a110c7e0b9450584e904360a9442744e988ee013438383a707761386509811900f10b9650d85ef1429089626a847702e2063418784ad094a11f40b980430376278413280511422158426e89e9006e0894341863f0c8e091c4f784771416044c03a8079000e0f040638a1307220b9226ec0490c11128e09589f882df11dc23e804302dd0b960948812805b00b4122c55b142d00b612286890cfa1354352802d006200ec4f089f1049f128c4fc424589aa093c23b82e50cc619ec26e8c47048a285429086a5007e00c450883db13c1137612784770002016435286ad13c2158450a83db1421135617382e909970f3450642e5849e195c127852b05ca283416a8009047d0b9623d847d05ca0d3c17044c3808211e423e80a71af5128e23b847d02df06940b7449988ee11f46c0434985ee0d22245c48b089a1124416448b905611544ea44518a3a11ca060c03f0181091e0178cf481030204123444189821c5209fc55b027d0f8e091887c807b157401e438595960742008c3850021064e25f8192875712fc657426d86c233ea133c283035e0a12060c561018202b212dc25704aa245a12cc2670756096412a825b166d099e136873304be099c5b1426d964e2c8c1368b2887570934129896686372e6457582eb174d09be53d8a4905d629d20ccca8d151e0bb4545410f84de043c2df85c11639043e58185bb1601016e02d8199045903a629c8c3e817b13dc0e180e9021e204c05e88f1029b0d742be86e706ee1bac3768bdf057235e425940bd81d2043c40981c309ee02f44d285fd06be18940a6899d0882145c37586f70d4e0e5c35b833f09461684302414d89ee02f44d285fd06be1894084835f0bfa03a40878813038613dc27f8cb5132e2f1c4c884c308a210745e786eb0dee126435383970d6e13a4251859f0c0902f6074810f102621a405e843b133903a60e184f707061bac3768bdf057216d430f81d90d7e23c40a683ab134a0c6c074881286370e0c37b86b7063e1c3a118c5b71075043e43481c309ee1ea43d6810f11e20d742be83750dce1bac3768bdf05720cdc259861f03b205fc0c0809d006a18a432a831502b9043e087838d1349043e27b874881d322bc1b5839f07c621a205ec4410a1e042c1b787ab0f521eb43d784f70386145c4a386ed0dee0ae435b861f03b200d405e848b01ca03ac074810f11e20dec1b584cb10d20824391814d063607c44ab862b04621a0c6518aee8997110427b85170dee1adc0e186ed05720764245810f06f60c3c07588f1017632d44cb861f02961064287810b030a026c27784b1882a104c23883d717a5122e27b81c30882145c37682b903b202ec65a89970c3e052c3758bdf021612cc47883e310d2061424544a3838617f41af861f03b20cf419f8375006a050405e82eb0526194c0ae43e389ee0e0c37682b90d7e0f8a245c4410a2e1bdc32686b70dde1b1428784190592047425c84d9132211c42c283af08d730e41e3443b8b6e06141b58109107607d42588c3a875717f41d543e387c6255a219c6ab11e10f8e1ac894681db0274076870c830f05cc01581870df90f8636a872d09c50e7e0c284dc83a307441a8877e83cb110c0f2438b811a2f4a0e8c7990866074430a87a703a20e7c27b84c5087e144c375839707ca0d5c3c4438989b20e241c583e107c6024468643e58bfa31a21cfc7b30c320742162c27b04210b06162819683a307443ce801b0052009401082c1087617e4262801b0052009401081c30dce13dc37586ed17be0ae40eb814b073e29dc379874b0f1e0f9461881e10ec205dc19b439f89ee070c37386ed0572075c0a58389073e1eba21dc1d10ca20b021c6c1f7030a10ea19ac1f7030a2942160c1d10f3a1e9c19a838d0e6e1ecc21983d909aa0b2420f85070e96184c16084ca87b30c7c379859b0e1d0e363d781d109a20e24320433583a20e241c684330dce13dc37682b90c3e052c19a839f89a2122a19ac1c309ee1b9c37682b903b20cd4409438d803600a401280210bf213cc0e186e70dda0ae40ec8737066b02ec0618389071a10543d2419586be06520e8c3350712039c3ce81d1066a0e241cf848f003600a40b683590f0d0e7e3d384c5087e146437682b9073e052c1ec81170e810f6618f80b3022e1d5a1cfc389091d0cd60e883350f9211ac29d87a3071216145d687a507221eba19ac79d03a20f643e789d7066a14341c4801b071a) (ReplayFast.packedGroup 6 0x1854119800d04a62694127c1f9030a17f427b829d0dce0d6c37581f3072e0424634899c801b00341268232801b265c1198615001904e60898afc801b21a41c186ed0572070c27b8245049e094c0068813134a0e0c37786c50dd60e5c26385fd08aa317463485ad133a0fbc03f8109075a2a144c8400d83fa03ec1d2835303b202ec006813901e2116c0e8425391e20b5c4d2424f86b60d9c219424d817a2622122c86900ee255a11bc2c9086e32aa119c21f12f9089e0c280b10ce1089618a837a84430364152421f86a2251a10dc615134908561ad821503ad035e37684da81a3034406b4215837e1aea108ccd507c108361648bda8253023409441f18a0617f427e81b587ca0fac24b419f89ae07ec0c281b482df131c35040878a023512013c2f915ed006600c802702e5007e0d58609033d004e00f801302e5012e08081f0801b003407d808680930124025825c82c305845678b7905e62dc20b0c16115a20bac5b9416185f20bb4566415f991a07620aec2ed13f905060228232826f2e441788baa826315942c8412d88ca105a094c4d9188104961938adf03650466061866b0d9e101465a40398ab200e435e85aa81ef13dc3368bb68183198457982f1162102e621481f4814f029c05c8b7d05d22ce205cc2f705da2cc2053cb8516660bc45bd4099838a0d746c440398ab200e41c9409799a605c204ac4cf19a5024e457831902aa177c57340798632335a03bc4f7158d01860b481651905017e3118d5711b9011e52081b4808310941dc403f83861ddc35f8868807b11f4201403b86d6186a018c4eb08ee00fa00ac0810055002623b800913f6005401d823704fa0f6c1518307061a0c0450889e9142e286c50789f10d1e283200ac03b001227ec0188a0f060e278450584eb08ee159413d801514361ffc6088211002627a4508841513e2285c20084811262095c3b18a08807728540538a0a80630b944f0800913f60c3c01e89f1031e129425681b9141609ac2758477006227a401d8273109a286c2408a11007f0c845f983d5082500f623b847d009e0c340b9403b941201640178a0b022609ac0c780750c7200ec1e68a0d05d60aca01dca0b04d600244fd82e706020acc5064031801227ec2b289e1061e12b425282a3180627c40dc818f10a100b62328136802b09ec11c400b88ee11f41974009801201dc4f84009943600c4004800b024a27e2005c009007600fc50a855505f6089c34182d90062002c508803d077e284c09889f8801700c400584ed09d611e423e8047005a282410a805f1a3e308a004c03b007e28542aa82fb044e00545088009141200b601f8a150ada094c01880470cf63064005821b08ee282c67489ef005a0ea41eb816e805b14f426182a4801300c40238009141e09d402f802d0125005601d803f142a155417d82270d060b6434086550cf630640188009141e11ec23b847d0902305c01e8813077600541258275141215b467489ef00c2025402089e90186057c0a08a0d05fa0b82030c009141e00c413a803f0436099c4fc401587f211dc00a8812807f00c40048a0f08ee09fc1ed8a11007e1584030807713e2286c240881305f6089c34182d90c5a305c01e83f90776005604c8015031a05840618cc313d101de0188043049d0186030821b054a002a030c4a30061014609682a48063282c0188a130b92285a018c9e10062098407b867b183201841dd8097142a01444f78057047e0464504405180c201441dd8077084e030423840618016086c15289e104c200c407b86830c7e01e44f78077024604a405c846f142a2784018826101ee19ec60c8009141e28642b78a0900c21d8a094c261006203dc341863f00f227bc33d8c190b82286415b820d1411025e005821b012e0a92060c12913f101de03b89e081730fe420680c1142101de50580b900ed04660048a0f04ee165203bc4eb08ee284c2e58a1500ee0eec1e08a110ac61c1c1d1804d082501de08c803104c203dc341863f00f201dc4f7805914120adc50c85bd142d03de1228bb2817314744fc409788ee02e2016c1af13f1002e50d800b05ce0bc4265400b9416002c004855f044219ec331802d13e224dc50782fd141a17440a082d4805b0884341863f121a285c0368009141e11dc0a5830909ba24e449d89e9006e171c5078a1504fe09dc4f08a090226016403a80f7176d002e131824d04c228545048cf913c100264fc8a0b0012002c095802d1412010402f825f08ee05741328a1504f20f6c04b8a1107be030450b83fb142505be2e58a1282bb00b4504805f008204ac1dd809704f22854053c5c7142d002e0048a0b08ee27840058a15014e02e61dd83c3078a28446428a12814f00c426a825f043e1a0c31f802d1412170403c8a19056e27ba005c9e10062097c26a802d1412085423c847d043e1a0c16c863f001601e44f78061014e00ac02489f10172063c27040b988f211f410a8061014e00ac02489f1142e156c1f18a11072a120450d407980ae044403b400b93c200c426a825f043e1a0c31f802d1412002c4f88499031a285c2df8a19056e33cc4f7400b93c200c426a825f043e1a0c31f802d1412089410a830f095a12940a5818f037213a4508800b022227bc15b8051943216fc50b400b8782284c097847908ee11f403a88130faa015c1c8835313de))))) (q (q (q (ReplayFast.packedGroup 6 0x5dc1278397057209844dc41cd84ca045406884e5039a184c143c4cf062a046427e8151099a20840e1861f0e2e30d433286690572127c03586d107221ac42bf822508ba172c2e087251065073600286131335045606884e5000a133c18a886702321f62068c115039a034418f8287051f0efc46d4115839a034418f8265050e17fc2f28729022a0f2c36e88030d92079c1f08960850f0734101c61312b5075e4b8811910150736068831f000a05440e681d70bca0d94394826511f223ec2c280710dba111c1c887ef0c6619a41f0806b03a623f405d84610dbd075e30981cd01a2054418f8005133613f4101866904ca1afc0eb81c111fd080e266865d072230742c28904839b07340ff84cf01a2054418f800506de0994196864117ee03020e6c0d1063e00142678613039a1ca41328203103604644d9420381a20c7c309826500e20f7a0e6c31f099e266c27e8119105e16141c886690d7e01b41a8882081a3214c06880e381c60ef442040d190a6001418a80d103ce07fc06e843501c60734441888509fa038443881c3036907360ff80dd086a079c26785330e5a0f8468a80e110e5038e309886c81a3184c002831501a209941f140d1862a133c03881191105001633b8d5d078a184c0028287039a038c1d68203051e1ca41df88dd0b2e1d7c1c880d107c22392147c8e7051e09944b142038fd60efc40540e3839a0f14101846706ee0d9439480e304ca23e2071c5e502a213342c286dd07221c6c38e86b30cd21cb45d480e3044a074c5ff80790176180424f85c308d50dde0e683c50c260ddc482849104ca26da1bbc6130b0a0e443598bbd00da0d442434203839a0dbc26783c5000a080c06e8d61086a0ff41b287f306ee1fd21fec0050783184c40b41cd878a184c00281cd107e0b461e0885e839b184c1fe81cd110e0f0442341cd839a0f045398265108507363098849039a2224168806c839b07343598d5904ca21d21fec7d3077a1f7a1e2c005093a0f1418a831f0fad0f163098005093a01b41a883de800b19dc00243ad91c20efc4b7411592ba29cc4b7407188a60eb2002c10b099e0dbc6ae80050406184c6b0811504ca01c208ac115107e216c496885e822b0dbc085820301ba10d46ae83c5077a21b2038c0710e4e0e442c28994800b3574132861307fa0014038ca73129a17943248d4d1a4d0016309895b0c260ff408584cf08ee141c08a86410cfe025446181c709e2101c038800487fb35745fc870f0d661b2436e886487c71f7c53987da87bf20345398816874720c4539881c86070e8c40742d583ee0b52096c0d902590aee27d82ba84830c0c12043db89f611021d3c00d117503ce26980f2809b01341d343b1870e0ec21ebc4d910f5060e2578182879307dc34f42bb89821212086ca3f021a044415d43c5875a211a1e0c3610bca139c21543bf899a07041b084e70b9d0ef61b084e7125d0ee618a88da875b133c5f143a9900235643f643a58b0a13241e443a3862a20020e7c8211036073c40f43959ab21ac415c873107690e4e18f858708b21acc1c8c4e715510dfe267811886ef14cc1f041cf87c20736267843d0a65058e18f85871182116208cc0c3089a13f438786b10d6a0ae408c8c7103a50346233847707de058c6a581cd01a210440e74047830a07dc296804686a706140fb8bb8868708046a4432f9336118c4ca4321973e2d2c1788b8a86272bec58382f115dd09061a1862082d329046be40f382d203ca06bcc3704820ae424a80d6861b05ec24d42b3856610aa038c07113290bf6189815105f90c262ea824c860f149c211410182ca05a40804301837e350217ec3bd06fe0dd4250849317f509e6354827885cb07dc49342798d620dd200cc1850402135c13c801917710b56192808b18f109e626b818504f203ec195852f03d90b0e24383770d620ae44c081c30eee256a159c35f10190a760fd8d608513042445641f383960da435d404b86d607cc64b81d1009507ce1b58231021212d40f94275881213c2126c5b703a214c210fc0fd0e31086e64a8107005507be126821f04ea086c0f7822311e107be006867910260b2430989a508ae24b44ce81c10b260ddc2d985ad0d6203940f74275843e086c1268275102625f4164841f0c26269213ac00d04ea0a244be8ba3132e13f410084d703860a744788185071a03ec1cf8385195a07b41ad81c7184a0acc18787ab1a210ace1b986af0d660e5c3648d150dba276a14ecba3132e080416388d50eea1dcc1c681e701f6177449a8933086a06d2144c00d04ea23c413cc08b0402135c0c280fb033e31e40f68133064a071c0ee4275838219e440982c912fa0d7420f8d630b660ddc4d2899d01ca1ac42db81ef857207bc65a8996849b21a410f82650436093410f424f821233445e2424d8c26093a10fc21f049909961a8806c84c7196432d8397057209865ff8c68836b17f428181b4849f25f439489a4849b0034122c97d049a268a10dc989001b22bc1a5897d048a086c006899704c2204c1318619049d098e30a86190186070c27e89df0cce08ca127c24f1345098610d85f30489086e4be88f104360b5c30c89a284af117c16142458c320d2c4be89a306aa0914457400d8c320fe44d1800d115d094e64b810103e508ce27b8caa801b08cc006824c829b070c27b814c801b) (ReplayFast.packedGroup 6 0x1db203dcba303ce179436e86c907c21ef44dc81270756052c0cf407180ba001400881ef09f607ec26b818500e201ec18781b701a2203203dc055002206140fd800503de0174038807b09f612fc23a850301c2070c2fe8d1506be0cc4395872d0b061604354862f0d92083c19f83870b46029464c80e58bae302414940e189ae147c21a88031036345c60d8823103e1fe440e407b80e20174002801103de13ec23a81fb09ae147c21a81850bca140c2c2807b061e06dc63c814b00d6064c19985d70bb620340e185fd1a2a0d7c395872d0d5218bc216820f067e168c05283b080f7017403885e50dba1c4c1cb8d15101901c602e8005002207bc0fd84d70a3e10d402a82c9083e01c403d830f063a31e4488809112ed01ee02a801103f6135c28f8435000a07bc02e82c9083e01c40c280e100f62e4c411897680f7015400881fb09ae147c21a800503de0174164841f00e212fc2f2807b0c6a17dc1ad871b0a8a192c0728109023626d460d89b881c30b2420f805d00e701544a64071859212fc0fd818509ae0464038830f036e31e40a5806b066625ec6b0897880e30b2408c858503f6179436e86350e360d6c3258545192e0394084810500e607444b089230f7a089a02ec223002301740388729002213941328976802301c400281ef04ca1ca4406872905920042038c05d00e2099408a405d80ba079c00281ef02760c7c39480e10b0a1c141f0897a8277015426f885281c3038402ec05d00d904662c2823a80bb0d642f2805500ba0c7c39482650796200a02ec05510a5006602e81190c2623d4002838509be0dbc00c41198c2623d402e81190c26139400281ef10da054c18f86f3057617844ca866907862aa208cc6131302038402ec61300b9037602a88da80231e54008405d902e0374132898100da0d640e1800503de13ec25f84d700aa1e443c988e700ba07ec35886b30a3e0ae43628435196a187c4b8814b08c635840cf8cb912de35fc4b940dd902e09944c0800503de0f64436407d80fa04ea068c14b01a1020e0a98158810312fc2c28c59074901e60a9861d097e054c2fd4011863e054c27d84bf06220dec250817902fa1ac43598a8705722f3432e87050bb6074c1ed81910786004202ac00500aa019e16981ee80ab0c54002806700aa07bc0ad8bed0486318c3708585094218dc03c80810c2632c4612899481030204309884881030f04038c1ff1171015618a800500a9019e18a800503de1c3c65b8bec80ab179463181ee800b0dbc002816b00aa01c403386791001019e038806700aa0994002816b0102020c0e18119184a1fac40381fb09fa037468b8435036a202208cc067000a05ac132805500e202040418d150e5a1b242f2836f04c204640f3880506061b7208cc00502d601c4033805504c207ec06e843504ca020404181c312a613f40da89548107133c46e880312be07ec612834312ba120c4b0408182d6133c1b78ba310061fac68a81fb0e5a037460d8435100a0c0c299407180ce0154132800502d60b2420f894c80cf00140b5820300ab019c1de80671aa200140388c2500aa0994406407180e2019c02a8265000a133c6a880810fde23ec47c83430402120c47e408180ce35441328005076a052c497835b073e2032038c067062a01542ff8265000a35445d184cf0fde0a740e7405580ce179418a8265000a133c6a8807100aa1c3c08c86af072e19dc47d87bb0f7206140fd82531a2e0d6c62289b880e3019c6a8831504ca0014267870f023201c435787b711f21ed44d9818503f603cc6b08253136a0d6c1d940678c260dbc00280670cf20c541328081010620841ca84fd0cee0e8a041c081062a133c08c8677133502061b7800500ce19e418a8265010220bc410835d1ab2215c35984a119a9020618a81cc80cf00141438169184a1fb4612805502d607ec309873f0e7a06141b7875902ca04040f681c900ce00ac040832b010505a6143828f02d2184c47a4169862a0014267818503f6184c06e85f5086a0ed40b2816903ce325439e882f0e7e00ac299821b076e1acc2a2835b06e60b1c04087fa82d300140fd818501ba11b429685f5076a05940a58613133613f421a8315099e0b9407d81bf02d214cc4ca416983a219a40ed80bb057e05a2147c287000a2e8c1e04287862a133c08c8071050e0a3c33b88ee851f133c18a811900e223b4143c00503f6184c19780dc84c3133c3f588e117460d0c10081d783ae238a11dc5b10b9a1c24368839709c5075e24188e4839b01c44ca411590c21f64071c2c9083d001626f800481a308ec68a400581c60014068831f051e184c071895a81a335740718005107e184c168400581c6034400284cf09ca045418f82650c26075c394894c822b3574071800501a213943eb837f10b1038e0688005022a184c07181cd04ca098424382fc84c71794131426182a2133418a899b09fa0fb427e8469072605442668315099e23fc46b861f0e2e023c33286690572127c36883910d6215fc11283450b961704392890a839b038c06881150c260c5400284cf04ca07341b2872911f604643f741cd850e266a071c0e3022b0c54068800509ca04540a88265039a179413082b284c70fac2d8843904c6335c24f872518e60d8c369426185fa0d6c3948151099a0c5426782c902321c3c37c86af0d62)) (q (ReplayFast.packedGroup 6 0x1ca44d3836b00ba070c18f895902a233040f78cd30952134411886111326267c2d68585075e10f455486690daa106c30f405d8312071c35d401580ba0d4400a835912990056008830d002a23a202ec00506a225fa01fc011063e1a8a00ac6e70dda0ae427b8011063e0634002836f195214940a881770429004601f86e70dda0ae427b80870c3e052c653803500d6042c02e86ef0d8a2f343758bdf098a0044041801502d602f40a780911ae20d7419b84b302ee127c3bd877d03c2018402f83f901d90056035803f0dce1bb415c84f7010e187c0a58ca7006a042c02e86eb17be1314008816b017a053c00a8d7106ba0cdc259866f061e05dc3b4876b0716017c0398914802b00fc00a88d100f6065a035c07f00ba00fc37386ef0d8a1b2437682b90dd62f7c27b8015002200141b78207010e187c0a58089064a346c0d9806b0122053419b8811093e12840b580810489024602e801506b22362044c03f010e1314044814d1ae20c743fb4089807e005446882c10fd9021e03f893d01070d6402e407f869e0172030c061128d01ee16388d080e70bfc076406192861bc44a0405f83821b9c3758bdf03c606040bf86ed057213dc65081d9046e00d404e80ee80bb00fc37386f70d6e1bbc36286c90dda0ae43758bdf09ee131400a801100c201cc03d894d00be1e2c3c6814d1ae2329c30f8337096601741d4830f063a00d40a58177093e12840bf8181013a022c0dc838b0d9a134c4a8863b017a091c040407b807e0044002836f05a63284122814b091901ce030803f0dce1bdc35b86ed179a0ae427b801500220ee41ba805f17da07bc26988e91782187a030c06100e60d4449b4073807e32840a5801105a612340f74061802a0d4446c405d8dce1bdc35b852506ea0c74487403f800a00fc03f81c1002200146c6807312b225fc169835d1346134c6ac82910d621acc25082b90d9219fc36e814b1326187c33b805c807f00144798015802200fc00a807b09ee1d2404886e700f61bb415c84f70e9217940c2800506de25343cc8797062a1494631835b048a134c030407b869e0da40e5821906a2179449b831518c601ec4a34015807e004404180050112026c0438d530f661ec400a409b800a0dbc3c28787002a066a043c2e5038e06fc1cf835b01f61a340fb81850a5a00143d987b112fe0054520816b0bfa345448e813313461cac06c84bf13320cc4043857f0b12267c09489928113020c17281c7037e03ec34681f7030a14b42f2800506de36344a487b30f6225644bf8a4118c6345409982450e5602ec06c84d3057226641a984fd03a9020e0028073102a038c4bf4079800a252200ac2e5038e03ec0fb81850a5a0b5404484a7002900fe0088079010600fc1c6809b0ffa0d6437386ed057213dc1c6880d0c3e052c5e6800506de20045f6848d0489026e21d838d0dce1bdc32686b70dde1b1437682b90dd61b4427b84c5030a00141b784550592089405181c30c3e329c48d814b0176026c1ac819b128a30540f08941075e161422283c681370b241bd830f017611540c2895512a612c41f484ef01362dfc08e84d91b15028e4a6809186b224f201fc08312961b9c3768bcd007e02445f6835912b5024605e89ba807f1b9c37b86b702d6256c01f852506b60e7c164881680c30c04030867e81070d4404181ef069e1b9c3768bcd17da24da041c3690396086403dc28903a222b426981010cfd01e60398079002201ec002807f86b2252203dc38d000a205403d80050d621acc15c807f0386020c0e18cb5000a363421d84d3133e266422185330cee264a041c1ef1982256203fc00512fd01ee0028d8d0e1d01e600289a680e7001441e4071810a2f9202ec4fd133100fe112895a8023214400880050bfe33aa00cc3d10b1d0046002836f003200441028421108100461a88011003221b41b580fb177e21841ac86e70dda0ae427b861f02961bbc6ae8853007e212c432805589a2334a00cc01109ee1f6428483591ab90046435800580ba01b41ac8073002201c41b085e5000a0dbc00c867903de13ec23a81c10a0a015442a87430e8a028a039c06d00220dbc00c867900aa0d3442940718c260dbc00880190cf221b202ec005002207bc27d81c100f10066036835900ba00641328071002200140f7806d0592107c1b0891f04d224b42ff81df06de21841b6897b12220c9457f82290a3a2e1c229844d12ee25e403f8bc701220adc140407184ca0064164841f00e5006630988170c260044164800503de00640ef84df0585017602a880080330d3c02a820280230064008805d00e2080402a810b09be01ea038c0190022015403884df0fd501c6038801900220b2420f88e880f7135c28f87eb184a2e8c23081d711c1017602a8019002200140f7807109be0172038c34f0032004406e405d943e020c41f40118a060154002801109ae07ec28f81ef08ea13ec02e807109ca079c1c28ba300f603440e185fd1a2a0d7c39586a90c5e083c19f83870b460294070830f063a31e41e4808b0edd038668a872d0d9212fc2f285f71932160c2c080e481a310d44ae87b5136a26cc16a83c907d6248418784f880f7079c25f8475086a07ec26b85e50a06161403d85fd1a2a0d7c3968331085a0c3c18e83af18f20f24045877080f707ec26b807b061e0c7463c83c90116) (q (ReplayFast.packedGroup 6 0xaa031c041012a13140e180610022061428684f7000a07dc2968c31066a0234057814b061e0744195806303de021428986ed0dde0ae436480910bee15fc0ed80bb19b606140fb80af03a20234296807101ea04ca048c08d0bc609c43cd8070810b112421f87c307e6270a031c09500820044618814b030a07dc0578061000a018c21f84bd129d018e00289868083131403084f7000a010419d85130dda0ae4031814b022d018e008806303de010404884f7098a0014030833b0a261bbc0c2884b061e0212031c04109ee02540308005098a0cec0314091800a01844c1408589a606dc07281b88083025426280610022061427b800503ee14b4048808b008207bc2698085188631e418780b10a261bbc2998982816310d40ab80bf089e0fbc3e087bf01f1010604a8061098a13dc002847f0082018e0318512808301840088005086a055c05f844f01fa0fbc218821f0f821efc2538040812300440c281f70a5a0184002832b012207bc3ce879b0df90246002806109ee0244288898281230014031c6ed179a03b2015c739087e011c0158827020e2f1a015c43508aa10fc0238389104e00ac0818bc6808f11540484041830a07dc296857900c607b40e38a41008e07740098041026902be07e837880c318541b3801103f206140588c9702520c9c3d08061012a02bc0a581b709a634f4006812506ae056c3bc40af8022082c0df80ae82530e041b3801103f20614286820b09da025409c812906ae24340a0842e825304a42ca4139812a00440fc8185192e06ec0d98bd109a616540b9804f085e0d5c48640af89ee0b3c119406180c202ba094c0e919c60f5a057c3570ff901862f9801180c202bc04a8011024e143c0028138815f0014008886280c30184008c615069602bc00884f707061bb4094815100ee260440682b5063200340b78d310cee13444bc8641071e112c6324129812a0d5c49b40af86961854430886d0252070c00887d91236219c09d84f70dce1bb415c861f029602ac43285e5015e0be436d413b825205d400640f782b603da09cc077195205dc0f98974825302544294011802204a4002806100ee059c4ba4061812a0182008c011025302540fe812906ce32f45908c97095606fc6528cd3001904a61ab885081cb134c07241279aba0e8203fc10b00fd047604a837c81bb003406e411b812a1372060c18702d9010e17380c0803f010c00f4039880200e208cc23d04b5025608c8359012904661aa86e2821304244c5410192362612077c10101dd045648180051125042600288b0820b00140774101800a028c4c540ef814622c2076cbed129d03960d2867e81c7071445a407d999601f2070c005114903764808005112103463f880050fc10336002880e8193070447b40c3852a2c2c17d8af0817b14dc66740b9949a04e454940a38172028c30c88a68173137c2878613001d029600282c705921f8a051c4df04ca184c00288b3000a22846a888a4813b266c53988b6813700143f24095800a227a048c449104902260a382dc80bf274c02f4087831219ca041c207030a07d2040c7cd08e101fe229848a80f706c40d184b680f3032400180cc80e70f545fb406f88aa1124227882a80d7229c61688a480bf2c144ec844713b900fe66388d8802b05140ee400f801e01b44a4400f86ae005401f800f000a2ed41a88974807f00fc4a4835700be00fe00a861900da00144a7800f007e01ac033403f800a00fa035c1c1000a0d4413681e500d601bc4c2825712e901be0028983130e118c037406b899216141a08974807f218c33c880e802b005430c806a802b018401f805f000a005449f406f87de0e6200ac015000a003c03781e709ca261c4c1854b06320842037c06f001e00144078151031a00142a5831900f20f2c4c48983012a19dc0c48985049e098c4c3406f86a2003c002835b00e613944ba85fd1306133418c806e80e70d441ad800f000a01cc40781c302a200142a5831900f2315c1e589890e56260c15c86771502261203cc5e507cd0186002894e807f00fc030806b86ae2522030c05f007f01ac30c801500da0d4401f81ef03f601b41a88619001e1864002894f0bca13ec002815b17da177c36c819312ea0e5c2c283e500f100fe0fd8619000a003c030803f00f3261c68b8982807f10640e885b10bca07ec0c285f509ae147c21a8005007e094c1ad86070e560ae403d89a900f2309440c407b800a070c4c18c1b03e2261203cc1fb030a00144d48c1b0eb226ac0a5810109fa030c63381ec80c307ec0c285f509ae00144a785e50a0e153401f825306b601cc0e185fd18ae1cac39686a90d92018419e4073800a25d2035c6190021018626486dd0b0a0bb42f8405f800a262a01fc0050f35005600288ea80230014431400f931a00160028011031a0dbc01f81df040a05ec0e08015063e018427b86e70dda1bbc37b80690572197435b81d9001e0dec08987fc807f017c00a8011063e00fc03084f70dce1bb437782b9127a1bcc30f81ef0296212c5f08940807f004418f818d000a0dbc0f9817700c21bfc01f81ee80c3005403c405f802a236202ac50d0171005600a8011099a0c7c0c6800500be13dc373807714aa1bb437782b90de6187c0f7814b10960d641ad836f0c46254402e805480bf0d641b780050022063400a85ed11e6) (ReplayFast.packedGroup 6 0x25407b812700060c540c6808b05d20a0452f8b5f16b600cc165869b0d2e18f45f88075000e015c67b8aaf055203b2005c0f30aca025429c819f0ad2029c29a859501d60e740b880130016092448c80ab01e6028c0468335023205cc05f86fb030102ae05580f2833f159429c809501e6097401282de82f705ec5c740ab8146067c09c80ab114d00ee051803a815702ac05b419f840e02c202dc0a3113a016c294889a82f3081c5604041808200140bc40f785ee0bb407b419b83360be41758b7c83372b641768ad2832f065c55082eb154d065e17c82f3153d019e03380f282eb03cc0518903111e05d406e40b7814623341d38105102502d605a80b6830f0ab415886108157028c25f88b1007e02aa09cc0a30271060e5f582da82e724a4002889c826b07bc457404b8052012a075c315062e244a02dc05b1251026e07589ca80a71fb403f880e8063026c010880e8013060c23e8477012a0024029817308f6009417181590062008407980a30ace084c09a861b049a1c7a0c1c47d08ee0254004805302e611ec01282e301e627cc50e82f314410486184836b0579002604a8008807309ec195400b83de33641d34009801605641dd815300120094079847b08fa0b8c09081350306167401c418393ce27b417989ea826b27dc51c82f31451048651989f505e6289a088c8bd05921fa207ac18701ea2a6207bcb3b13fe000a020c0f70082110c46540f780821fa2072c52d010e04a206fc09501c9030609088a280a3085c02840a580520302040c88f01ba090c46f405b8022225a028c5710269013618a803793160044453400d840e2bda001c0031692028c187825d168a155c01b818702ae029c07685c90b7e171c0308b471686013459f805114ae00cc006869b0d2e2fac5f880a11556048c237842707f20202006c5c71686013459f8a57006609ac2df8b4700420c3c578812f0412063400682b7155602840888d00801b008414080a5001a225a028c02100a2016a01bc0bb006e051202dc18315e100de18780a700062d142df8b47006e09541558b24806f0ac455582af05562cf4592837100b5000e18782f705d20d242ad8003030e00dc06f8b73014e097c2df8ba5173a1a0c33e82b10c8e1a64559828d000a08b206fc28b0289000e17b82e906920c3c0538003009203dc2e48b990152037c0978b0a80070d24187815701da1674053825f0ab60fe4001813e8327064c17b82e91459064e50382ed13fd061e07a8186832328c41788a0280071c043818bf117ce2ecc00182928317070427b875b01e504ae0958144830f2a5c1768a9a8307069410440c381861b2c5624181911601fc44b40b1962202c45844149812a0d1c0a482dc82ff05fc5ac82f3167905fe17d82ef172905f65c78b4f02f70bc45d340cd889210fc066817a82f305e44e58443105105e622a843f104d05de0bd8177087205e20bdc449087e270a0bcc0a3121201fc4e541778146241c03f89c682df025419640438296010a082c4c5007d02660028529115d01fe082816f06ba00140798315098a356429480990d6a13d43138519115622bc33b807e82df0094070416d862a14a2079c021037a0014079416b9aba229a080c087020105a61f884f082730044084400d827200320b3c221001904b6096800c80a301440064107820e00320aec22b00190566151800c82af0a8400640db81b600320a9c29f0019053e14c800c829b0a5c006414785360032069c0d300190516152800c819f033c00640d581aa003203ec07d0019036606c800c82832e2456b82fb166904c62bb81308277025416f40ed81da2cac59782ed165904e61ab800512520b2c0088c7a826b169c015401b8036337a03ec01b00f9030600d80c08253006c6644125803629f208bc01b0305041e00d818a81e3006c07841038036162a080c01b148103f600d85ea8057006c2a74027805603f417a802681fb2c4417d8af2805700ac56240f981ee280451782f1144503de07b815d140903de17482f7145503d607a8aa705e22a7a07ac2e905ee2a82079c095114103b60768b7905d22dca076c2f705e22dc2072c381065101b603680e517220bcc5d540e580da0be41758b9a80db2bb456e82ed15c901865a08b5d05da2d3a01fc20d073500a601480210f3500a60028752804b0d44006401b803600861ab800c8037006c014802500421e7400285f8801b227c006803f001e227c030800501c901864a4803f913e001449f84c509b61bac1cb801100da24f401f806080db00141a5893e801b01b44a4889f001a0044002893f10a22364355861512960d3c682400d80da227c002893f129205ac00640e58c2e24fa066c005118d02fe4698005111500ae0158abe81630bc457940af8aca2f7203fc44f1151018e03f806281571f940088814812320dc008886a808f05442668319008d0216126861080e302cc454406f8022003a031c06f1029011e60e8bc318a1010621f84550fcd00361a58041001a12ec27b85150dda2f345f68615012a011a030c6151295011e4a682d712b50106006809502ea004446d402b85ee2aea008c061002200140b34011800a01844ba84c50386018400884f7000a010403180470056144c37682b900e204040308063019901c627b8488808f0254030800503de03dc4a7402b88aa011c05580f302ca)))) (q (q (ReplayFast.packedGroup 6 0x7e0148611003e0af200cc003004205ba00bc0950042000c1968021014633b430d80030002001c00c81a9034e06b40d080170b1e34fc2b9811b028a061c09940178006008400c81a1034e0c3c014857f005600dc00b85f502ca039c1ea807c8057028c30d800500fe0e34446401980421234001830f0afe00ca00bc09500d20202001c003012a005c0128620802f009400b8003029202541e680010042001c01480a305be02242a085d30c3633b42c880190b1e023c1c5804d06d6041a00bc003012a0f340008021000e009431082df011215042e9858f004e005c015400981520022015cbd3036e0f4c672807a802f025401f84d9004d002e01f8096801302d40a2400381e6000407c800b0006051405480a7004a03b412e8021000e025401480a30c361754004824b002e00bc01581030f4216640248bb10182042c19a812f0cbe13c41fa801301e605dc65f8061156a0bdc55c40498cee05a40a181dc805734fc2c781ab0aee0a0200bc007004200040128003028a002407980f9001602a4024825d012a00a402a8125002e163c2bb82811186047c09580e4802f03cc00080f90016000c0a280a9012a00a4024802100aa0494051861b04ba08d40b8803f0c820f3c306805c801303cc005825d002e00240178054801302542ca8017007e002200bc0950b22165401f801680070084051861b0002009401080070052000c00fc14f01f9000e2ea805101e6002c07c825d012a1844001830b017a16a40a3803f09e2050c32f81eb03d21e8404b40038baa03cc00580f904ba0254014802b0aea15dc031801f0502165426c80031965018e1b5805581e6028c031403f89b213440b8402781e6028c1048026805f00a40798049022d005e07980950a8232cc69c80f88007067400140098312061404b40018012000404a8239002e03a4170400980ce00fc307860b012a142c13d824b000205640a9827d004202bc012800900da02241e78149060a105c02a8bd3005d01b60038095007e15c4000850b004a02bc004860b0112006201fc0950a16000401080070146009401e803517aa00fc04480190a820004012813a80b304540b680dc807f0084000809504f6092c0ac815304fa001c04a8025006a090416f80890a82163c5e9836b005d00d62f48610805f02540518205024e04f401f80b900fe0342000c095006a013c11c82730496001c162814b02b2054c13e80210afe00bc04a80290146186c0938001000a048401fc20515fa2c3c5498af9017201ca000c8a7012a049c051861b0baa00a403a80010cea0d6c042402f812a00d4027823904e6092c00382c5029605640a9827d0042063403688a7000303cc05180791162131401f805900022a745358b61005e2dba000c0f300f2131401f800080b32dd45518a7916d600be04f802f00b2190a000c0f300f2028c30d80290b7e022c00083091549022e07980790146186c014830916ed00062ce809f05261a443498c0b0c8e0314000802f047e298a03cc315114d01d6306860b057901b6051806d021101ce2ce8d3480db001401cc011098a087447540358042025401c803500cf0084051861a806b00d403f8005000e019c446815300520482033c273026100de0518036806b00844538065004200d407981c300ee33040f7848d10c5019605180210211004e0028012806b05640a9809504fa03cc033806d02c2027c2ce80650d221a4c34a8bf10c7a191c318803500ea29145738ad5005e044c60780c715c20fe41ff807315c501d6079806d02a605842ce815900ce027c04a827d033601d41768a4304d600bc089807880eb09bc0178113018e0fe41ff8401063601cc574403581e6054c0b0815900ce027c036809504fa032c01a808b03360be41758a75172e09ac089818f182201d4139805916cd022e079815900ce00d4036815302c2167404f809504fa022c1378b851742044c06383f907fe01cc18d408b806a027c04a827d01e60bcc5bd8b8d14e23044089824b00f303140028a8880cf065c0cc400b8326002a031c2050005017e002848f00af019c0ba4003816203dc57b82e90326000a026c0f30146081401340078ac602542bf8007061e0e0419680e7006704d407980ef00372edc37786c91abd004e03f888c801b090c07940078042001a005c1911449001e0798565012a14e40cf85690ac61544051857f19da002c125858d004a001c00980f700060ba4026800c802703cc009813716a5004e07980a300260c8c0ab80ed01b6034c1fc80f9005216742d587010e062fc45f380a100662ab402b847104ea050c00d865e80af004c07980a3081e01841f78040806702b402b401381e6028c239806302f9001e12580950a7215a4079810b000e004c02b80ad0d06191c16c8137006603b40ab80f5080201e412182da806704dc14580330289015e5d082f1171900ce056867b0d0a2fc431880a1027e0fec019812302f500ce55b82f11561004e085824b01e6025429c8569014e028c5a68b53002603b40a281670b3a03540678033197e2ab4091806101fe017a019c00500fe22ac079809507f60184091812f111a021c052401381e62d4c5ab810b014e02540ab80f50802004c00280790bbe060c322401396a6042c1258013011605c423f82db05b21a72009cb5305020aac2df8b54800f042c12580f3014e) (q (ReplayFast.packedGroup 5 0x12340a5801119420422008c0050146240c1ee88f68013001402b40038036002405d802500420054077801109ee000c0af402790de0b5c422401d81e6025403780770039008e44089b100ee22fa00dc00900360564012802101e602540518d5d004608241968043004d002e0518021012a35740188109000a0084012806b0015008e06c80951aba00140128021014600bc03580e1000a0dd401586af0d6a0e5c3138c570046233a017c0210026025419680d51aba0004025812f0b89006e0048029005e006c00981f701aa03c2017c0f30042028c00cc019021100b603280f3062a002e00580988057001404e402389ea338200fc031002f061407d81f70a5a0404099400b800a0c1c1ba86b5180e189c464841d0cee2312004c00d028a019400b8021000a004c04a832d01e60c5405180910016002200bc0130042025401480f30032005c0fb80f1008a013c0ae8c12801b00340108015007203ba00ec18b11ed001e01080a3000e2114650887e801b0084079801d001a00540a88862802b0084453400d81e6028c002807f002a05540064015800a005404a8021000a05ac03f81350016223200ac021002900760a5802101e600740ad88a700fe03cc0a5801d02b6028c010861b021222341c68018803b123409a401b8042005a00cc0050fca0c5408240178146186c1b58017091a004c45388eb02960d6c05180d70211005e1ad80a301e600ec00b807f00b1005e01d8057114d005641c80a300fe0036048883480170254006814b000203cc0518109020a02cc0b187e511522254005808f007e19dc62080cd0e8e0d6c02e400d814619fc26880710211002604a817101e6028c0498090800f20e4008887e8007000c0e180c88007038c4474001801a000c0108007012a028c30d8ced004a00f4000803517aa1ae408e82dd011209040a485410a8e008c278858f0eb213641e78c3d07ee04b41b58206800300340a480a30042186c2db8001012a0034012803d19da000c0038bfd001209fc2b8858f0afe169433b8015028a0ac40168021014600940008003000e15fc006861b17ea16dc04a803d19da00242d285710b1e19dc00a814505620254051832d0c4202240418758802b02540518025007a33b4278830f01e6005406c82750816005c0208139028202dc00d8110802f028c103805f008202dc0bc801d162d003604a80070042000c051861b001a0cac13b801706d6007a00bc0070146008430d80290611003600180190042005c051820701e6000406181a1035a025430d8ced061e001c014857f06260c241958277003e2f5402982c9114e00340f784770bea05940048c8b1a7d) (ReplayFast.packedGroup 3 0x240a6802901be229c0058129050900361548bbe800f000c0a9802500420254003832d001a03cc04a80a306d6017401a861104ba12a404b400d8006054c00380950042000419680050556002612c82831129001e0018157004200a407980a3001a005c00c4005804204e40028025004203cc04a8015000e003c00e80270045001e0108003002a00140a98025000203cc0048007009a19fc18784b909a2006c42281510021006e00480a3040a0014079801b09ee062c28a822f10ed001e01080a3002a08140028025000203cc0a580110036062c003401b800a21fc0238069021e203c2db809a802b009401080a30012))) (q (ReplayFast.packedGroup 2 0xa2c45380e101de003c13c8338801f03cc166817f1166065441b400b800a0084003802500d6000c0a98001012a0a9c004800b065a0c3c13381af034e0944246805a80170004012800302a600141538009055a055c04a802901e6021c16e800b002e00c408681a90185002e00080210006054c0028007054e) (q (ReplayFast.packedGroup 1 0x1ac0058037001e002400682dd062a0c82007c007001e00840128003000a00dc0358157005200b400f400f861e002c0028021000e0094035800302a6) (ReplayFast.packedGroup 0 0xa00844538013000a000c0a98025004200040798095000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19833 : (runProg 6 (evenMask 217) (s19833,get4 s19833 0) p19833).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h16 h22 h27 h30 h56 h60 h64 h78 h87 h88 h91 h94 h120 h124 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u125 := (R u128 (R u126 (R u94 Z3188 94) 126) 128)
  have u122 := (R u128 (R u126 (R u94 Z3197 94) 126) 128)
  have u118 := (R u128 (R u126 (R u94 Z3199 94) 126) 128)
  have u110 := (R u128 (R u126 (R u94 Z3200 94) 126) 128)
  have good : Claims4 f s19833 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4826 u27 27) u91 91),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z821,Z6310,Z821,Z821⟩,Z1962,(R Z3232 u64 64)⟩,⟨⟨Z175,Z5020,Z175,Z175⟩,⟨(R Z1036 u88 88),Z6869,(R Z1036 u88 88),(R Z1036 u88 88)⟩,Z2175,Z3493⟩,⟨⟨(R u87 Z340 87),Z5271,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u94 Z1338 94),(R (R Z7338 u16 16) u88 88),(R u94 Z1338 94),(R u94 Z1338 94)⟩,(R u45 (R u43 Z2393 43) 45),Z3810⟩,⟨⟨(R u43 Z530 43),(R (R Z5662 u27 27) u91 91),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u128 (R u94 Z1664 94) 128),(R Z7647 u88 88),(R u128 (R u94 Z1664 94) 128),(R u128 (R u94 Z1664 94) 128)⟩,(R u60 (R u56 Z2633 56) 60),(R Z4341 u22 22)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4858,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z905 u22 22),(R (R Z6486 u88 88) u122 122),(R Z905 u22 22),(R Z905 u22 22)⟩,Z2021,Z3319⟩,⟨⟨(R u1 Z206 1),(R (R (R Z5115 u27 27) u78 78) u91 91),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u94 Z1129 94),(R Z6990 u122 122),(R u94 Z1129 94),(R u94 Z1129 94)⟩,(R u43 Z2224 43),Z3555⟩,⟨⟨Z381,Z5364,Z381,Z381⟩,⟨(R u60 Z1433 60),(R (R Z7392 u16 16) u118 118),(R u60 Z1433 60),(R u60 Z1433 60)⟩,(R u49 Z2490 49),Z3866⟩,⟨⟨Z594,(R (R Z5692 u27 27) u91 91),Z594,Z594⟩,⟨Z1775,(R Z7752 u122 122),Z1775,Z1775⟩,(R u49 Z2694 49),(R (R Z4479 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4925 u27 27) u91 91),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z958 u23 23) u27 27),Z6742,(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,Z2058,Z3372⟩,⟨⟨Z258,(R Z5157 u78 78),Z258,Z258⟩,⟨(R (R u87 Z1198 87) u88 88),(R Z7182 u16 16),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,(R u43 Z2246 43),Z3641⟩,⟨⟨(R u1 Z414 1),(R (R (R Z5445 u22 22) u27 27) u91 91),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1492,Z7438,Z1492,Z1492⟩,(R u113 Z2512 113),(R Z4052 u78 78)⟩,⟨⟨(R u45 Z622 45),Z5755,(R u45 Z622 45),(R u45 Z622 45)⟩,Z1850,(R u56 Z2847 56),Z4556⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4991 u27 27) u91 91),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1001,(R Z6794 u88 88),Z1001,Z1001⟩,Z2084,Z3437⟩,⟨⟨(R Z297 u78 78),Z5238,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1304 u91 91),Z7250,(R Z1304 u91 91),(R Z1304 u91 91)⟩,(R u45 Z2307 45),Z3715⟩,⟨⟨Z485,Z5601,Z485,Z485⟩,⟨Z1582,(R Z7502 u88 88),Z1582,Z1582⟩,(R u49 Z2532 49),(R (R Z4206 u27 27) u91 91)⟩,⟨⟨(R Z746 u16 16),Z5978,(R Z746 u16 16),(R Z746 u16 16)⟩,Z1884,(R Z2971 u62 62),(R Z4751 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4831,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z829 u78 78),Z6350,(R Z829 u78 78),(R Z829 u78 78)⟩,Z1973,Z3237⟩,⟨⟨Z181,Z5041,Z181,Z181⟩,⟨(R Z1041 u88 88),(R Z6885 u16 16),(R Z1041 u88 88),(R Z1041 u88 88)⟩,(R (R Z2202 u110 110) u122 122),Z3500⟩,⟨⟨(R u87 Z346 87),Z5293,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u94 Z1345 94),(R Z7343 u16 16),(R u94 Z1345 94),(R u94 Z1345 94)⟩,(R u109 (R u107 Z2419 107) 109),Z3826⟩,⟨⟨(R u107 Z551 107),(R (R Z5666 u27 27) u91 91),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z7676 u88 88) u122 122),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u60 Z2648 60),(R Z4368 u22 22)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4863,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z920,(R Z6518 u118 118),Z920,Z920⟩,Z2038,Z3323⟩,⟨⟨(R u65 Z225 65),(R (R (R Z5129 u27 27) u78 78) u91 91),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1186 87),(R (R Z7056 u16 16) u88 88),(R u87 Z1186 87),(R u87 Z1186 87)⟩,(R u107 Z2229 107),Z3591⟩,⟨⟨Z388,Z5377,Z388,Z388⟩,⟨(R Z1460 u91 91),Z7406,(R Z1460 u91 91),(R Z1460 u91 91)⟩,(R u49 Z2495 49),Z3881⟩,⟨⟨Z605,Z5708,Z605,Z605⟩,⟨Z1781,(R Z7759 u118 118),Z1781,Z1781⟩,(R u113 Z2726 113),(R (R Z4489 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4936,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z986 u91 91),(R Z6762 u122 122),(R Z986 u91 91),(R Z986 u91 91)⟩,(R u56 Z2063 56),Z3385⟩,⟨⟨(R Z271 u22 22),(R Z5171 u78 78),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R u56 Z1221 56),Z7192,(R u56 Z1221 56),(R u56 Z1221 56)⟩,(R u60 (R u43 Z2250 43) 60),Z3665⟩,⟨⟨(R u65 Z449 65),(R (R (R Z5449 u22 22) u27 27) u91 91),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1518 u125 125),(R Z7442 u122 122),(R Z1518 u125 125),(R Z1518 u125 125)⟩,(R u113 Z2516 113),(R (R Z4075 u27 27) u91 91)⟩,⟨⟨(R u109 Z659 109),Z5767,(R u109 Z659 109),(R u109 Z659 109)⟩,Z1861,(R u56 Z2856 56),Z4604⟩⟩,⟨⟨⟨Z139,(R (R Z4996 u27 27) u91 91),Z139,Z139⟩,⟨Z1005,Z6812,Z1005,Z1005⟩,Z2093,Z3454⟩,⟨⟨Z307,(R (R Z5247 u27 27) u91 91),Z307,Z307⟩,⟨Z1309,(R Z7276 u122 122),Z1309,Z1309⟩,(R u45 Z2312 45),Z3756⟩,⟨⟨Z500,Z5610,Z500,Z500⟩,⟨(R u87 Z1612 87),Z7526,(R u87 Z1612 87),(R u87 Z1612 87)⟩,Z2575,(R (R Z4265 u27 27) u91 91)⟩,⟨⟨Z753,Z6050,Z753,Z753⟩,Z1890,(R u107 Z3037 107),(R Z4763 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4840 u27 27) u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z6422,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R Z1991 u110 110),(R Z3263 u125 125)⟩,⟨⟨Z187,(R Z5067 u78 78),Z187,Z187⟩,⟨(R (R Z1064 u22 22) u23 23),(R (R Z6920 u16 16) u88 88),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,(R u43 Z2212 43),Z3521⟩,⟨⟨Z359,(R (R Z5352 u27 27) u91 91),Z359,Z359⟩,⟨Z1424,(R (R Z7360 u16 16) u122 122),Z1424,Z1424⟩,(R Z2456 u64 64),Z3854⟩,⟨⟨(R Z586 u16 16),(R (R Z5674 u27 27) u91 91),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1742,(R Z7693 u118 118),Z1742,Z1742⟩,(R (R Z2676 u120 120) u124 124),Z4466⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4882,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z926,(R Z6564 u122 122),Z926,Z926⟩,Z2046,Z3328⟩,⟨⟨(R u65 Z232 65),(R (R (R Z5133 u27 27) u78 78) u91 91),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1190 87),Z7118,(R u87 Z1190 87),(R u87 Z1190 87)⟩,(R u107 Z2238 107),Z3615⟩,⟨⟨Z397,Z5391,Z397,Z397⟩,⟨(R (R Z1464 u91 91) u124 124),(R Z7423 u88 88),(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,(R u49 Z2500 49),Z3885⟩,⟨⟨Z609,Z5716,Z609,Z609⟩,(R u43 Z1792 43),(R u56 Z2795 56),(R (R Z4494 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4954 u22 22) u27 27) u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z992,(R Z6773 u16 16),Z992,Z992⟩,Z2067,Z3413⟩,⟨⟨Z277,(R (R Z5196 u27 27) u91 91),Z277,Z277⟩,⟨(R Z1275 u27 27),(R Z7225 u122 122),(R Z1275 u27 27),(R Z1275 u27 27)⟩,(R u107 Z2270 107),Z3680⟩,⟨⟨Z471,(R (R Z5589 u27 27) u91 91),Z471,Z471⟩,⟨(R u126 (R u94 Z1554 94) 126),Z7448,(R u126 (R u94 Z1554 94) 126),(R u126 (R u94 Z1554 94) 126)⟩,Z2522,(R (R Z4132 u22 22) u78 78)⟩,⟨⟨(R Z665 u78 78),Z5778,(R Z665 u78 78),(R Z665 u78 78)⟩,Z1869,(R u49 Z2902 49),Z4692⟩⟩,⟨⟨⟨Z159,Z5003,Z159,Z159⟩,⟨Z1017,Z6829,Z1017,Z1017⟩,(R Z2100 u120 120),Z3462⟩,⟨⟨Z328,(R (R Z5252 u27 27) u91 91),Z328,Z328⟩,⟨Z1316,(R Z7296 u16 16),Z1316,Z1316⟩,(R (R (R u109 Z2328 109) u110 110) u125 125),Z3761⟩,⟨⟨(R Z508 u78 78),Z5631,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1630,Z7578,Z1630,Z1630⟩,(R u113 Z2602 113),Z4286⟩,⟨⟨Z774,Z6182,Z774,Z774⟩,(R u109 Z1924 109),(R (R u60 Z3073 60) u64 64),Z4774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4849,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z6438,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z1996,(R u128 (R u126 Z3306 126) 128)⟩,⟨⟨Z192,(R Z5079 u78 78),Z192,Z192⟩,⟨(R u87 Z1072 87),Z6936,(R u87 Z1072 87),(R u87 Z1072 87)⟩,(R u43 Z2217 43),Z3546⟩,⟨⟨Z372,(R (R Z5356 u27 27) u91 91),Z372,Z372⟩,⟨(R u60 Z1429 60),(R Z7383 u16 16),(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R (R Z2460 u16 16) u64 64),Z3861⟩,⟨⟨(R Z590 u16 16),(R (R Z5682 u27 27) u91 91),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1768,(R Z7721 u122 122),Z1768,Z1768⟩,Z2681,(R (R Z4472 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4911 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z933,(R (R Z6694 u118 118) u122 122),Z933,Z933⟩,(R u56 Z2052 56),Z3351⟩,⟨⟨Z244,(R Z5142 u78 78),Z244,Z244⟩,⟨(R u87 Z1194 87),(R Z7161 u122 122),(R u87 Z1194 87),(R u87 Z1194 87)⟩,Z2242,Z3620⟩,⟨⟨(R Z403 u88 88),(R Z5437 u22 22),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R Z1487 u30 30),(R (R Z7432 u88 88) u122 122),(R Z1487 u30 30),(R Z1487 u30 30)⟩,(R u113 Z2508 113),Z4010⟩,⟨⟨Z615,Z5725,Z615,Z615⟩,Z1833,(R Z2834 u120 120),Z4522⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4983,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z996,Z6783,Z996,Z996⟩,Z2077,Z3432⟩,⟨⟨Z289,(R (R (R Z5210 u22 22) u27 27) u91 91),Z289,Z289⟩,⟨Z1287,(R (R Z7236 u88 88) u122 122),Z1287,Z1287⟩,(R u107 Z2277 107),Z3707⟩,⟨⟨Z477,(R (R Z5593 u27 27) u91 91),Z477,Z477⟩,⟨(R u126 (R u94 Z1563 94) 126),(R Z7466 u122 122),(R u126 (R u94 Z1563 94) 126),(R u126 (R u94 Z1563 94) 126)⟩,(R u49 Z2528 49),(R Z4166 u78 78)⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z5797,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,Z1877,(R u60 Z2950 60),(R (R Z4739 u27 27) u91 91)⟩⟩,⟨⟨⟨Z166,Z5013,Z166,Z166⟩,⟨Z1025,(R Z6844 u118 118),Z1025,Z1025⟩,(R u109 (R u107 Z2139 107) 109),Z3467⟩,⟨⟨Z333,Z5259,Z333,Z333⟩,⟨Z1323,(R Z7322 u16 16),Z1323,Z1323⟩,(R u45 Z2334 45),Z3765⟩,⟨⟨(R u43 Z516 43),(R (R Z5655 u27 27) u91 91),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z7595 u122 122),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R u113 Z2613 113),(R Z4320 u22 22)⟩,⟨⟨Z809,(R Z6242 u16 16),Z809,Z809⟩,Z1943,(R (R u60 Z3078 60) u64 64),Z4788⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4827,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z824 u78 78),Z6312,(R Z824 u78 78),(R Z824 u78 78)⟩,Z1964,(R Z3234 u64 64)⟩,⟨⟨Z176,Z5021,Z176,Z176⟩,⟨(R Z1037 u88 88),(R Z6870 u118 118),(R Z1037 u88 88),(R Z1037 u88 88)⟩,Z2176,Z3495⟩,⟨⟨Z341,Z5272,Z341,Z341⟩,⟨(R u94 Z1339 94),(R (R (R Z7339 u16 16) u88 88) u118 118),(R u94 Z1339 94),(R u94 Z1339 94)⟩,(R u45 (R u43 Z2394 43) 45),Z3813⟩,⟨⟨(R u107 Z542 107),(R (R Z5663 u27 27) u91 91),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u128 (R u94 Z1667 94) 128),(R (R Z7648 u88 88) u118 118),(R u128 (R u94 Z1667 94) 128),(R u128 (R u94 Z1667 94) 128)⟩,(R u60 (R u56 Z2639 56) 60),(R Z4343 u22 22)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4859,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z906 u22 22),Z6494,(R Z906 u22 22),(R Z906 u22 22)⟩,Z2022,Z3320⟩,⟨⟨(R u1 Z207 1),(R Z5117 u78 78),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u94 Z1138 94),(R Z6997 u118 118),(R u94 Z1138 94),(R u94 Z1138 94)⟩,(R u43 Z2225 43),Z3557⟩,⟨⟨Z383,Z5366,Z383,Z383⟩,⟨(R Z1434 u27 27),(R Z7399 u88 88),(R Z1434 u27 27),(R Z1434 u27 27)⟩,(R u49 Z2491 49),Z3868⟩,⟨⟨Z596,(R (R Z5693 u27 27) u91 91),Z596,Z596⟩,⟨Z1778,Z7754,Z1778,Z1778⟩,(R u49 Z2700 49),(R (R Z4480 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4926,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z959 u23 23),Z6753,(R Z959 u23 23),(R Z959 u23 23)⟩,(R u56 Z2059 56),Z3373⟩,⟨⟨Z262,(R Z5158 u78 78),Z262,Z262⟩,⟨(R (R u87 Z1199 87) u88 88),(R Z7183 u16 16),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,(R u43 Z2247 43),Z3653⟩,⟨⟨(R u65 Z437 65),(R (R (R Z5446 u22 22) u27 27) u91 91),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u94 Z1493 94),Z7439,(R u94 Z1493 94),(R u94 Z1493 94)⟩,(R u113 Z2513 113),Z4069⟩,⟨⟨(R u45 Z628 45),Z5761,(R u45 Z628 45),(R u45 Z628 45)⟩,Z1853,(R u56 Z2850 56),Z4562⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4992 u27 27) u91 91),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1002,Z6796,Z1002,Z1002⟩,Z2086,Z3439⟩,⟨⟨(R Z299 u78 78),Z5239,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1305,Z7251,Z1305,Z1305⟩,(R u45 Z2309 45),Z3719⟩,⟨⟨Z488,Z5607,Z488,Z488⟩,⟨Z1588,(R Z7507 u88 88),Z1588,Z1588⟩,(R u113 Z2551 113),(R (R Z4208 u27 27) u91 91)⟩,⟨⟨(R Z747 u16 16),Z6006,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1885,Z2999,(R Z4752 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4837,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z6402 u88 88),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1976,(R u128 Z3242 128)⟩,⟨⟨Z184,(R Z5057 u78 78),Z184,Z184⟩,⟨Z1042,Z6906,Z1042,Z1042⟩,(R Z2203 u110 110),Z3501⟩,⟨⟨Z353,Z5297,Z353,Z353⟩,⟨Z1347,(R (R Z7351 u16 16) u122 122),Z1347,Z1347⟩,(R u109 (R u107 Z2420 107) 109),Z3829⟩,⟨⟨(R u107 Z556 107),(R (R Z5667 u27 27) u91 91),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z7689,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2664,(R (R Z4421 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4868,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z921,(R Z6526 u122 122),Z921,Z921⟩,Z2041,Z3325⟩,⟨⟨(R u65 Z226 65),(R (R (R Z5130 u27 27) u78 78) u91 91),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1187 87),Z7071,(R u87 Z1187 87),(R u87 Z1187 87)⟩,(R u107 Z2230 107),Z3606⟩,⟨⟨Z390,Z5382,Z390,Z390⟩,⟨(R (R Z1461 u91 91) u124 124),Z7412,(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,(R u49 Z2496 49),Z3882⟩,⟨⟨Z606,Z5709,Z606,Z606⟩,⟨Z1782,(R (R Z7764 u118 118) u122 122),Z1782,Z1782⟩,(R (R Z2759 u22 22) u62 62),(R (R Z4490 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4940 u27 27) u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z989,(R (R Z6767 u16 16) u88 88),Z989,Z989⟩,Z2064,Z3395⟩,⟨⟨(R Z272 u22 22),(R Z5173 u78 78),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R (R Z1222 u22 22) u23 23),(R Z7200 u122 122),(R (R Z1222 u22 22) u23 23),(R (R Z1222 u22 22) u23 23)⟩,(R u43 Z2251 43),Z3672⟩,⟨⟨Z459,(R (R (R Z5453 u22 22) u27 27) u91 91),Z459,Z459⟩,⟨(R u126 (R u94 Z1549 94) 126),Z7445,(R u126 (R u94 Z1549 94) 126),(R u126 (R u94 Z1549 94) 126)⟩,(R u113 Z2517 113),(R (R Z4076 u27 27) u91 91)⟩,⟨⟨(R u109 Z660 109),Z5769,(R u109 Z660 109),(R u109 Z660 109)⟩,Z1862,(R u56 Z2859 56),Z4620⟩⟩,⟨⟨⟨Z141,(R (R Z4997 u27 27) u91 91),Z141,Z141⟩,⟨Z1006,(R Z6819 u88 88),Z1006,Z1006⟩,(R Z2096 u120 120),Z3456⟩,⟨⟨Z309,(R (R Z5248 u27 27) u91 91),Z309,Z309⟩,⟨Z1310,(R Z7281 u122 122),Z1310,Z1310⟩,(R u109 Z2322 109),Z3758⟩,⟨⟨Z501,Z5612,Z501,Z501⟩,⟨(R u87 Z1618 87),(R Z7527 u118 118),(R u87 Z1618 87),(R u87 Z1618 87)⟩,(R u49 Z2576 49),(R (R Z4267 u27 27) u91 91)⟩,⟨⟨Z762,Z6058,Z762,Z762⟩,(R u45 Z1892 45),(R u107 Z3042 107),Z4771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4843 u27 27) u91 91),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z6426,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R (R Z1993 u110 110) u118 118),(R u128 (R u126 Z3293 126) 128)⟩,⟨⟨Z188,(R Z5068 u78 78),Z188,Z188⟩,⟨(R (R Z1065 u22 22) u23 23),(R Z6922 u16 16),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,(R u43 Z2213 43),Z3524⟩,⟨⟨Z365,(R (R Z5353 u27 27) u91 91),Z365,Z365⟩,⟨Z1425,(R Z7370 u16 16),Z1425,Z1425⟩,(R Z2457 u16 16),Z3858⟩,⟨⟨(R Z587 u16 16),(R (R Z5675 u27 27) u91 91),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1754,(R Z7695 u122 122),Z1754,Z1754⟩,(R Z2678 u124 124),Z4468⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4888,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z930,(R Z6646 u122 122),Z930,Z930⟩,Z2048,Z3335⟩,⟨⟨(R u65 Z233 65),(R (R (R Z5137 u27 27) u78 78) u91 91),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1191 87),(R Z7126 u122 122),(R u87 Z1191 87),(R u87 Z1191 87)⟩,(R u107 Z2239 107),Z3616⟩,⟨⟨(R Z400 u88 88),Z5397,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1465 u124 124),(R Z7424 u88 88),(R Z1465 u124 124),(R Z1465 u124 124)⟩,(R u49 Z2505 49),Z3886⟩,⟨⟨Z612,Z5717,Z612,Z612⟩,(R u107 Z1815 107),(R u87 Z2828 87),(R (R Z4496 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4979 u27 27) u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z993,Z6779,Z993,Z993⟩,(R u56 Z2068 56),Z3415⟩,⟨⟨Z283,Z5198,Z283,Z283⟩,⟨(R Z1276 u27 27),(R Z7227 u88 88),(R Z1276 u27 27),(R Z1276 u27 27)⟩,(R u107 Z2272 107),Z3682⟩,⟨⟨Z472,(R (R Z5590 u27 27) u91 91),Z472,Z472⟩,⟨(R u94 Z1556 94),(R Z7449 u118 118),(R u94 Z1556 94),(R u94 Z1556 94)⟩,(R u49 Z2524 49),(R (R (R Z4142 u27 27) u78 78) u91 91)⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z5789,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,Z1873,(R u113 Z2934 113),Z4734⟩⟩,⟨⟨⟨Z160,Z5005,Z160,Z160⟩,⟨Z1019,Z6833,Z1019,Z1019⟩,(R Z2101 u120 120),Z3463⟩,⟨⟨(R u87 Z329 87),(R (R Z5253 u27 27) u91 91),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1317,(R Z7297 u16 16),Z1317,Z1317⟩,(R u45 Z2330 45),Z3762⟩,⟨⟨(R Z510 u78 78),Z5637,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R Z1647 u30 30) u64 64),(R Z7586 u122 122),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,(R u113 Z2603 113),Z4290⟩,⟨⟨Z775,(R Z6186 u88 88),Z775,Z775⟩,(R u109 Z1925 109),(R (R u60 Z3074 60) u64 64),Z4775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4850,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z883,(R Z6442 u122 122),Z883,Z883⟩,Z2017,(R u128 (R (R Z3315 u120 120) u124 124) 128)⟩,⟨⟨Z193,(R Z5082 u78 78),Z193,Z193⟩,⟨Z1078,(R Z6944 u122 122),Z1078,Z1078⟩,(R u43 Z2221 43),Z3547⟩,⟨⟨(R Z377 u16 16),(R (R Z5357 u27 27) u91 91),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1430,(R (R Z7386 u16 16) u122 122),Z1430,Z1430⟩,(R u128 Z2478 128),Z3862⟩,⟨⟨(R Z591 u16 16),(R (R Z5686 u27 27) u91 91),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1770,(R (R Z7728 u118 118) u122 122),Z1770,Z1770⟩,(R u49 Z2682 49),(R (R Z4474 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4913 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z934,(R Z6715 u16 16),Z934,Z934⟩,Z2054,Z3352⟩,⟨⟨Z247,(R Z5151 u78 78),Z247,Z247⟩,⟨(R (R u87 Z1195 87) u88 88),(R Z7173 u16 16),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,(R u43 Z2243 43),Z3632⟩,⟨⟨(R Z404 u88 88),(R Z5438 u22 22),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R Z1488 u30 30),Z7434,(R Z1488 u30 30),(R Z1488 u30 30)⟩,(R u113 Z2509 113),Z4016⟩,⟨⟨Z616,Z5742,Z616,Z616⟩,Z1837,(R u56 Z2841 56),Z4524⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4984,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z998,Z6787,Z998,Z998⟩,Z2079,Z3433⟩,⟨⟨Z292,(R (R Z5235 u27 27) u91 91),Z292,Z292⟩,⟨Z1299,Z7238,Z1299,Z1299⟩,(R u45 Z2299 45),Z3708⟩,⟨⟨Z478,(R (R Z5597 u27 27) u91 91),Z478,Z478⟩,⟨Z1572,(R Z7472 u122 122),Z1572,Z1572⟩,(R u49 Z2529 49),(R Z4168 u78 78)⟩,⟨⟨(R Z696 u30 30),Z5806,(R Z696 u30 30),(R Z696 u30 30)⟩,Z1879,(R u60 Z2960 60),Z4740⟩⟩,⟨⟨⟨Z167,Z5014,Z167,Z167⟩,⟨Z1030,(R Z6846 u122 122),Z1030,Z1030⟩,(R u109 (R u107 Z2140 107) 109),Z3488⟩,⟨⟨(R u87 Z334 87),Z5260,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1327,(R (R Z7332 u16 16) u88 88),Z1327,Z1327⟩,(R u45 Z2336 45),Z3769⟩,⟨⟨(R u43 Z519 43),(R (R Z5656 u27 27) u91 91),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z7633 u88 88),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,(R u113 Z2614 113),(R (R (R Z4321 u22 22) u27 27) u91 91)⟩,⟨⟨Z810,Z6298,Z810,Z810⟩,Z1955,(R u45 Z3119 45),Z4798⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4829,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z826 u78 78),(R Z6342 u122 122),(R Z826 u78 78),(R Z826 u78 78)⟩,Z1965,(R Z3235 u64 64)⟩,⟨⟨Z178,Z5022,Z178,Z178⟩,⟨(R Z1038 u88 88),Z6871,(R Z1038 u88 88),(R Z1038 u88 88)⟩,Z2177,Z3496⟩,⟨⟨(R u87 Z343 87),Z5284,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1341,(R (R Z7340 u16 16) u88 88),Z1341,Z1341⟩,(R u45 (R u43 Z2395 43) 45),Z3817⟩,⟨⟨(R u107 Z545 107),(R (R Z5664 u27 27) u91 91),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z7650 u88 88) u122 122),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u60 (R u56 Z2645 56) 60),(R Z4350 u22 22)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4860,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z907,Z6496,Z907,Z907⟩,Z2028,Z3321⟩,⟨⟨(R u1 Z213 1),(R (R (R Z5127 u27 27) u78 78) u91 91),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1144 u88 88) u118 118),Z6998,(R (R Z1144 u88 88) u118 118),(R (R Z1144 u88 88) u118 118)⟩,(R u107 Z2226 107),Z3582⟩,⟨⟨Z384,Z5368,Z384,Z384⟩,⟨Z1453,Z7400,Z1453,Z1453⟩,(R u49 Z2492 49),Z3875⟩,⟨⟨Z602,(R (R Z5697 u27 27) u91 91),Z602,Z602⟩,⟨Z1779,(R Z7755 u118 118),Z1779,Z1779⟩,(R u113 Z2719 113),(R (R Z4484 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4927,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z960 u27 27),Z6754,(R Z960 u27 27),(R Z960 u27 27)⟩,Z2060,Z3375⟩,⟨⟨(R Z268 u22 22),(R Z5164 u78 78),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1218,(R (R Z7186 u16 16) u122 122),Z1218,Z1218⟩,(R u60 (R u43 Z2248 43) 60),Z3654⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5447 u22 22) u27 27) u91 91),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u94 Z1497 94),(R Z7440 u118 118),(R u94 Z1497 94),(R u94 Z1497 94)⟩,(R u113 Z2514 113),Z4071⟩,⟨⟨(R u45 Z634 45),Z5762,(R u45 Z634 45),(R u45 Z634 45)⟩,Z1856,(R u56 Z2852 56),Z4592⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4993 u27 27) u91 91),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1003,Z6800,Z1003,Z1003⟩,Z2088,Z3451⟩,⟨⟨Z300,Z5240,Z300,Z300⟩,⟨(R Z1306 u91 91),(R Z7253 u118 118),(R Z1306 u91 91),(R Z1306 u91 91)⟩,(R u45 Z2310 45),Z3733⟩,⟨⟨Z489,Z5608,Z489,Z489⟩,⟨(R (R Z1593 u23 23) u27 27),Z7512,(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,(R u113 Z2552 113),Z4232⟩,⟨⟨(R Z748 u16 16),Z6008,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1887,(R u60 (R u43 Z3005 43) 60),(R (R (R Z4756 u27 27) u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4838 u27 27) u91 91),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z6406,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1982,(R u128 Z3244 128)⟩,⟨⟨Z185,(R (R (R Z5061 u27 27) u78 78) u91 91),Z185,Z185⟩,⟨Z1062,Z6907,Z1062,Z1062⟩,(R (R Z2204 u110 110) u122 122),Z3517⟩,⟨⟨Z354,(R (R (R Z5315 u22 22) u27 27) u91 91),Z354,Z354⟩,⟨(R u94 Z1350 94),(R Z7357 u16 16),(R u94 Z1350 94),(R u94 Z1350 94)⟩,(R u109 (R u107 Z2421 107) 109),Z3830⟩,⟨⟨Z565,(R (R Z5671 u27 27) u91 91),Z565,Z565⟩,⟨(R u113 (R u65 Z1723 65) 113),Z7690,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2670,(R (R Z4423 u27 27) u91 91)⟩⟩,⟨⟨⟨Z35,Z4871,Z35,Z35⟩,⟨Z923,(R Z6528 u122 122),Z923,Z923⟩,Z2043,Z3326⟩,⟨⟨(R u65 Z227 65),(R (R (R Z5131 u27 27) u78 78) u91 91),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1188 87),Z7072,(R u87 Z1188 87),(R u87 Z1188 87)⟩,(R u107 Z2234 107),Z3613⟩,⟨⟨Z392,Z5383,Z392,Z392⟩,⟨(R (R Z1462 u91 91) u124 124),Z7413,(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,(R u49 Z2497 49),Z3883⟩,⟨⟨Z607,Z5710,Z607,Z607⟩,⟨Z1784,Z7818,Z1784,Z1784⟩,Z2787,(R (R Z4491 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4946,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z990,(R Z6769 u16 16),Z990,Z990⟩,(R u56 Z2065 56),Z3399⟩,⟨⟨(R Z273 u22 22),(R Z5178 u78 78),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1254,Z7216,Z1254,Z1254⟩,(R u60 (R u43 Z2252 43) 60),Z3675⟩,⟨⟨Z460,(R (R Z5587 u27 27) u91 91),Z460,Z460⟩,⟨(R u94 Z1550 94),Z7446,(R u94 Z1550 94),(R u94 Z1550 94)⟩,(R u113 Z2518 113),Z4120⟩,⟨⟨(R u109 Z663 109),Z5773,(R u109 Z663 109),(R u109 Z663 109)⟩,Z1863,(R (R u56 Z2865 56) u64 64),Z4656⟩⟩,⟨⟨⟨Z146,(R (R Z5001 u27 27) u91 91),Z146,Z146⟩,⟨Z1007,(R Z6823 u88 88),Z1007,Z1007⟩,(R Z2098 u120 120),Z3458⟩,⟨⟨Z318,(R (R Z5249 u27 27) u91 91),Z318,Z318⟩,⟨Z1311,(R (R Z7288 u118 118) u122 122),Z1311,Z1311⟩,(R u109 Z2324 109),Z3759⟩,⟨⟨(R Z506 u78 78),Z5616,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1621 u91 91),(R Z7529 u122 122),(R Z1621 u91 91),(R Z1621 u91 91)⟩,(R u49 Z2579 49),Z4270⟩,⟨⟨Z772,(R Z6094 u122 122),Z772,Z772⟩,Z1913,(R (R Z3047 u91 91) u124 124),(R (R Z4772 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4844 u27 27) u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z6430,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R (R Z1994 u110 110) u118 118),(R u128 (R u126 Z3294 126) 128)⟩,⟨⟨Z189,(R (R (R Z5076 u27 27) u78 78) u91 91),Z189,Z189⟩,⟨(R Z1067 u22 22),(R Z6925 u16 16),(R Z1067 u22 22),(R Z1067 u22 22)⟩,(R u43 Z2214 43),Z3525⟩,⟨⟨Z366,(R (R Z5354 u27 27) u91 91),Z366,Z366⟩,⟨(R u60 Z1426 60),(R Z7372 u16 16),(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R (R Z2458 u16 16) u64 64),Z3859⟩,⟨⟨(R Z588 u16 16),(R (R Z5679 u27 27) u91 91),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1755,(R Z7710 u122 122),Z1755,Z1755⟩,(R (R Z2679 u120 120) u124 124),(R (R Z4469 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4904 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z931,Z6677,Z931,Z931⟩,Z2049,Z3337⟩,⟨⟨(R u65 Z237 65),(R Z5138 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1192 87),Z7131,(R u87 Z1192 87),(R u87 Z1192 87)⟩,(R u107 Z2240 107),Z3618⟩,⟨⟨Z401,Z5407,Z401,Z401⟩,⟨Z1466,(R Z7428 u88 88),Z1466,Z1466⟩,(R u113 Z2506 113),Z3976⟩,⟨⟨Z613,Z5718,Z613,Z613⟩,(R u107 Z1819 107),(R u87 Z2831 87),Z4518⟩⟩,⟨⟨⟨Z87,Z4980,Z87,Z87⟩,⟨Z994,(R Z6781 u88 88),Z994,Z994⟩,(R u56 Z2069 56),Z3417⟩,⟨⟨Z285,Z5202,Z285,Z285⟩,⟨(R Z1278 u27 27),(R Z7228 u88 88),(R Z1278 u27 27),(R Z1278 u27 27)⟩,(R u107 Z2273 107),Z3683⟩,⟨⟨Z475,(R (R Z5591 u27 27) u91 91),Z475,Z475⟩,⟨(R u126 (R u94 Z1558 94) 126),Z7450,(R u126 (R u94 Z1558 94) 126),(R u126 (R u94 Z1558 94) 126)⟩,(R u49 Z2526 49),(R (R (R Z4144 u27 27) u78 78) u91 91)⟩,⟨⟨(R Z693 u16 16),Z5791,(R Z693 u16 16),(R Z693 u16 16)⟩,Z1875,(R (R Z2942 u122 122) u125 125),(R Z4736 u22 22)⟩⟩,⟨⟨⟨Z162,Z5011,Z162,Z162⟩,⟨Z1023,(R Z6837 u122 122),Z1023,Z1023⟩,(R u45 (R u43 Z2103 43) 45),Z3464⟩,⟨⟨Z331,(R (R Z5257 u27 27) u91 91),Z331,Z331⟩,⟨Z1321,(R Z7302 u16 16),Z1321,Z1321⟩,(R u45 Z2331 45),Z3763⟩,⟨⟨(R Z511 u78 78),(R (R Z5653 u27 27) u91 91),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z7593 u118 118),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,(R u113 Z2604 113),Z4292⟩,⟨⟨Z776,Z6206,Z776,Z776⟩,(R u109 Z1930 109),(R (R u60 Z3075 60) u64 64),Z4777⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4851,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z898,(R Z6450 u88 88),Z898,Z898⟩,Z2018,Z3317⟩,⟨⟨(R u1 Z195 1),(R Z5083 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1093,(R Z6972 u88 88),Z1093,Z1093⟩,(R u43 Z2222 43),Z3550⟩,⟨⟨(R Z378 u16 16),(R (R Z5358 u27 27) u91 91),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u60 Z1431 60),(R (R Z7388 u16 16) u118 118),(R u60 Z1431 60),(R u60 Z1431 60)⟩,(R u128 Z2481 128),Z3863⟩,⟨⟨Z592,(R (R Z5687 u27 27) u91 91),Z592,Z592⟩,⟨Z1771,(R Z7730 u122 122),Z1771,Z1771⟩,(R u49 Z2688 49),(R (R Z4476 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4915 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z936,Z6725,Z936,Z936⟩,(R u56 Z2055 56),Z3353⟩,⟨⟨Z249,(R Z5152 u78 78),Z249,Z249⟩,⟨(R (R u87 Z1196 87) u88 88),(R Z7177 u16 16),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,(R u43 Z2244 43),Z3635⟩,⟨⟨(R Z405 u88 88),(R (R (R Z5443 u22 22) u27 27) u91 91),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R Z1489 u30 30),Z7436,(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R u113 Z2510 113),Z4046⟩,⟨⟨Z617,Z5753,Z617,Z617⟩,Z1841,(R u56 Z2843 56),Z4526⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4985,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z999,Z6788,Z999,Z999⟩,Z2080,Z3434⟩,⟨⟨(R Z294 u78 78),Z5236,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1301 u91 91),(R Z7244 u118 118),(R Z1301 u91 91),(R Z1301 u91 91)⟩,(R u45 Z2300 45),Z3710⟩,⟨⟨Z483,Z5599,Z483,Z483⟩,⟨Z1575,(R Z7477 u122 122),Z1575,Z1575⟩,(R u49 Z2530 49),(R Z4188 u78 78)⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z5818,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,Z1880,(R u60 Z2961 60),Z4743⟩⟩,⟨⟨⟨Z172,Z5015,Z172,Z172⟩,⟨Z1031,Z6857,Z1031,Z1031⟩,(R u109 (R u107 Z2141 107) 109),Z3489⟩,⟨⟨Z335,Z5261,Z335,Z335⟩,⟨(R u94 Z1334 94),(R (R Z7333 u16 16) u88 88),(R u94 Z1334 94),(R u94 Z1334 94)⟩,(R u45 Z2338 45),Z3773⟩,⟨⟨(R u43 Z521 43),(R (R Z5657 u27 27) u91 91),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u94 Z1652 94),(R (R Z7641 u88 88) u122 122),(R u94 Z1652 94),(R u94 Z1652 94)⟩,(R u113 Z2617 113),(R (R (R Z4323 u22 22) u27 27) u91 91)⟩,⟨⟨Z811,Z6306,Z811,Z811⟩,Z1956,(R u45 Z3121 45),(R (R (R Z4801 u22 22) u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4830,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z827 u78 78),(R Z6344 u122 122),(R Z827 u78 78),(R Z827 u78 78)⟩,Z1970,(R Z3236 u64 64)⟩,⟨⟨Z179,Z5028,Z179,Z179⟩,⟨(R Z1040 u88 88),(R Z6872 u122 122),(R Z1040 u88 88),(R Z1040 u88 88)⟩,Z2178,Z3498⟩,⟨⟨Z344,Z5287,Z344,Z344⟩,⟨(R u94 Z1344 94),(R (R (R Z7341 u16 16) u88 88) u122 122),(R u94 Z1344 94),(R u94 Z1344 94)⟩,(R u109 (R u107 Z2409 107) 109),Z3823⟩,⟨⟨(R u107 Z547 107),(R (R Z5665 u27 27) u91 91),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z7661 u88 88),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R u60 (R u56 Z2646 56) 60),(R Z4352 u22 22)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4861,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z908 u22 22),Z6506,(R Z908 u22 22),(R Z908 u22 22)⟩,Z2032,Z3322⟩,⟨⟨(R u65 Z221 65),(R (R (R Z5128 u27 27) u78 78) u91 91),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1185 87),(R Z6999 u122 122),(R u87 Z1185 87),(R u87 Z1185 87)⟩,(R u107 Z2228 107),Z3589⟩,⟨⟨Z386,Z5372,Z386,Z386⟩,⟨Z1456,Z7401,Z1456,Z1456⟩,(R u49 Z2493 49),Z3880⟩,⟨⟨Z603,(R (R Z5701 u27 27) u91 91),Z603,Z603⟩,⟨Z1780,(R Z7757 u122 122),Z1780,Z1780⟩,(R u113 Z2720 113),(R (R Z4488 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4928,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z968 87),Z6758,(R u87 Z968 87),(R u87 Z968 87)⟩,(R u56 Z2061 56),Z3378⟩,⟨⟨(R Z270 u22 22),(R Z5165 u78 78),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u56 Z1219 56),Z7191,(R u56 Z1219 56),(R u56 Z1219 56)⟩,(R u43 Z2249 43),Z3656⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5448 u22 22) u27 27) u91 91),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u94 Z1498 94),Z7441,(R u94 Z1498 94),(R u94 Z1498 94)⟩,(R u113 Z2515 113),(R (R Z4073 u27 27) u91 91)⟩,⟨⟨(R u109 Z657 109),Z5763,(R u109 Z657 109),(R u109 Z657 109)⟩,Z1858,(R u56 Z2853 56),Z4600⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4994 u27 27) u91 91),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1004,Z6801,Z1004,Z1004⟩,Z2090,Z3452⟩,⟨⟨Z305,Z5246,Z305,Z305⟩,⟨Z1307,(R Z7255 u122 122),Z1307,Z1307⟩,(R u45 Z2311 45),Z3735⟩,⟨⟨Z499,Z5609,Z499,Z499⟩,⟨(R u87 Z1606 87),(R Z7520 u122 122),(R u87 Z1606 87),(R u87 Z1606 87)⟩,(R u113 Z2558 113),Z4252⟩,⟨⟨(R Z749 u16 16),Z6034,(R Z749 u16 16),(R Z749 u16 16)⟩,Z1888,(R u43 Z3011 43),(R Z4761 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4839 u27 27) u91 91),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z6410,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R (R Z1990 u110 110) u118 118),(R u128 Z3246 128)⟩,⟨⟨Z186,(R Z5063 u78 78),Z186,Z186⟩,⟨(R (R Z1063 u22 22) u23 23),(R Z6915 u122 122),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,(R (R Z2206 u110 110) u122 122),Z3519⟩,⟨⟨Z356,(R (R Z5340 u27 27) u91 91),Z356,Z356⟩,⟨Z1413,(R (R Z7358 u16 16) u118 118),Z1413,Z1413⟩,Z2435,Z3847⟩,⟨⟨Z579,(R (R Z5672 u27 27) u91 91),Z579,Z579⟩,⟨Z1731,Z7691,Z1731,Z1731⟩,(R (R Z2675 u120 120) u124 124),(R (R Z4424 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4875,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z924,(R Z6562 u122 122),Z924,Z924⟩,Z2044,Z3327⟩,⟨⟨(R u65 Z231 65),(R (R (R Z5132 u27 27) u78 78) u91 91),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1189 87),(R Z7080 u122 122),(R u87 Z1189 87),(R u87 Z1189 87)⟩,(R u107 Z2237 107),Z3614⟩,⟨⟨Z394,Z5389,Z394,Z394⟩,⟨(R (R Z1463 u91 91) u124 124),(R Z7421 u122 122),(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,(R u49 Z2499 49),Z3884⟩,⟨⟨Z608,Z5711,Z608,Z608⟩,⟨(R u43 Z1789 43),Z7834,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u56 Z2789 56),(R (R Z4492 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4953 u22 22),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z991,(R Z6771 u16 16),Z991,Z991⟩,(R u56 Z2066 56),Z3412⟩,⟨⟨Z276,(R Z5186 u78 78),Z276,Z276⟩,⟨Z1260,Z7217,Z1260,Z1260⟩,(R u107 Z2269 107),Z3677⟩,⟨⟨Z466,(R (R Z5588 u27 27) u91 91),Z466,Z466⟩,⟨(R u126 (R u94 Z1552 94) 126),Z7447,(R u126 (R u94 Z1552 94) 126),(R u126 (R u94 Z1552 94) 126)⟩,(R u113 Z2521 113),(R Z4124 u78 78)⟩,⟨⟨(R u109 Z664 109),Z5774,(R u109 Z664 109),(R u109 Z664 109)⟩,Z1866,Z2893,Z4676⟩⟩,⟨⟨⟨Z152,Z5002,Z152,Z152⟩,⟨Z1008,(R Z6824 u88 88),Z1008,Z1008⟩,(R Z2099 u120 120),Z3460⟩,⟨⟨(R Z323 u23 23),(R (R Z5250 u27 27) u91 91),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1315,(R (R Z7295 u16 16) u88 88),Z1315,Z1315⟩,(R u109 Z2326 109),Z3760⟩,⟨⟨(R Z507 u78 78),Z5624,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1625,(R Z7568 u88 88),Z1625,Z1625⟩,(R u49 Z2588 49),Z4278⟩,⟨⟨Z773,Z6118,Z773,Z773⟩,(R u109 Z1918 109),(R u60 Z3067 60),Z4773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4848 u27 27) u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z6434 u118 118),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R (R Z1995 u110 110) u118 118),(R u128 Z3300 128)⟩,⟨⟨Z190,(R Z5078 u78 78),Z190,Z190⟩,⟨(R u87 Z1071 87),Z6935,(R u87 Z1071 87),(R u87 Z1071 87)⟩,(R u43 Z2216 43),Z3545⟩,⟨⟨Z369,(R (R Z5355 u27 27) u91 91),Z369,Z369⟩,⟨(R u60 Z1428 60),(R Z7377 u16 16),(R u60 Z1428 60),(R u60 Z1428 60)⟩,(R (R Z2459 u16 16) u64 64),Z3860⟩,⟨⟨Z589,(R (R Z5681 u27 27) u91 91),Z589,Z589⟩,⟨Z1756,(R Z7716 u122 122),Z1756,Z1756⟩,(R (R Z2680 u120 120) u124 124),(R (R Z4470 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4909 u27 27) u78 78) u91 91),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z932,Z6678,Z932,Z932⟩,Z2051,Z3339⟩,⟨⟨(R u65 Z239 65),(R Z5140 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1193 87),(R Z7135 u122 122),(R u87 Z1193 87),(R u87 Z1193 87)⟩,(R u107 Z2241 107),Z3619⟩,⟨⟨(R Z402 u88 88),(R (R (R Z5431 u22 22) u27 27) u91 91),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1477,(R Z7429 u88 88),Z1477,Z1477⟩,(R u113 Z2507 113),(R (R Z4004 u27 27) u91 91)⟩,⟨⟨Z614,Z5724,Z614,Z614⟩,(R u107 Z1828 107),(R u87 Z2833 87),Z4520⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4982,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z995,Z6782,Z995,Z995⟩,Z2076,Z3418⟩,⟨⟨Z286,Z5207,Z286,Z286⟩,⟨Z1279,(R Z7232 u88 88),Z1279,Z1279⟩,(R u107 Z2275 107),Z3684⟩,⟨⟨Z476,(R (R Z5592 u27 27) u91 91),Z476,Z476⟩,⟨(R u126 (R u94 Z1560 94) 126),(R Z7451 u122 122),(R u126 (R u94 Z1560 94) 126),(R u126 (R u94 Z1560 94) 126)⟩,(R u49 Z2527 49),(R Z4156 u78 78)⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z5796,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,Z1876,(R u60 Z2949 60),Z4738⟩⟩,⟨⟨⟨Z164,Z5012,Z164,Z164⟩,⟨Z1024,Z6842,Z1024,Z1024⟩,(R u109 (R u107 Z2129 107) 109),Z3465⟩,⟨⟨(R u87 Z332 87),Z5258,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1322,(R (R Z7305 u16 16) u122 122),Z1322,Z1322⟩,(R u45 Z2333 45),Z3764⟩,⟨⟨Z512,(R (R Z5654 u27 27) u91 91),Z512,Z512⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z7594,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,(R u113 Z2605 113),(R Z4319 u22 22)⟩,⟨⟨Z808,(R Z6218 u118 118),Z808,Z808⟩,Z1939,(R (R u60 Z3077 60) u64 64),(R (R Z4787 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4852,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z904 u22 22),(R Z6454 u88 88),(R Z904 u22 22),(R Z904 u22 22)⟩,Z2020,Z3318⟩,⟨⟨(R u1 Z200 1),(R (R (R (R Z5090 u22 22) u27 27) u78 78) u91 91),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u94 Z1126 94),Z6982,(R u94 Z1126 94),(R u94 Z1126 94)⟩,(R u43 Z2223 43),Z3553⟩,⟨⟨Z380,(R (R Z5362 u27 27) u91 91),Z380,Z380⟩,⟨(R u60 Z1432 60),(R Z7389 u16 16),(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R Z2483 u110 110),Z3864⟩,⟨⟨Z593,(R (R Z5688 u27 27) u91 91),Z593,Z593⟩,⟨Z1772,(R Z7746 u122 122),Z1772,Z1772⟩,(R u49 Z2693 49),(R (R Z4477 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4924,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z957 u23 23) u27 27),(R Z6732 u16 16),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,(R u56 Z2057 56),Z3357⟩,⟨⟨Z256,(R Z5156 u78 78),Z256,Z256⟩,⟨(R (R u87 Z1197 87) u88 88),(R Z7178 u16 16),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,(R u60 (R u43 Z2245 43) 60),Z3639⟩,⟨⟨Z406,(R (R (R Z5444 u22 22) u27 27) u91 91),Z406,Z406⟩,⟨(R Z1490 u30 30),Z7437,(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R u113 Z2511 113),Z4048⟩,⟨⟨Z618,Z5754,Z618,Z618⟩,Z1849,(R u56 Z2844 56),Z4554⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4990,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1000,(R Z6791 u122 122),Z1000,Z1000⟩,Z2082,Z3436⟩,⟨⟨(R Z295 u78 78),Z5237,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1302 u91 91),(R Z7246 u122 122),(R Z1302 u91 91),(R Z1302 u91 91)⟩,(R u45 Z2301 45),Z3712⟩,⟨⟨Z484,Z5600,Z484,Z484⟩,⟨Z1576,(R (R Z7484 u118 118) u122 122),Z1576,Z1576⟩,(R u49 Z2531 49),Z4202⟩,⟨⟨Z724,Z5856,Z724,Z724⟩,Z1882,(R u60 Z2962 60),Z4750⟩⟩,⟨⟨⟨Z173,Z5016,Z173,Z173⟩,⟨Z1035,Z6863,Z1035,Z1035⟩,Z2155,Z3491⟩,⟨⟨(R u87 Z336 87),Z5267,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1336,(R (R Z7335 u16 16) u88 88),Z1336,Z1336⟩,(R u45 (R u43 Z2383 43) 45),Z3774⟩,⟨⟨(R u43 Z525 43),(R (R Z5658 u27 27) u91 91),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u128 Z1658 128),(R Z7646 u88 88),(R u128 Z1658 128),(R u128 Z1658 128)⟩,Z2628,(R (R (R Z4324 u22 22) u27 27) u91 91)⟩,⟨⟨Z812,Z6308,Z812,Z812⟩,Z1959,Z3211,(R Z4805 u22 22)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19833 ok19833)
