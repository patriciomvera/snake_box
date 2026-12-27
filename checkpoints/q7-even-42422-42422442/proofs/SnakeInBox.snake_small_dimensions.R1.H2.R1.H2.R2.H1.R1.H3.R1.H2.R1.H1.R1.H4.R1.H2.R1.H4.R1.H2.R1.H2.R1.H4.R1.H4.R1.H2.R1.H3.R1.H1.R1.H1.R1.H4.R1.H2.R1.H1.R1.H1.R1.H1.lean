import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s44278 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522841) (lf 57349) (lf 57349)) (node (lf 1288046537603203086) (lf 15033720928) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 35738356244535) (lf 9297978755151535980574) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510321749) (lf 134149546344456) (lf 6510321749) (lf 6510321749))) (node (node (lf 92918464454791) (lf 3359063) (lf 92918464454791) (lf 92918464454791)) (node (lf 2751766537) (lf 102264245534736) (lf 2751766537) (lf 2751766537)) (node (lf 5302198343) (lf 9372080988917983051816) (lf 5302198343) (lf 5302198343)) (node (lf 7047274535) (lf 97866467393556) (lf 7047274535) (lf 7047274535))) (node (node (lf 2080497675) (lf 878301993096364056) (lf 2080497675) (lf 2080497675)) (node (lf 3288653839) (lf 9297969744653746339864) (lf 3288653839) (lf 3288653839)) (node (lf 112713566560397) (lf 7527109351664846848054) (lf 112713566560397) (lf 112713566560397)) (node (lf 139654017663182) (lf 134156257230956) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 99516071190675) (lf 878307492533633076) (lf 99516071190675) (lf 99516071190675)) (node (lf 99517816152213) (lf 1135006070465789980) (lf 99517816152213) (lf 99517816152213)) (node (lf 1008921229187940496) (lf 139650862661696) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16846250171) (lf 134156257230956) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 7158066364012550996100) (lf 3326245) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351843) (lf 7526956208386795044880) (lf 1351843) (lf 1351843)) (node (lf 8523341879) (lf 9371900839435329765406) (lf 8523341879) (lf 8523341879)) (node (lf 1135030266232471756) (lf 129751768203276) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 7379382255801213173892) (lf 3162467) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128104447385737) (lf 9298167898639304491024) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535120437257) (lf 7527172396562072010796) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282128667113555558440) (lf 96768163708966) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1187857) (lf 107214866432028) (lf 1187857) (lf 1187857)) (node (lf 11142328842870677880846) (lf 8265006119719660945432) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 8707854109071898083468) (lf 112162400469046) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8389566517) (lf 129753378816036) (lf 8389566517) (lf 8389566517))) (node (node (lf 3691192343) (lf 1008913531129298998) (lf 3691192343) (lf 3691192343)) (node (lf 105015642841239) (lf 918839882200645660) (lf 105015642841239) (lf 105015642841239)) (node (lf 1098999269653250196) (lf 9372081008709192351820) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 2089087))) (node (node (node (lf 13221601413) (lf 3375425) (lf 13221601413) (lf 13221601413)) (node (lf 125906229502117) (lf 1143993478645252112) (lf 125906229502117) (lf 125906229502117)) (node (lf 1144019871287656606) (lf 7084369471799921393704) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1876131) (lf 127552744914956) (lf 1876131) (lf 1876131))) (node (node (lf 13624270987) (lf 3449251) (lf 13624270987) (lf 13624270987)) (node (lf 1053944578863022218) (lf 1143997876691763224) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8560262142083443769540) (lf 9297978767246163886132) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040943787) (lf 104465416306736) (lf 16040943787) (lf 16040943787))) (node (node (lf 79724190736521) (lf 10603487262) (lf 79724190736521) (lf 79724190736521)) (node (lf 105564995944592) (lf 123155503644696) (lf 105564995944592) (lf 105564995944592)) (node (lf 1071971074416656582) (lf 105565599039546) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1135041811574325428) (lf 7010555475006696325162) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1677910025) (lf 918841539252813888) (lf 1677910025) (lf 1677910025)) (node (lf 450601) (lf 6715371534432717832222) (lf 450601) (lf 450601)) (node (lf 6510288981) (lf 76974940848136) (lf 6510288981) (lf 6510288981)) (lf 16980385985))) (node (node (node (lf 13356032135) (lf 3375437) (lf 13356032135) (lf 13356032135)) (node (lf 8486322021408760414342) (lf 7527046280379342618640) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 55531042086981) (lf 109962437656616) (lf 55531042086981) (lf 55531042086981)) (node (lf 7852564549) (lf 90169483231246) (lf 7852564549) (lf 7852564549))) (node (node (lf 112709673787525) (lf 878285499884830736) (lf 112709673787525) (lf 112709673787525)) (node (lf 130303739125925) (lf 92369177608216) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928551710789) (lf 7822320306140008218676) (lf 59928551710789) (lf 59928551710789)) (node (lf 1135037413930598572) (lf 107764890763326) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 3422724115) (lf 11274838056) (lf 3422724115) (lf 3422724115)) (node (lf 6863008549520194945170) (lf 900812289282998300) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12396576851988690042896) (lf 9372080998813587701818) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8523849851) (lf 130853695766576) (lf 8523849851) (lf 8523849851))) (node (node (lf 2080595987) (lf 1144024269602144328) (lf 2080595987) (lf 2080595987)) (node (lf 11585104751532957909018) (lf 94568603549726) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1008925627771322520) (lf 6125057697579801018376) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3178761)))) (node (node (node (node (lf 1204357) (lf 3473693) (lf 1204357) (lf 1204357)) (node (lf 10551816850382935736334) (lf 16912769148) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362592311) (lf 102265185058846) (lf 4362592311) (lf 4362592311)) (node (lf 6241820749) (lf 78074720927756) (lf 6241820749) (lf 6241820749))) (node (node (lf 110512261111943) (lf 3359067) (lf 110512261111943) (lf 110512261111943)) (node (lf 7046832169) (lf 7527136352371890192400) (lf 7046832169) (lf 7046832169)) (node (lf 15503794375) (lf 7822230229749414133804) (lf 15503794375) (lf 15503794375)) (node (lf 15638257863) (lf 9002893894868871446548) (lf 15638257863) (lf 15638257863))) (node (node (lf 113809185431691) (lf 954870333587488792) (lf 113809185431691) (lf 113809185431691)) (node (lf 4228210727) (lf 7822239225953552613400) (lf 4228210727) (lf 4228210727)) (node (lf 114912724033677) (lf 9297996782744185028662) (lf 114912724033677) (lf 114912724033677)) (node (lf 8255332403) (lf 7674593222366639472676) (lf 8255332403) (lf 8255332403))) (node (node (lf 117108257235077) (lf 1008913530995081268) (lf 117108257235077) (lf 117108257235077)) (node (lf 99517749035156) (lf 927841584031383580) (lf 99517749035156) (lf 99517749035156)) (node (lf 12544200349672429617172) (lf 116561655005256) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 1711436586065756268))) (node (node (node (lf 4630585349) (lf 3359023) (lf 4630585349) (lf 4630585349)) (node (lf 29140078370853) (lf 9371630615761105649680) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115691405471) (lf 138549069316126) (lf 106115691405471) (lf 106115691405471)) (node (lf 193520556802128) (lf 6493992581253686394892) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 7379454317793767399556) (lf 3211625) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1044931881915957384) (lf 9372080975723843518480) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 99135164195684672269221896) (lf 113261241024556) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 128108541542568) (lf 127554489745446) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 26939175854089) (lf 116561319460892) (lf 26939175854089) (lf 26939175854089)) (node (lf 4362477613) (lf 109961363914776) (lf 4362477613) (lf 4362477613)) (node (lf 12322785372643846045710) (lf 8265096208204882935862) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 139104664576213) (lf 7010528451209908797478) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 3691175943) (lf 13087719478) (lf 3691175943) (lf 3691175943)) (node (lf 135802505322663) (lf 13422362652) (lf 135802505322663) (lf 135802505322663)) (node (lf 974919) (lf 138552290541646) (lf 974919) (lf 974919)) (lf 1720444884563640382))) (node (node (node (lf 7231862348606289805445) (lf 3522881) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8412526037914533249156) (lf 86871082516496) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 175926223028272) (lf 8264961092519480180776) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892515) (lf 9002947933666353479692) (lf 1892515) (lf 1892515))) (node (node (lf 1155085) (lf 3391869) (lf 1155085) (lf 1155085)) (node (lf 59926672416811) (lf 6715326495137909162008) (lf 59926672416811) (lf 59926672416811)) (node (lf 8560262142083443769480) (lf 7822257255745224917044) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1941613) (lf 134152230699056) (lf 1941613) (lf 1941613))) (node (node (lf 114908697059465) (lf 1134996726899245086) (lf 114908697059465) (lf 114908697059465)) (node (lf 63225878470707) (lf 139648178307096) (lf 63225878470707) (lf 63225878470707)) (node (lf 1071970524325265550) (lf 112162668904506) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8523800631) (lf 107763548586026) (lf 8523800631) (lf 8523800631))) (node (node (lf 119307280490633) (lf 1008913531800387648) (lf 119307280490633) (lf 119307280490633)) (node (lf 532533) (lf 7527028273677414498334) (lf 532533) (lf 532533)) (node (lf 6510288969) (lf 78074452492296) (lf 6510288969) (lf 6510288969)) (lf 139654889996480))) (node (node (node (lf 40133315338247) (lf 3408207) (lf 40133315338247) (lf 40133315338247)) (node (lf 2751782949) (lf 6862999522521609830416) (lf 2751782949) (lf 2751782949)) (node (lf 117111747322053) (lf 9371864816135868874792) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241477) (lf 8781442890692871716878) (lf 15638241477) (lf 15638241477))) (node (node (lf 918813498284261508) (lf 878301992559493136) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 130304007577741) (lf 6715389545532692463640) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535388872717) (lf 112162266251316) (lf 44535388872717) (lf 44535388872717)) (node (lf 1135037413527748780) (lf 130854635290686) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 12013707411) (lf 878300894926897196) (lf 12013707411) (lf 12013707411)) (node (lf 8929061901273685835922) (lf 1134999473395925020) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 114912858316945) (lf 109964048269376) (lf 114912858316945) (lf 114912858316945)) (node (lf 8523833451) (lf 130853829984306) (lf 8523833451) (lf 8523833451))) (node (node (lf 12550660251) (lf 13691805772) (lf 12550660251) (lf 12550660251)) (node (lf 105015911276715) (lf 7084360459103108497438) (lf 105015911276715) (lf 105015911276715)) (node (lf 1007691) (lf 9002749773083725561864) (lf 1007691) (lf 1007691)) (lf 3293453)))) (node (node (node (node (lf 1204359) (lf 3408159) (lf 1204359) (lf 1204359)) (node (lf 87421510402190) (lf 1144052856904466556) (lf 87421510402190) (lf 87421510402190)) (node (lf 69823350956063) (lf 105563719991326) (lf 69823350956063) (lf 69823350956063)) (node (lf 6241755165) (lf 91268860657676) (lf 6241755165) (lf 6241755165))) (node (node (lf 92919001325701) (lf 3318163) (lf 92919001325701) (lf 92919001325701)) (node (lf 97318121824421) (lf 8265060158517142978576) (lf 97318121824421) (lf 97318121824421)) (node (lf 15503777927) (lf 6863008545114027376684) (lf 15503777927) (lf 15503777927)) (node (lf 16577781927) (lf 96768029491236) (lf 16577781927) (lf 16577781927))) (node (node (lf 113810124955787) (lf 10201096216) (lf 113810124955787) (lf 113810124955787)) (node (lf 7449600043) (lf 9371765728147973521432) (lf 7449600043) (lf 7449600043)) (node (lf 130306960629957) (lf 7822284278442500816950) (lf 130306960629957) (lf 130306960629957)) (node (lf 16846348531) (lf 8707628904894762926116) (lf 16846348531) (lf 16846348531))) (node (node (lf 954846693886673028) (lf 13087703092) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 134152566636692) (lf 1135007169977434140) (lf 134152566636692) (lf 134152566636692)) (node (lf 134704738771141) (lf 9298167929425630068808) (lf 134704738771141) (lf 134704738771141)) (lf 1711436585663037532))) (node (node (node (lf 2483200005) (lf 3309875) (lf 2483200005) (lf 2483200005)) (node (lf 88255274414891845003001860) (lf 810727101253779472) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 140200686117023) (lf 6715425583125804515368) (lf 140200686117023) (lf 140200686117023)) (node (lf 123709823844560) (lf 6494019602851450667020) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 5033287691) (lf 3309933) (lf 5033287691) (lf 5033287691)) (node (lf 7181131819) (lf 810731499300290584) (lf 7181131819) (lf 7181131819)) (node (lf 110514274869385) (lf 9371954890327439704108) (lf 110514274869385) (lf 110514274869385)) (node (lf 8255299691) (lf 97867943788586) (lf 8255299691) (lf 8255299691))) (node (node (lf 44531361882121) (lf 138551552344092) (lf 44531361882121) (lf 44531361882121)) (node (lf 4362477585) (lf 9298077831044803428376) (lf 4362477585) (lf 4362477585)) (node (lf 114912858300559) (lf 123157516910646) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104664461493) (lf 8560081975002093977638) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12282175639) (lf 12482723875) (lf 12282175639) (lf 12282175639)) (node (lf 1107986125593821334) (lf 13825064988) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1777863) (lf 9371954912317672259668) (lf 1777863) (lf 1777863)) (lf 17114816703))) (node (node (node (lf 9597689991) (lf 3260741) (lf 9597689991) (lf 9597689991)) (node (lf 88859811120682653817520134) (lf 8264898028930557345808) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 614467) (lf 7084387486198430908456) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 93468018163726) (lf 1990851) (lf 1990851))) (node (node (lf 42333143965709) (lf 3539325) (lf 42333143965709) (lf 42333143965709)) (node (lf 26941055082509) (lf 8264852997332330070040) (lf 26941055082509) (lf 26941055082509)) (node (lf 99740291179273090748661770) (lf 9371783757939645825076) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 139104127639757) (lf 130853829984306) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 114910844559501) (lf 810740302842593320) (lf 114910844559501) (lf 114910844559501)) (node (lf 102816619602099) (lf 810734797835190300) (lf 102816619602099) (lf 102816619602099)) (node (lf 44535523155985) (lf 116560715481146) (lf 44535523155985) (lf 44535523155985)) (node (lf 17114783927) (lf 130853293113386) (lf 17114783927) (lf 17114783927))) (node (node (lf 972861642219094152) (lf 13087801408) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 532521) (lf 92369580261406) (lf 532521) (lf 532521)) (node (lf 5973286937) (lf 93467615510536) (lf 5973286937) (lf 5973286937)) (lf 3227907))) (node (node (node (lf 40134926016521) (lf 3211601) (lf 40134926016521) (lf 40134926016521)) (node (lf 26940786663433) (lf 9297969740255699828752) (lf 26940786663433) (lf 26940786663433)) (node (lf 125908377247941) (lf 8265096200508301541416) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676901) (lf 134149948997646) (lf 15906676901) (lf 15906676901))) (node (node (lf 918828891648401540) (lf 13087408144) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8707655931444491223180) (lf 94568200896536) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344237589254090412032012) (lf 116560312827956) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8523735143) (lf 129755526299716) (lf 8523735143) (lf 8523735143))) (node (node (lf 1220629) (lf 11543085091) (lf 1220629) (lf 1220629)) (node (lf 7852171315) (lf 954857684640038940) (lf 7852171315) (lf 7852171315)) (node (lf 123709085556937) (lf 113262583201856) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114833147) (lf 127556100358206) (lf 17114833147) (lf 17114833147))) (node (node (lf 15944730714125) (lf 1008922875703066708) (lf 15944730714125) (lf 15944730714125)) (node (lf 138001260109995) (lf 98966650126366) (lf 138001260109995) (lf 138001260109995)) (node (lf 1810635) (lf 7010510420318724866056) (lf 1810635) (lf 1810635)) (lf 3522833)))) (node (node (node (node (lf 1335435) (lf 3522847) (lf 1335435) (lf 1335435)) (node (lf 855771350710796430) (lf 6346364587667236257808) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4228341791) (lf 113260301500446) (lf 4228341791) (lf 4228341791)) (node (lf 16980386013) (lf 104463000387596) (lf 16980386013) (lf 16980386013))) (node (node (lf 110511187435657) (lf 3473761) (lf 110511187435657) (lf 110511187435657)) (node (lf 128104984289447) (lf 9298086833846011674640) (lf 128104984289447) (lf 128104984289447)) (node (lf 40136939708425) (lf 8264979109117012951084) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274569) (lf 127554355527716) (lf 7047274569) (lf 7047274569))) (node (node (lf 927820697673220230) (lf 92369915805724) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 7449403407) (lf 102264782405656) (lf 7449403407) (lf 7449403407)) (node (lf 8117504253868195217548) (lf 9371810780636921724982) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8389566579) (lf 97867541135396) (lf 8389566579) (lf 8389566579))) (node (node (lf 1237015) (lf 878307492667850806) (lf 1237015) (lf 1237015)) (node (lf 3691405335) (lf 1008908577555300380) (lf 3691405335) (lf 3691405335)) (node (lf 1098999269854716100) (lf 116561923440716) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 16980549869))) (node (node (node (lf 11074084997) (lf 3391803) (lf 11074084997) (lf 11074084997)) (node (lf 125905692598437) (lf 900799095143366672) (lf 125905692598437) (lf 125905692598437)) (node (lf 140200551833759) (lf 98967321215016) (lf 140200551833759) (lf 140200551833759)) (node (lf 1892581) (lf 8707655913298387664908) (lf 1892581) (lf 1892581))) (node (node (lf 11476770955) (lf 3252619) (lf 11476770955) (lf 11476770955)) (node (lf 837764100167843978) (lf 954846689523630104) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 128107132035269) (lf 6863008549512073887796) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906726091) (lf 114360618450986) (lf 15906726091) (lf 15906726091))) (node (node (lf 10035389073414974177288) (lf 819744752982736926) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 106114751766673) (lf 8265096191712208519192) (lf 106114751766673) (lf 106114751766673)) (node (lf 131405532717255) (lf 139650191573046) (lf 131405532717255) (lf 131405532717255)) (node (lf 1135041812513980596) (lf 8781505954281794551846) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 12282224791) (lf 1135014320964337722) (lf 12282224791) (lf 12282224791)) (node (lf 3691421721) (lf 16912449564) (lf 3691421721) (lf 3691421721)) (node (lf 1630359) (lf 138553498501216) (lf 1630359) (lf 1630359)) (lf 1148555360443678910))) (node (node (node (lf 10134610055) (lf 3408201) (lf 10134610055) (lf 10134610055)) (node (lf 127005875298439) (lf 6641602564839673528336) (lf 127005875298439) (lf 127005875298439)) (node (lf 1613893) (lf 9297996775047603634216) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 114358739402766) (lf 7047258181) (lf 7047258181))) (node (node (lf 95117487743115) (lf 3441023) (lf 95117487743115) (lf 95117487743115)) (node (lf 97318390292645) (lf 6641584554839210524696) (lf 97318390292645) (lf 97318390292645)) (node (lf 15772278987) (lf 8265006135112823734324) (lf 15772278987) (lf 15772278987)) (node (lf 139104127590573) (lf 1900648) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7674638247921714299016) (lf 1008898681950724136) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 133603213615283) (lf 1134993975837704220) (lf 133603213615283) (lf 133603213615283)) (node (lf 53331750395977) (lf 9298167921729048674362) (lf 53331750395977) (lf 53331750395977)) (node (lf 974953) (lf 107763951239216) (lf 974953) (lf 974953))) (node (node (lf 2080612379) (lf 927851487487967304) (lf 2080612379) (lf 2080612379)) (node (lf 1531963) (lf 6715389548831227346974) (lf 1531963) (lf 1531963)) (node (lf 14564368537) (lf 114358336749576) (lf 14564368537) (lf 14564368537)) (lf 3318163))) (node (node (node (lf 79791760605869319544422404) (lf 3424597) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57727112241161) (lf 100065222246416) (lf 57727112241161) (lf 57727112241161)) (node (lf 8412634141899923931268) (lf 9298167911833444024360) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003074085041038983332) (lf 134150351650836) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 43431850270731) (lf 878288798956634136) (lf 43431850270731) (lf 43431850270731)) (node (lf 3288686631) (lf 7084360455804573614104) (lf 3288686631) (lf 3288686631)) (node (lf 114912724082885) (lf 138550545711156) (lf 114912724082885) (lf 114912724082885)) (node (lf 140203773452495) (lf 129757942218856) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 46732801155093) (lf 1144008874291871788) (lf 46732801155093) (lf 46732801155093)) (node (lf 3557072917) (lf 837768490630152220) (lf 3557072917) (lf 3557072917)) (node (lf 1008921229322191048) (lf 123158187999296) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 17114816755) (lf 129756331606096) (lf 17114816755) (lf 17114816755))) (node (node (lf 1279072873654468620) (lf 14227767363) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1126004372998013082) (lf 7084369466302363254814) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1663131) (lf 8560081958509419560968) (lf 1663131) (lf 1663131)) (lf 3326229))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375389) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1288063580369010710) (lf 15033983072) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 4362592315) (lf 7084387480700872769566) (lf 4362592315) (lf 4362592315)) (node (lf 6510321741) (lf 7674728314962298044424) (lf 6510321741) (lf 6510321741))) (node (node (lf 110510650499207) (lf 3408215) (lf 110510650499207) (lf 110510650499207)) (node (lf 7046766629) (lf 9297996761853464100880) (lf 7046766629) (lf 7046766629)) (node (lf 6912860231) (lf 6715425585324827770924) (lf 6912860231) (lf 6912860231)) (node (lf 7449927719) (lf 104463537258516) (lf 7449927719) (lf 7449927719))) (node (node (lf 2080497671) (lf 878307490654584856) (lf 2080497671) (lf 2080497671)) (node (lf 7449485351) (lf 9371756720948718764056) (lf 7449485351) (lf 7449485351)) (node (lf 130305886871693) (lf 7822257256844736544822) (lf 130305886871693) (lf 130305886871693)) (node (lf 139654017630414) (lf 134156391448686) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 117108257235091) (lf 918841538447507508) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702322573477) (lf 1144013269854748700) (lf 134702322573477) (lf 134702322573477)) (node (lf 1744981) (lf 112163608428616) (lf 1744981) (lf 1744981)) (node (lf 9372081034555501134010) (lf 8707746012778725933118) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 872488965) (lf 3162407) (lf 872488965) (lf 872488965)) (node (lf 1368227) (lf 8264825971336519286800) (lf 1368227) (lf 1368227)) (node (lf 69823216672799) (lf 123155906297886) (lf 69823216672799) (lf 69823216672799)) (node (lf 1843297) (lf 130851279847436) (lf 1843297) (lf 1843297))) (node (node (lf 7379454313395251101828) (lf 3195235) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 792726454291169416) (lf 9371954874934276915216) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 57729259970569) (lf 109962706092076) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108608430249) (lf 1359910) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 9346855575561) (lf 107215269134364) (lf 9346855575561) (lf 9346855575561)) (node (lf 11142328850567661928462) (lf 105563317338136) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 1695823) (lf 9298077847537477845046) (lf 1695823) (lf 1695823)) (node (lf 7852564565) (lf 130852890460196) (lf 7852564565) (lf 7852564565))) (node (node (lf 2080563219) (lf 12214255651) (lf 2080563219) (lf 2080563219)) (node (lf 135802505322675) (lf 12885426204) (lf 135802505322675) (lf 135802505322675)) (node (lf 729159) (lf 116562057658446) (lf 729159) (lf 729159)) (lf 1720444884832141422))) (node (node (node (lf 11074183301) (lf 3408193) (lf 11074183301) (lf 11074183301)) (node (lf 6641602578041397330052) (lf 6198817656675055681552) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1144019321196298398) (lf 7527091329569755938856) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1925351) (lf 129751768203276) (lf 1925351) (lf 1925351))) (node (node (lf 11476885643) (lf 3187075) (lf 11476885643) (lf 11476885643)) (node (lf 1417261) (lf 6198817661073102192664) (lf 1417261) (lf 1417261)) (node (lf 7969930299079227113608) (lf 9371765743541136310324) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16846250155) (lf 114361021104176) (lf 16846250155) (lf 16846250155))) (node (node (lf 97316511015053) (lf 10940039198) (lf 97316511015053) (lf 97316511015053)) (node (lf 105564995911824) (lf 9298167903037351002136) (lf 105564995911824) (lf 105564995911824)) (node (lf 936862535504150670) (lf 9298023806540972556346) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 2023543) (lf 8707655929791062081578) (lf 2023543) (lf 2023543))) (node (node (lf 1677893641) (lf 954868685058244672) (lf 1677893641) (lf 1677893641)) (node (lf 450585) (lf 6862945487022662680606) (lf 450585) (lf 450585)) (node (lf 5973385289) (lf 6493884492663606050824) (lf 5973385289) (lf 5973385289)) (lf 17047716064))) (node (node (node (lf 7305658333200028598407) (lf 3391821) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1035927981061849222) (lf 8264916043329066860560) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 97926681079912863791333380) (lf 9298059825442386935848) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6778560549) (lf 91268994875406) (lf 6778560549) (lf 6778560549))) (node (node (lf 112711552868493) (lf 107212047613968) (lf 112711552868493) (lf 112711552868493)) (node (lf 130303739125901) (lf 9297915701458217795608) (lf 130303739125901) (lf 130303739125901)) (node (lf 42336231399437) (lf 109963242962996) (lf 42336231399437) (lf 42336231399437)) (node (lf 1067481769849749676) (lf 114361960628286) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 3422740499) (lf 13087604776) (lf 3422740499) (lf 3422740499)) (node (lf 8929061901273753084066) (lf 918826688060915740) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 12396644407632502292496) (lf 7527172407557188288576) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 8389615723) (lf 134152230699056) (lf 8389615723) (lf 8389615723))) (node (node (lf 3959676955) (lf 927853686511222860) (lf 3959676955) (lf 3959676955)) (node (lf 11585104751532957843482) (lf 9371720695450234617886) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 761931) (lf 6493992579054663139336) (lf 761931) (lf 761931)) (lf 3293449)))) (node (node (node (node (lf 1335429) (lf 3490077) (lf 1335429) (lf 1335429)) (node (lf 87421577519247) (lf 16913031292) (lf 87421577519247) (lf 87421577519247)) (node (lf 35738356211743) (lf 9297996769550045495326) (lf 35738356211743) (lf 35738356211743)) (node (lf 8389369941) (lf 6493920523659648335884) (lf 8389369941) (lf 8389369941))) (node (node (lf 84122371432581) (lf 3391835) (lf 84122371432581) (lf 84122371432581)) (node (lf 57727649128457) (lf 105562780467216) (lf 57727649128457) (lf 57727649128457)) (node (lf 13490512007) (lf 8264952087519248678956) (lf 13490512007) (lf 13490512007)) (node (lf 15638257831) (lf 9003056024455457079316) (lf 15638257831) (lf 15638257831))) (node (node (lf 87420906365063) (lf 1008913529116033048) (lf 87420906365063) (lf 87420906365063)) (node (lf 2886000655) (lf 8264961083723387158552) (lf 2886000655) (lf 2886000655)) (node (lf 130306960662733) (lf 9371783759039157452854) (lf 130306960662733) (lf 130306960662733)) (node (lf 16577896691) (lf 8560036937906308562980) (lf 16577896691) (lf 16577896691))) (node (node (lf 117110136316053) (lf 12080021539) (lf 117110136316053) (lf 117110136316053)) (node (lf 134152566751396) (lf 954863182198259740) (lf 134152566751396) (lf 134152566751396)) (node (lf 12544308438262711230484) (lf 9298113886230101524552) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 1711436586065756252))) (node (node (node (lf 1409392645) (lf 3457327) (lf 1409392645) (lf 1409392645)) (node (lf 88253503491431971867082756) (lf 711647907975233552) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 140200686117051) (lf 139648580960286) (lf 140200686117051) (lf 140200686117051)) (node (lf 193520556769360) (lf 90169349013516) (lf 193520556769360) (lf 193520556769360))) (node (node (lf 1006739467) (lf 3309929) (lf 1006739467) (lf 1006739467)) (node (lf 1044931881915941000) (lf 711652306021744664) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 99135754527523827993837576) (lf 116559775957036) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 128108541313192) (lf 129753513033766) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 44531361898505) (lf 123158389325852) (lf 44531361898505) (lf 44531361898505)) (node (lf 3288702993) (lf 9371846792941266337816) (lf 3288702993) (lf 3288702993)) (node (lf 12322920481182758551566) (lf 116560447045686) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 139104664576181) (lf 96768163708966) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10268893331) (lf 1135014320695902262) (lf 10268893331) (lf 10268893331)) (node (lf 855784546461073558) (lf 1135017065582231580) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 581655) (lf 139651802185806) (lf 581655) (lf 581655)) (lf 14093884496544902529086))) (node (node (node (lf 1006706695) (lf 3547567) (lf 1006706695) (lf 1006706695)) (node (lf 8412526040113556504708) (lf 9371657637358869921808) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575601) (lf 100066832859176) (lf 12953575601) (lf 12953575601)) (node (lf 1990891) (lf 81373390077966) (lf 1990891) (lf 1990891))) (node (node (lf 15944059559947) (lf 3416479) (lf 15944059559947) (lf 15944059559947)) (node (lf 24741897609229) (lf 6862900447727854010392) (lf 24741897609229) (lf 24741897609229)) (node (lf 8560262142083443753096) (lf 8264979113515059462196) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 68726792233005) (lf 1458226) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 114910844559503) (lf 1135014319085289502) (lf 114910844559503) (lf 114910844559503)) (node (lf 92484965266054652776169490) (lf 9372080980121890029592) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1712209) (lf 9298077849736501100602) (lf 1712209) (lf 1712209)) (node (lf 17114783987) (lf 114360618450986) (lf 17114783987) (lf 17114783987))) (node (node (lf 84122707067016) (lf 12885426211) (lf 84122707067016) (lf 84122707067016)) (node (lf 3557105689) (lf 7600815249972386922526) (lf 3557105689) (lf 3557105689)) (node (lf 794713) (lf 81372987424776) (lf 794713) (lf 794713)) (lf 17047486656))) (node (node (node (lf 13745036271621) (lf 3440975) (lf 13745036271621) (lf 13745036271621)) (node (lf 22542605918217) (lf 7084360451406527102992) (lf 22542605918217) (lf 22542605918217)) (node (lf 112713432342661) (lf 8265069178910537269288) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638241445) (lf 104463134605326) (lf 15638241445) (lf 15638241445))) (node (node (lf 7527046280383705464964) (lf 878304191582781456) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130303739076749) (lf 6862963498122637312024) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928820162573) (lf 9298077846437966217268) (lf 59928820162573) (lf 59928820162573)) (node (lf 1957999) (lf 134153170223166) (lf 1957999) (lf 1957999))) (node (node (lf 12013723795) (lf 878304193461829676) (lf 12013723795) (lf 12013723795)) (node (lf 1482805) (lf 1144006672784883740) (lf 1482805) (lf 1482805)) (node (lf 123709085573321) (lf 8265060184905422045248) (lf 123709085573321) (lf 123709085573321)) (node (lf 8523833403) (lf 134152364916786) (lf 8523833403) (lf 8523833403))) (node (node (lf 12550627475) (lf 1135019269370642508) (lf 12550627475) (lf 12550627475)) (node (lf 105015911211163) (lf 7379508364282998194206) (lf 105015911211163) (lf 105015911211163)) (node (lf 614427) (lf 6494001586253917896712) (lf 614427) (lf 614427)) (lf 3375377)))) (node (node (node (node (lf 1335431) (lf 3440927) (lf 1335431) (lf 1335431)) (node (lf 104464276209814) (lf 684626310076760080) (lf 104464276209814) (lf 104464276209814)) (node (lf 4228341815) (lf 9298023791147809767454) (lf 4228341815) (lf 4228341815)) (node (lf 8389369885) (lf 93467883945996) (lf 8389369885) (lf 8389369885))) (node (node (lf 110511187370117) (lf 3375457) (lf 110511187370117) (lf 110511187370117)) (node (lf 92919941079177) (lf 112159850332176) (lf 92919941079177) (lf 92919941079177)) (node (lf 8486430125394151096454) (lf 8264961094718503436332) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15503777959) (lf 1343524) (lf 15503777959) (lf 15503777959))) (node (node (lf 113810124955783) (lf 13087473688) (lf 113810124955783) (lf 113810124955783)) (node (lf 7449436175) (lf 7527109335172172431384) (lf 7449436175) (lf 7449436175)) (node (lf 130305886822541) (lf 8265006136212335362102) (lf 130305886822541) (lf 130305886822541)) (node (lf 16846315699) (lf 96768029491236) (lf 16846315699) (lf 16846315699))) (node (node (lf 954862087250813074) (lf 1135014320561684532) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1499191) (lf 1144014369366392860) (lf 1499191) (lf 1499191)) (node (lf 134704738771093) (lf 138551887888456) (lf 134704738771093) (lf 134704738771093)) (lf 16980599029))) (node (node (node (lf 4630814725) (lf 3359031) (lf 4630814725) (lf 4630814725)) (node (lf 88255274414894044026257412) (lf 819734300642738192) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 105015911309471) (lf 6862999535715749363752) (lf 105015911309471) (lf 105015911309471)) (node (lf 942183) (lf 93467883945996) (lf 942183) (lf 942183))) (node (node (lf 5033517067) (lf 3342701) (lf 5033517067) (lf 5033517067)) (node (lf 102815948431499) (lf 837753097467166744) (lf 102815948431499) (lf 102815948431499)) (node (lf 128107132035271) (lf 138550008840236) (lf 128107132035271) (lf 128107132035271)) (node (lf 7181262891) (lf 1392682) (lf 7181262891) (lf 7181262891))) (node (node (lf 44533509398541) (lf 139651063988252) (lf 44533509398541) (lf 44533509398541)) (node (lf 35737416605713) (lf 9371864807339775852568) (lf 35737416605713) (lf 35737416605713)) (node (lf 131405666967751) (lf 9298167919530025418806) (lf 131405666967751) (lf 131405666967751)) (node (lf 139104664330421) (lf 97867675353126) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10671546515) (lf 12483584058) (lf 10671546515) (lf 10671546515)) (node (lf 1107989974220062870) (lf 14227767324) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 2023641) (lf 138552693194836) (lf 2023641) (lf 2023641)) (lf 17114783983))) (node (node (node (lf 10134560903) (lf 3293509) (lf 10134560903) (lf 10134560903)) (node (lf 100616656707719) (lf 92368640737296) (lf 100616656707719) (lf 100616656707719)) (node (lf 1614019) (lf 7379535391378320605224) (lf 1614019) (lf 1614019)) (node (lf 1990819) (lf 96766553096206) (lf 1990819) (lf 1990819))) (node (node (lf 42334217707533) (lf 3359103) (lf 42334217707533) (lf 42334217707533)) (node (lf 59926672416805) (lf 86871619387416) (lf 59926672416805) (lf 59926672416805)) (node (lf 13893214411) (lf 7379562419573154644020) (lf 13893214411) (lf 13893214411)) (node (lf 139104127639725) (lf 1556542) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 114910844559497) (lf 900827139132686376) (lf 114910844559497) (lf 114910844559497)) (node (lf 100617462112403) (lf 837756396002066460) (lf 100617462112403) (lf 100617462112403)) (node (lf 53331750412361) (lf 9298113878533520130106) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577781943) (lf 134151828045866) (lf 16577781943) (lf 16577781943))) (node (node (lf 118757524684936) (lf 1135014321366990912) (lf 118757524684936) (lf 118757524684936)) (node (lf 532505) (lf 9297915704756752678942) (lf 532505) (lf 532505)) (node (lf 729113) (lf 96766150443016) (lf 729113) (lf 729113)) (lf 3260675))) (node (node (node (lf 79790579942186610048679940) (lf 3293521) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57727649128487) (lf 9371756716550672252944) (lf 57727649128487) (lf 57727649128487)) (node (lf 117111747289221) (lf 116559507521576) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547845) (lf 8781505941087655018510) (lf 16443547845) (lf 16443547845))) (node (node (lf 1171471) (lf 1135014318145765392) (lf 1171471) (lf 1171471)) (node (lf 1062946280693907596) (lf 9371720692151699734552) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 100344827939109294114947084) (lf 123157382692916) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449927759) (lf 134153572876356) (lf 7449927759) (lf 7449927759))) (node (node (lf 46731190509587) (lf 11544059948) (lf 46731190509587) (lf 46731190509587)) (node (lf 29140480991253) (lf 11543085084) (lf 29140480991253) (lf 29140480991253)) (node (lf 114912724066449) (lf 8265096213702441074752) (lf 114912724066449) (lf 114912724066449)) (node (lf 16980599027) (lf 129755123646526) (lf 16980599027) (lf 16980599027))) (node (node (lf 1279038238836817932) (lf 1008922877850550356) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 855786745484361882) (lf 9297969747952281223198) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 2056413) (lf 8560036922513145774088) (lf 2056413) (lf 2056413)) (lf 3178773)))) (node (node (node (node (lf 1597579) (lf 3178789) (lf 1597579) (lf 1597579)) (node (lf 303139) (lf 6641512492847125954576) (lf 303139) (lf 303139)) (node (lf 8523341883) (lf 8265096195010743402526) (lf 8523341883) (lf 8523341883)) (node (lf 14832804045) (lf 107761535320076) (lf 14832804045) (lf 14832804045))) (node (node (lf 110512261177481) (lf 3490145) (lf 110512261177481) (lf 110512261177481)) (node (lf 128104447402121) (lf 116557896908816) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729796874311) (lf 102266124582956) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274537) (lf 129753378816036) (lf 7047274537) (lf 7047274537))) (node (node (lf 927828394321764490) (lf 107214463729692) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 7449600015) (lf 9297996766251510611992) (lf 7449600015) (lf 7449600015)) (node (lf 8707800064226900869260) (lf 7822320307239519846454) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7852679253) (lf 104464611000356) (lf 7852679253) (lf 7852679253))) (node (node (lf 1677910035) (lf 900827140072210486) (lf 1677910035) (lf 1677910035)) (node (lf 4228309031) (lf 12482723868) (lf 4228309031) (lf 4228309031)) (node (lf 990910679573102740) (lf 123158993305676) (lf 990910679573102740) (lf 990910679573102740)) (lf 16980549853))) (node (node (node (lf 13221568645) (lf 3506491) (lf 13221568645) (lf 13221568645)) (node (lf 99517145063557) (lf 1008885487810871312) (lf 99517145063557) (lf 99517145063557)) (node (lf 864796144299327646) (lf 9297969753449839362088) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1925349) (lf 104463000387596) (lf 1925349) (lf 1925349))) (node (node (lf 13624254603) (lf 3375481) (lf 13624254603) (lf 13624254603)) (node (lf 1053944578930204834) (lf 1008889885857382424) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 114912455598217) (lf 7084369478396991160372) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726059) (lf 129753781469226) (lf 15906726059) (lf 15906726059))) (node (node (lf 10035389090457605750796) (lf 878301993499017246) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 106114751733905) (lf 116558433779736) (lf 106114751733905) (lf 106114751733905)) (node (lf 113813078204559) (lf 9372080996614564446262) (lf 113813078204559) (lf 113813078204559)) (node (lf 1135041812513849524) (lf 9002866883166711824422) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 12282159239) (lf 1144016570873266234) (lf 12282159239) (lf 12282159239)) (node (lf 450613) (lf 17046683676) (lf 450613) (lf 450613)) (node (lf 2023575) (lf 139653010145376) (lf 2023575) (lf 2023575)) (lf 17114833121))) (node (node (node (lf 11208351879) (lf 3424585) (lf 11208351879) (lf 11208351879)) (node (lf 819747502366670982) (lf 6715389541134645952528) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 46734412161093) (lf 9371783751342576058408) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852630117) (lf 127552879132686) (lf 7852630117) (lf 7852630117))) (node (node (lf 112709673787531) (lf 3473791) (lf 112709673787531) (lf 112709673787531)) (node (lf 97318390292621) (lf 6715371531134182948888) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893197963) (lf 105565196386356) (lf 13893197963) (lf 13893197963)) (node (lf 130307497500845) (lf 1933420) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 936845489248256140) (lf 1008913530189774888) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 102816619585683) (lf 810740295393411100) (lf 102816619585683) (lf 102816619585683)) (node (lf 44535388905489) (lf 9371954898024021098554) (lf 44535388905489) (lf 44535388905489)) (node (lf 958569) (lf 114361021104176) (lf 958569) (lf 958569))) (node (node (lf 1946378259) (lf 954873085252239432) (lf 1946378259) (lf 1946378259)) (node (lf 34638576115755) (lf 6862963501421172195358) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101272265) (lf 127552476479496) (lf 15101272265) (lf 15101272265)) (lf 3326211))) (node (node (node (lf 79791760605869320014209030) (lf 3473749) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 3288670245) (lf 9297978747454954586128) (lf 3288670245) (lf 3288670245)) (node (lf 8412670170696942895236) (lf 9371954888128416448552) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892455) (lf 90169885884436) (lf 1892455) (lf 1892455))) (node (node (lf 2080514063) (lf 878294296514854936) (lf 2080514063) (lf 2080514063)) (node (lf 4228259883) (lf 7527082313574408159256) (lf 4228259883) (lf 4228259883)) (node (lf 130306155323595) (lf 139650057355316) (lf 130306155323595) (lf 130306155323595)) (node (lf 1144045712696983758) (lf 130857453863016) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 46731190509573) (lf 1144021519279570988) (lf 46731190509573) (lf 46731190509573)) (node (lf 7852171301) (lf 864790088797028380) (lf 7852171301) (lf 7852171301)) (node (lf 941365585509941392) (lf 9298167925027583557696) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 17114816747) (lf 134154378182736) (lf 17114816747) (lf 17114816747))) (node (node (lf 10478164980977407000588) (lf 14228676692) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1126002723126591642) (lf 7822239229252087496734) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 2056347) (lf 104462731952136) (lf 2056347) (lf 2056347)) (lf 3375385))))) (node (node (node (node (node (lf 1106053) (lf 3391773) (lf 1106053) (lf 1106053)) (node (lf 1288063580369010702) (lf 1135030264486920288) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 35738356244511) (lf 7822257243650597011486) (lf 35738356244511) (lf 35738356244511)) (node (lf 8389402717) (lf 9002947931467330224136) (lf 8389402717) (lf 8389402717))) (node (node (lf 92919001325703) (lf 3424599) (lf 92919001325703) (lf 92919001325703)) (node (lf 57727112224777) (lf 9371783738148436525072) (lf 57727112224777) (lf 57727112224777)) (node (lf 5302181895) (lf 6862999537914772619308) (lf 5302181895) (lf 5302181895)) (node (lf 16040927463) (lf 114359142055956) (lf 16040927463) (lf 16040927463))) (node (node (lf 5301854223) (lf 900827138058944536) (lf 5301854223) (lf 5301854223)) (node (lf 7449600049) (lf 6863008534118911098904) (lf 7449600049) (lf 7449600049)) (node (lf 121510062301381) (lf 8264979114614571089974) (lf 121510062301381) (lf 121510062301381)) (node (lf 1144045712696983758) (lf 6494001601647080685604) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 117110136283283) (lf 954870335466537012) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702322573461) (lf 837769590141796380) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327135043605) (lf 113263120072776) (lf 64327135043605) (lf 64327135043605)) (node (lf 2072701) (lf 8560226106682844512324) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1409359877) (lf 3309863) (lf 1409359877) (lf 1409359877)) (node (lf 1400995) (lf 83572547584016) (lf 1400995) (lf 1400995)) (node (lf 8523341855) (lf 9298167906335885885470) (lf 8523341855) (lf 8523341855)) (node (lf 1585320401323098192) (lf 134149814779916) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 7379454317793297612932) (lf 3309923) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1044931881915957412) (lf 138548129792016) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 57729796874249) (lf 112161729380396) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108474212521) (lf 104464745218086) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 26939175854093) (lf 112163272884252) (lf 26939175854093) (lf 26939175854093)) (node (lf 1450033) (lf 9371810764144247308312) (lf 1450033) (lf 1450033)) (node (lf 61028331806795) (lf 113261912113206) (lf 61028331806795) (lf 61028331806795)) (node (lf 7852433461) (lf 134151425392676) (lf 7852433461) (lf 7852433461))) (node (node (lf 2080563207) (lf 12215148598) (lf 2080563207) (lf 2080563207)) (node (lf 100617327796375) (lf 1144019866924613660) (lf 100617327796375) (lf 100617327796375)) (node (lf 974937) (lf 9371900865823608832078) (lf 974937) (lf 974937)) (lf 1720444884832141374))) (node (node (node (lf 13221666949) (lf 3473729) (lf 13221666949) (lf 13221666949)) (node (lf 8412526040113757855906) (lf 6641539514444890226704) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1581121) (lf 7600878305864728363048) (lf 1581121) (lf 1581121)) (node (lf 1990887) (lf 130851279847436) (lf 1990887) (lf 1990887))) (node (node (lf 13624500363) (lf 3219847) (lf 13624500363) (lf 13624500363)) (node (lf 26941055131685) (lf 6346391613663047041048) (lf 26941055131685) (lf 26941055131685)) (node (lf 8560226109437932765320) (lf 7379535397975390371892) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15772246187) (lf 127555160834096) (lf 15772246187) (lf 15772246187))) (node (node (lf 114908697059469) (lf 10603749406) (lf 114908697059469) (lf 114908697059469)) (node (lf 1466419) (lf 9371954879332323426328) (lf 1466419) (lf 1466419)) (node (lf 1071971074416656526) (lf 109963645616186) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1040503) (lf 97867943788586) (lf 1040503) (lf 1040503))) (node (node (lf 10330573011789929414664) (lf 954870336271843392) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4362510377) (lf 7084306415907579953182) (lf 4362510377) (lf 4362510377)) (node (lf 729173) (lf 76974940848136) (lf 729173) (lf 729173)) (lf 17047716032))) (node (node (node (lf 1122313) (lf 3457357) (lf 1122313) (lf 1122313)) (node (lf 1384489) (lf 94567664025616) (lf 1384489) (lf 1384489)) (node (lf 97926681115941660810297348) (lf 112161460944936) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906709733) (lf 93468018163726) (lf 15906709733) (lf 15906709733))) (node (node (lf 112711552835717) (lf 878294295977984016) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390243469) (lf 9371702677753190219800) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928551710733) (lf 9298059832039456702516) (lf 59928551710733) (lf 59928551710733)) (node (lf 1135037413930401964) (lf 127556100358206) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 10134659219) (lf 1134999476013858856) (lf 10134659219) (lf 10134659219)) (node (lf 8929043885775664726162) (lf 1008898681950502940) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 114912858317001) (lf 7822320312737077985344) (lf 114912858317001) (lf 114912858317001)) (node (lf 8389615675) (lf 104465550524466) (lf 8389615675) (lf 8389615675))) (node (node (lf 10671579283) (lf 954875284275494988) (lf 10671579283) (lf 10671579283)) (node (lf 11585104749883086422042) (lf 6715425577628246376478) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1007709) (lf 90169080578056) (lf 1007709) (lf 1007709)) (lf 3326217)))) (node (node (node (node (lf 1597573) (lf 3522845) (lf 1597573) (lf 1597573)) (node (lf 105014032031887) (lf 17046986878) (lf 105014032031887) (lf 105014032031887)) (node (lf 4362592287) (lf 9371783745845017919518) (lf 4362592287) (lf 4362592287)) (node (lf 6241820701) (lf 81373255860236) (lf 6241820701) (lf 6241820701))) (node (node (lf 92918464454789) (lf 3490139) (lf 92918464454789) (lf 92918464454789)) (node (lf 7046766601) (lf 8265042144118633463824) (lf 7046766601) (lf 7046766601)) (node (lf 15503843527) (lf 98967589650476) (lf 15503843527) (lf 15503843527)) (node (lf 16040911047) (lf 91270471270436) (lf 16040911047) (lf 16040911047))) (node (node (lf 113809185431687) (lf 10200834072) (lf 113809185431687) (lf 113809185431687)) (node (lf 7449436199) (lf 100065759117336) (lf 7449436199) (lf 7449436199)) (node (lf 121510062301325) (lf 7379562420672666271798) (lf 121510062301325) (lf 121510062301325)) (node (lf 16846332147) (lf 6494019616045590200356) (lf 16846332147) (lf 16846332147))) (node (node (lf 117110136283269) (lf 12080930868) (lf 117110136283269) (lf 117110136283269)) (node (lf 134152566751380) (lf 1008906378532012060) (lf 134152566751380) (lf 134152566751380)) (node (lf 134705007239381) (lf 9371900862525073948744) (lf 134705007239381) (lf 134705007239381)) (lf 1711436586065690716))) (node (node (node (lf 2483134469) (lf 3162419) (lf 2483134469) (lf 2483134469)) (node (lf 88255274414894044227608610) (lf 756683904920027152) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 106115691372703) (lf 9372080983420424912926) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101305041) (lf 8707601870102859120652) (lf 15101305041) (lf 15101305041))) (node (node (lf 2885787659) (lf 3178861) (lf 2885787659) (lf 2885787659)) (node (lf 1400875) (lf 756688302966538264) (lf 1400875) (lf 1400875)) (node (lf 99135754527527676485877768) (lf 9371900847131911159852) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 128108407095464) (lf 130853024677926) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 44533509398543) (lf 1335324) (lf 44533509398543) (lf 44533509398543)) (node (lf 4362477609) (lf 8265060162915189489688) (lf 4362477609) (lf 4362477609)) (node (lf 12322920481182758518798) (lf 9298113876334496874550) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 134706483601589) (lf 7010555472807673069606) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10671562903) (lf 1144021519950659638) (lf 10671562903) (lf 10671562903)) (node (lf 1107989974220161190) (lf 954875276826345500) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 974871) (lf 123159530176596) (lf 974871) (lf 974871)) (lf 17114816759))) (node (node (node (lf 2617319431) (lf 3178821) (lf 2617319431) (lf 2617319431)) (node (lf 1368103) (lf 6715371526736136437776) (lf 1368103) (lf 1368103)) (node (lf 12953567408) (lf 9297978760649094119464) (lf 12953567408) (lf 12953567408)) (node (lf 1925315) (lf 90169483231246) (lf 1925315) (lf 1925315))) (node (node (lf 15944059559941) (lf 3441021) (lf 15944059559941) (lf 15944059559941)) (node (lf 59926403964965) (lf 7084261376612771282968) (lf 59926403964965) (lf 59926403964965)) (node (lf 1663051) (lf 102266661453876) (lf 1663051) (lf 1663051)) (node (lf 13429720636300764741676) (lf 104465550524466) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 97316510998665) (lf 1144003926154002462) (lf 97316510998665) (lf 97316510998665)) (node (lf 92487031319406406334308386) (lf 756691601501437980) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 44535523156041) (lf 113262180548666) (lf 44535523156041) (lf 44535523156041)) (node (lf 16577880247) (lf 127554758180906) (lf 16577880247) (lf 16577880247))) (node (node (lf 972861642219094152) (lf 12886237248) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 434217) (lf 7822176178857304195102) (lf 434217) (lf 434217)) (node (lf 6510288921) (lf 90169080578056) (lf 6510288921) (lf 6510288921)) (lf 16913268928))) (node (node (node (lf 22541666230281) (lf 3457359) (lf 22541666230281) (lf 22541666230281)) (node (lf 57727112241189) (lf 8264952072126085890064) (lf 57727112241189) (lf 57727112241189)) (node (lf 125908377215173) (lf 113260972589096) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443613413) (lf 114358739402766) (lf 16443613413) (lf 16443613413))) (node (node (lf 918828891648401546) (lf 878307490117713936) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 792728653582860428) (lf 7527046284777389129752) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 59928551661581) (lf 113261777895476) (lf 59928551661581) (lf 59928551661581)) (node (lf 69826438324303) (lf 114362363281476) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 12013756563) (lf 918841537910636588) (lf 12013756563) (lf 12013756563)) (node (lf 3557187621) (lf 810742494416699420) (lf 3557187621) (lf 3557187621)) (node (lf 114912858284177) (lf 112163071557696) (lf 114912858284177) (lf 114912858284177)) (node (lf 8255332411) (lf 9002866889763781591090) (lf 8255332411) (lf 8255332411))) (node (node (lf 12550627467) (lf 1144026468625399884) (lf 12550627467) (lf 12550627467)) (node (lf 138001528610987) (lf 7822230222052832739358) (lf 138001528610987) (lf 138001528610987)) (node (lf 1007643) (lf 6567788562548890320904) (lf 1007643) (lf 1007643)) (lf 3408145)))) (node (node (node (node (lf 1597575) (lf 3473695) (lf 1597575) (lf 1597575)) (node (lf 104464276209806) (lf 5829855753602429288464) (lf 104464276209806) (lf 104464276209806)) (node (lf 34638576148511) (lf 109961766567966) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101305045) (lf 96766418878476) (lf 15101305045) (lf 15101305045))) (node (node (lf 110512261111941) (lf 3408225) (lf 110512261111941) (lf 110512261111941)) (node (lf 128104447402149) (lf 9298077826646756917264) (lf 128104447402149) (lf 128104447402149)) (node (lf 1646665) (lf 100067101294636) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266164902) (lf 104464611000356) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 711647915559436422) (lf 1135014318682636312) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 4228177935) (lf 7822257240352062128152) (lf 4228177935) (lf 4228177935)) (node (lf 130306960629901) (lf 105565330604086) (lf 130306960629901) (lf 130306960629901)) (node (lf 1126035163149394098) (lf 8560081973902582349860) (lf 1126035163149394098) (lf 1126035163149394098))) (node (node (lf 954862087049461892) (lf 1144021519816441908) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4228309043) (lf 918836583665713180) (lf 4228309043) (lf 4228309043)) (node (lf 134705007206549) (lf 139651399532616) (lf 134705007206549) (lf 134705007206549)) (lf 16980599021))) (node (node (node (lf 9463472261) (lf 3277113) (lf 9463472261) (lf 9463472261)) (node (lf 99517413531813) (lf 837748699420655632) (lf 99517413531813) (lf 99517413531813)) (node (lf 140200551866551) (lf 7084360464600666636328) (lf 140200551866551) (lf 140200551866551)) (node (lf 942187) (lf 8707628891700623392780) (lf 942187) (lf 942187))) (node (node (lf 9597722763) (lf 3285391) (lf 9597722763) (lf 9597722763)) (node (lf 129205167038635) (lf 864774695634042904) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912455614601) (lf 139649520484396) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040960235) (lf 104465013653546) (lf 16040960235) (lf 16040960235))) (node (node (lf 44533509398537) (lf 810737553727979550) (lf 44533509398537) (lf 44533509398537)) (node (lf 106114751766697) (lf 113259898847256) (lf 106114751766697) (lf 106114751766697)) (node (lf 114912858267791) (lf 9371954895824997842998) (lf 114912858267791) (lf 114912858267791)) (node (lf 134705544077493) (lf 104464745218086) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 12282159251) (lf 12482797626) (lf 12282159251) (lf 12282159251)) (node (lf 9076653868811560468630) (lf 15033171996) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777815) (lf 139652204838996) (lf 1777815) (lf 1777815)) (lf 17114783935))) (node (node (node (lf 11208302727) (lf 3342661) (lf 11208302727) (lf 11208302727)) (node (lf 127005875314855) (lf 9297915697060171284496) (lf 127005875314855) (lf 127005875314855)) (node (lf 1630403) (lf 8264979106917989695528) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 1163278) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 42334217805837) (lf 3383707) (lf 42334217805837) (lf 42334217805837)) (node (lf 59926672416781) (lf 9297870665461944008728) (lf 59926672416781) (lf 59926672416781)) (node (lf 15772262603) (lf 7527136372163099492404) (lf 15772262603) (lf 15772262603)) (node (lf 130307900154029) (lf 1605700) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 792713258540826760) (lf 954870334661230632) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 133602945179827) (lf 1008893184392282140) (lf 133602945179827) (lf 133602945179827)) (node (lf 44535523123217) (lf 9371900854828492554298) (lf 44535523123217) (lf 44535523123217)) (node (lf 1144050111280365750) (lf 97868346441776) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 118757524668552) (lf 1144021520621748288) (lf 118757524668552) (lf 118757524668552)) (node (lf 335897) (lf 9371702681051725103134) (lf 335897) (lf 335897)) (node (lf 15101272277) (lf 1114120) (lf 15101272277) (lf 15101272277)) (lf 3285391))) (node (node (node (lf 79791760533807327459983364) (lf 3375445) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 2751782921) (lf 7084369458605781860368) (lf 2751782921) (lf 2751782921)) (node (lf 8412670172896167502018) (lf 9298113868637915480104) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443547813) (lf 1212436) (lf 16443547813) (lf 16443547813))) (node (node (lf 17043571204107) (lf 1144021517400522768) (lf 17043571204107) (lf 17043571204107)) (node (lf 1062944631225090188) (lf 6715425574329711493144) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100344827939107644646129676) (lf 9298167918430513791028) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8523735119) (lf 127557308317776) (lf 8523735119) (lf 8523735119))) (node (node (lf 29139004497941) (lf 11543273516) (lf 29139004497941) (lf 29139004497941)) (node (lf 64324987412517) (lf 1144008871808172060) (lf 64324987412517) (lf 64324987412517)) (node (lf 123709085556881) (lf 116561118134336) (lf 123709085556881) (lf 123709085556881)) (node (lf 16980599019) (lf 130854635290686) (lf 16980599019) (lf 16980599019))) (node (node (lf 10478164980977407000588) (lf 14227767331) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1126004372998078634) (lf 9371756724247253647390) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1810587) (lf 7674611221371986198536) (lf 1810587) (lf 1810587)) (lf 3227925)))) (node (node (node (node (lf 1335443) (lf 3227941) (lf 1335443) (lf 1335443)) (node (lf 319523) (lf 6715299469142098378768) (lf 319523) (lf 319523)) (node (lf 69823216705567) (lf 116558836432926) (lf 69823216705567) (lf 69823216705567)) (node (lf 16980353237) (lf 114358605185036) (lf 16980353237) (lf 16980353237))) (node (node (lf 110512261243017) (lf 3514795) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318121808009) (lf 9298113855443775946768) (lf 97318121808009) (lf 97318121808009)) (node (lf 57729259986953) (lf 9371783753541599313964) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047258153) (lf 130852890460196) (lf 7047258153) (lf 7047258153))) (node (node (lf 927828394321764486) (lf 100066497314844) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11142112670088564097038) (lf 9371783742546483036184) (lf 11142112670088564097038) (lf 11142112670088564097038)) (node (lf 8707854109071898132620) (lf 109963377180726) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8389566565) (lf 114360215797796) (lf 8389566565) (lf 8389566565))) (node (node (lf 2080579607) (lf 918841538581725238) (lf 2080579607) (lf 2080579607)) (node (lf 93696104730988573316399126) (lf 1135009369000722460) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1098999269854716052) (lf 138552156323916) (lf 1098999269854716052) (lf 1098999269854716052)) (lf 16980484317))) (node (node (node (lf 10000375941) (lf 3522875) (lf 10000375941) (lf 10000375941)) (node (lf 125906229469349) (lf 9663905808) (lf 125906229469349) (lf 125906229469349)) (node (lf 1144019871287689398) (lf 9371756729744811786280) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 1990885) (lf 107761535320076) (lf 1990885) (lf 1990885))) (node (node (lf 10403045515) (lf 3408249) (lf 10403045515) (lf 10403045515)) (node (lf 1053936882281627786) (lf 10200776728) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 128106595131529) (lf 8264961099116549947444) (lf 128106595131529) (lf 128106595131529)) (node (lf 16846282987) (lf 130853293113386) (lf 16846282987) (lf 16846282987))) (node (node (lf 10035389090457605750792) (lf 918841536971112478) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 105564995944616) (lf 9298113859841822457880) (lf 105564995944616) (lf 105564995944616)) (node (lf 131405532717199) (lf 7822284280641524072506) (lf 131405532717199) (lf 131405532717199)) (node (lf 1103514964915290292) (lf 8707800042780114944038) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 6715326495144419672198) (lf 1144021520219095098) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 532535) (lf 1144052852273938460) (lf 532535) (lf 532535)) (node (lf 135254427353238) (lf 9372081019704308629600) (lf 135254427353238) (lf 135254427353238)) (lf 17114833089))) (node (node (node (lf 13355835527) (lf 3457353) (lf 13355835527) (lf 13355835527)) (node (lf 1035927981128999074) (lf 6862963493724590800912) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 55531042054213) (lf 105564391079976) (lf 55531042054213) (lf 55531042054213)) (node (lf 7315693637) (lf 130851414065166) (lf 7315693637) (lf 7315693637))) (node (node (lf 112711552835723) (lf 3506559) (lf 112711552835723) (lf 112711552835723)) (node (lf 130304007577771) (lf 6862945483724127797272) (lf 130304007577771) (lf 130304007577771)) (node (lf 8634004080183119200394) (lf 9298023803242437673012) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 139104127393965) (lf 1949806) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 936845489248256136) (lf 11274616867) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 133603213631667) (lf 819747494782369820) (lf 133603213631667) (lf 133603213631667)) (node (lf 53331750395921) (lf 138550948364346) (lf 53331750395921) (lf 53331750395921)) (node (lf 1693418338862825560) (lf 127555160834096) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 1946378251) (lf 13423370312) (lf 1946378251) (lf 1946378251)) (node (lf 11584834533905444192282) (lf 7822194193255813709854) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15101272217) (lf 129751499767816) (lf 15101272217) (lf 15101272217)) (lf 3350935))) (node (node (node (lf 79791760605869320014209028) (lf 3490133) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 26940786647049) (lf 9371765723749927010320) (lf 26940786647049) (lf 26940786647049)) (node (lf 8412670172895966150788) (lf 138549740404776) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449944167) (lf 93468420816916) (lf 7449944167) (lf 7449944167))) (node (node (lf 43432789811215) (lf 819738698689306648) (lf 43432789811215) (lf 43432789811215)) (node (lf 3288686607) (lf 8264952076524132401176) (lf 3288686607) (lf 3288686607)) (node (lf 114912724082829) (lf 9372080995515052818484) (lf 114912724082829) (lf 114912724082829)) (node (lf 139654017663206) (lf 134155988795496) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 46732801187861) (lf 878301994975412276) (lf 46732801187861) (lf 46732801187861)) (node (lf 7852171285) (lf 1008905279020367900) (lf 7852171285) (lf 7852171285)) (node (lf 1008921229322190992) (lf 9371954901322555981888) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 17114816699) (lf 129757942218856) (lf 17114816699) (lf 17114816699))) (node (node (lf 1279072873654419468) (lf 1135023667417153620) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 9224227823600260169882) (lf 8264961087021922041886) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 137453719077018) (lf 114358336749576) (lf 137453719077018) (lf 137453719077018)) (lf 3408153))))) (node (node (node (node (node (lf 1138821) (lf 3440925) (lf 1138821) (lf 1138821)) (node (lf 1288063580368977934) (lf 1144037463741677664) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 69823350956091) (lf 8264979101420431556638) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510321693) (lf 78074720927756) (lf 6510321693) (lf 6510321693))) (node (node (lf 110511187370119) (lf 3490135) (lf 110511187370119) (lf 110511187370119)) (node (lf 3288670217) (lf 7379562399781945344016) (lf 3288670217) (lf 3288670217)) (node (lf 13893181639) (lf 7527082324569524437036) (lf 13893181639) (lf 13893181639)) (node (lf 16577798375) (lf 134150351650836) (lf 16577798375) (lf 16577798375))) (node (node (lf 87420906365067) (lf 918841536568459288) (lf 87420906365067) (lf 87420906365067)) (node (lf 7449485327) (lf 7084369463003828371480) (lf 7449485327) (lf 7449485327)) (node (lf 130306155323589) (lf 102266795671606) (lf 130306155323589) (lf 130306155323589)) (node (lf 7852679219) (lf 91270471270436) (lf 7852679219) (lf 7852679219))) (node (node (lf 99516071190661) (lf 1008905283517022260) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702322458773) (lf 864791188308672540) (lf 134702322458773) (lf 134702322458773)) (node (lf 12544308438262711230532) (lf 8265096218100487585864) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 14020088513050675347548))) (node (node (node (lf 2483101701) (lf 3424553) (lf 2483101701) (lf 2483101701)) (node (lf 1466531) (lf 9297843639466133225488) (lf 1466531) (lf 1466531)) (node (lf 106115691405495) (lf 9371954882630858309662) (lf 106115691405495) (lf 106115691405495)) (node (lf 193520556802136) (lf 6272631652368769122316) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 7379454317793767399558) (lf 3178857) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1044928033423917192) (lf 139647641436176) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 99135754527527676485877828) (lf 9371864818334892130348) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 128108541542600) (lf 114360350015526) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 44531361898509) (lf 116559171977244) (lf 44531361898509) (lf 44531361898509)) (node (lf 3288703017) (lf 7822320290746845429784) (lf 3288703017) (lf 3288703017)) (node (lf 12322920481182758551622) (lf 9298086854736732602422) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 68727329169461) (lf 93469628776486) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 3691241495) (lf 12214362166) (lf 3691241495) (lf 3691241495)) (node (lf 105015642742935) (lf 1008916274136809500) (lf 105015642742935) (lf 105015642742935)) (node (lf 729111) (lf 123159127523406) (lf 729111) (lf 729111)) (lf 1720444884832075838))) (node (node (node (lf 13221798021) (lf 3506497) (lf 13221798021) (lf 13221798021)) (node (lf 8412490009117514285188) (lf 6715326490739862650896) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362592305) (lf 7822239234749645635624) (lf 4362592305) (lf 4362592305)) (node (lf 1892547) (lf 134149814779916) (lf 1892547) (lf 1892547))) (node (node (lf 7453250302387237781643) (lf 3375485) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941055131661) (lf 6641539518842936737816) (lf 26941055131661) (lf 26941055131661)) (node (lf 8560262138234951729288) (lf 7527109350565335220276) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9224444023324234301610) (lf 130853695766576) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 97316511015049) (lf 13087522846) (lf 97316511015049) (lf 97316511015049)) (node (lf 32439284441139) (lf 138548666662936) (lf 32439284441139) (lf 32439284441139)) (node (lf 1071971074416623758) (lf 8265060181606887161914) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 974903) (lf 104465013653546) (lf 974903) (lf 974903))) (node (node (lf 84122774184073) (lf 1008911880586788928) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362510361) (lf 7379454321087469649950) (lf 4362510361) (lf 4362510361)) (node (lf 5973385241) (lf 7674476113383164837896) (lf 5973385241) (lf 5973385241)) (lf 139654889996480))) (node (node (node (lf 13745036271623) (lf 3359055) (lf 13745036271623) (lf 13745036271623)) (node (lf 26940786663461) (lf 9371720687753653223440) (lf 26940786663461) (lf 26940786663461)) (node (lf 97926681115943859833552900) (lf 9298077839840896450600) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443580645) (lf 96766553096206) (lf 16443580645) (lf 16443580645))) (node (node (lf 774698310208405636) (lf 878300893047848976) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130304007577765) (lf 6641602569237720039448) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928820162629) (lf 7822338320538517733428) (lf 59928820162629) (lf 59928820162629)) (node (lf 9298226494919463764140) (lf 129755123646526) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10403094675) (lf 1135014319756378152) (lf 10403094675) (lf 10403094675)) (node (lf 8929061900174174208146) (lf 11274616860) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 123709085573325) (lf 8265042170506912530496) (lf 123709085573325) (lf 123709085573325)) (node (lf 8523833459) (lf 129754318340146) (lf 8523833459) (lf 8523833459))) (node (node (lf 10671579275) (lf 1008918479804039244) (lf 10671579275) (lf 10671579275)) (node (lf 94905178124557991190806554) (lf 6862999530218191224862) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 761883) (lf 8560027915313891016712) (lf 761883) (lf 761883)) (lf 3244301)))) (node (node (node (node (lf 1138823) (lf 3359007) (lf 1138823) (lf 1138823)) (node (lf 105014031999119) (lf 17047249022) (lf 105014031999119) (lf 105014031999119)) (node (lf 8523358271) (lf 7822284265248361283614) (lf 8523358271) (lf 8523358271)) (node (lf 8389369933) (lf 7674512144379207122956) (lf 8389369933) (lf 8389369933))) (node (node (lf 110510650499205) (lf 3539291) (lf 110510650499205) (lf 110510650499205)) (node (lf 89464347790445215167578120) (lf 109960827043856) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 13893165191) (lf 9371756731943835041836) (lf 13893165191) (lf 13893165191)) (node (lf 16040911015) (lf 93469494558756) (lf 16040911015) (lf 16040911015))) (node (node (lf 113810124972175) (lf 10939990040) (lf 113810124972175) (lf 113810124972175)) (node (lf 4228210703) (lf 9297978751853001097240) (lf 4228210703) (lf 4228210703)) (node (lf 130306155323533) (lf 7527136373262611120182) (lf 130306155323533) (lf 130306155323533)) (node (lf 16443662515) (lf 93469494558756) (lf 16443662515) (lf 16443662515))) (node (node (lf 810731505810817156) (lf 12080144436) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1098977826827436180) (lf 12214255644) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 121510599237781) (lf 123158724870216) (lf 121510599237781) (lf 121510599237781)) (lf 14020088513050675347548))) (node (node (node (lf 4630618117) (lf 3277107) (lf 4630618117) (lf 4630618117)) (node (lf 88255274378863047984037892) (lf 774698303697944592) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 140200686117047) (lf 94569274638376) (lf 140200686117047) (lf 140200686117047)) (node (lf 15101272273) (lf 7674593209172499939340) (lf 15101272273) (lf 15101272273))) (node (node (lf 1812062219) (lf 3244397) (lf 1812062219) (lf 1812062219)) (node (lf 3959791659) (lf 774702701744455704) (lf 3959791659) (lf 3959791659)) (node (lf 99135754527527676485861384) (lf 123156845821996) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7315742763) (lf 96768432144426) (lf 7315742763) (lf 7315742763))) (node (node (lf 26939175837705) (lf 1597468) (lf 26939175837705) (lf 26939175837705)) (node (lf 3288670225) (lf 112160387203096) (lf 3288670225) (lf 3288670225)) (node (lf 12322920480632667160590) (lf 9371900852629469298742) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 139104664461525) (lf 7674638259462424887334) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10268893319) (lf 1008913531397734458) (lf 10268893319) (lf 10268893319)) (node (lf 1107989974220161174) (lf 13690830876) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1540295949652901910) (lf 9298167936022699835476) (lf 1540295949652901910) (lf 1540295949652901910)) (lf 17114816751))) (node (node (node (lf 4764852231) (lf 3195205) (lf 4764852231) (lf 4764852231)) (node (lf 3691323431) (lf 6862945479326081286160) (lf 3691323431) (lf 3691323431)) (node (lf 565315) (lf 9371765736944066543656) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 91268994875406) (lf 1925283) (lf 1925283))) (node (node (lf 24740957921293) (lf 3506557) (lf 24740957921293) (lf 24740957921293)) (node (lf 59926403964941) (lf 7379409281792660979736) (lf 59926403964941) (lf 59926403964941)) (node (lf 5302231115) (lf 9297996781644673400884) (lf 5302231115) (lf 5302231115)) (node (lf 110016824868412175078228012) (lf 114361155321906) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 114908697043081) (lf 1144021518340046878) (lf 114908697043081) (lf 114908697043081)) (node (lf 92487031301390908245950482) (lf 774706000279355420) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 53331750412365) (lf 9298086856935755857978) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114783975) (lf 129753781469226) (lf 17114783975) (lf 17114783975))) (node (node (lf 118757524684948) (lf 12885450816) (lf 118757524684948) (lf 118757524684948)) (node (lf 434201) (lf 8264898036627138740254) (lf 434201) (lf 434201)) (node (lf 729161) (lf 91268592222216) (lf 729161) (lf 729161)) (lf 3162371))) (node (node (node (lf 40133852274697) (lf 3539279) (lf 40133852274697) (lf 40133852274697)) (node (lf 3288670247) (lf 98965710602256) (lf 3288670247) (lf 3288670247)) (node (lf 117111478853765) (lf 9298086847040151207976) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676933) (lf 130851414065166) (lf 15906676933) (lf 15906676933))) (node (node (lf 918828891447050372) (lf 10939924496) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1062946280693907620) (lf 8264916047727113371672) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 100344827939109294114947140) (lf 8265096207105371308084) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449960527) (lf 127556503011396) (lf 7449960527) (lf 7449960527))) (node (node (lf 801725406134829203) (lf 1008913530458210348) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 3557187605) (lf 837764092583575580) (lf 3557187605) (lf 3557187605)) (node (lf 123709085573265) (lf 7822347334334842257472) (lf 123709085573265) (lf 123709085573265)) (node (lf 8255266875) (lf 114361960628286) (lf 8255266875) (lf 8255266875))) (node (node (lf 837756402512576650) (lf 13826023502) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 102816351084699) (lf 8264952079822667284510) (lf 102816351084699) (lf 102816351084699)) (node (lf 1558312547454107674) (lf 91268592222216) (lf 1558312547454107674) (lf 1558312547454107674)) (lf 3457297)))) (node (node (node (node (lf 1204363) (lf 3490079) (lf 1204363) (lf 1204363)) (node (lf 104464276177038) (lf 6198790635077291409424) (lf 104464276177038) (lf 104464276177038)) (node (lf 69823216705591) (lf 112160789856286) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101305037) (lf 1146892) (lf 15101305037) (lf 15101305037))) (node (node (lf 92919001391241) (lf 3440993) (lf 92919001391241) (lf 92919001391241)) (node (lf 97318121824393) (lf 113259361976336) (lf 97318121824393) (lf 97318121824393)) (node (lf 57729259987013) (lf 9371765739143089799212) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908841) (lf 114360215797796) (lf 1908841) (lf 1908841))) (node (node (lf 7600770206283894702214) (lf 107212987154460) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 7449600039) (lf 8264979098121896673304) (lf 7449600039) (lf 7449600039)) (node (lf 8707854109071898132676) (lf 9298023804341949300790) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2007157) (lf 8707655926492527198244) (lf 2007157) (lf 2007157))) (node (node (lf 954862087250813060) (lf 837769597188259894) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 3691405351) (lf 954865381221548060) (lf 3691405351) (lf 3691405351)) (node (lf 134704470204565) (lf 113263388508236) (lf 134704470204565) (lf 134704470204565)) (lf 139105067245805))) (node (node (node (lf 10000343173) (lf 3359035) (lf 10000343173) (lf 10000343173)) (node (lf 95119098552453) (lf 864770297587531792) (lf 95119098552453) (lf 95119098552453)) (node (lf 140200551866527) (lf 8264952085320225423400) (lf 140200551866527) (lf 140200551866527)) (node (lf 106994141370981130044981282) (lf 96766418878476) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10403029131) (lf 3482023) (lf 10403029131) (lf 10403029131)) (node (lf 129205167022219) (lf 918817891967795224) (lf 129205167022219) (lf 129205167022219)) (node (lf 128106595147913) (lf 9372080991117006307372) (lf 128106595147913) (lf 128106595147913)) (node (lf 16846266603) (lf 107763548586026) (lf 16846266603) (lf 16846266603))) (node (node (lf 10035244958226898321416) (lf 878300893987373086) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 97318390276241) (lf 9371873814539030609944) (lf 97318390276241) (lf 97318390276241)) (node (lf 131405666967695) (lf 138550679928886) (lf 131405666967695) (lf 131405666967695)) (node (lf 1135041812513980628) (lf 127554489745446) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10671546503) (lf 13087752250) (lf 10671546503) (lf 10671546503)) (node (lf 4362526773) (lf 1144037459110920220) (lf 4362526773) (lf 4362526773)) (node (lf 2023623) (lf 9372081013107238862932) (lf 2023623) (lf 2023623)) (lf 17114718399))) (node (node (node (lf 13355786375) (lf 3375433) (lf 13355786375) (lf 13355786375)) (node (lf 127004935774343) (lf 9371702673355143708688) (lf 127004935774343) (lf 127004935774343)) (node (lf 1663171) (lf 102265856147496) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 104463134605326) (lf 7315726437) (lf 7315726437))) (node (node (lf 81000834017446539126980612) (lf 3408255) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 59926403915789) (lf 9371657641756916432920) (lf 59926403915789) (lf 59926403915789)) (node (lf 13758980235) (lf 7822284277342989189172) (lf 13758980235) (lf 13758980235)) (node (lf 139104127590605) (lf 1704016) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 936828446616682632) (lf 1008898681950502947) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 102816485367955) (lf 10603446300) (lf 102816485367955) (lf 102816485367955)) (node (lf 53331750412305) (lf 123157785346106) (lf 53331750412305) (lf 53331750412305)) (node (lf 974965) (lf 104465416306736) (lf 974965) (lf 974965))) (node (node (lf 1269787) (lf 918844288233209928) (lf 1269787) (lf 1269787)) (node (lf 11511056562061215858712) (lf 6641602572536254922782) (lf 11511056562061215858712) (lf 11511056562061215858712)) (node (lf 14564368585) (lf 104462731952136) (lf 14564368585) (lf 14564368585)) (lf 3293443))) (node (node (node (lf 79791760605864921497911300) (lf 3391829) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7046766631) (lf 8264961079325340647440) (lf 7046766631) (lf 7046766631)) (node (lf 7822338331541218279556) (lf 123156577386536) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15369543845) (lf 129752305074196) (lf 15369543845) (lf 15369543845))) (node (node (lf 1140973579) (lf 107212584484888) (lf 1140973579) (lf 1140973579)) (node (lf 1062946280693858444) (lf 6862999526919656341528) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 100344827939109294114897932) (lf 9371954894725486215220) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 140203773485263) (lf 129756331606096) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 46731190542357) (lf 13087637548) (lf 46731190542357) (lf 46731190542357)) (node (lf 64324987412501) (lf 819754091852234780) (lf 64324987412501) (lf 64324987412501)) (node (lf 123709085524113) (lf 9298113881832055013440) (lf 123709085524113) (lf 123709085524113)) (node (lf 16980598971) (lf 134153170223166) (lf 16980598971) (lf 16980598971))) (node (node (lf 1279072873654468628) (lf 14228414548) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1126004372998078618) (lf 6863008537417445982238) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 2056395) (lf 96766150443016) (lf 2056395) (lf 2056395)) (lf 3293461)))) (node (node (node (node (lf 1597587) (lf 3309861) (lf 1597587) (lf 1597587)) (node (lf 417827) (lf 6862873421732043227152) (lf 417827) (lf 417827)) (node (lf 4228309023) (lf 9298113863140357341214) (lf 4228309023) (lf 4228309023)) (node (lf 16980353229) (lf 127552744914956) (lf 16980353229) (lf 16980353229))) (node (node (lf 6198790635083801870468) (lf 3539297) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104984289445) (lf 123154966773776) (lf 128104984289445) (lf 128104984289445)) (node (lf 57729796874309) (lf 105564659515436) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047028777) (lf 93469628776486) (lf 7047028777) (lf 7047028777))) (node (node (lf 927828394254614662) (lf 107214597963804) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 11142328850567661961254) (lf 7822284261949826400280) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 8707854107422429315212) (lf 9298059833138968330294) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8389566549) (lf 127554355527716) (lf 8389566549) (lf 8389566549))) (node (node (lf 1677910023) (lf 954870335600754742) (lf 1677910023) (lf 1677910023)) (node (lf 105015642841255) (lf 1144016568389681180) (lf 105015642841255) (lf 105015642841255)) (node (lf 1098997070629994644) (lf 139651667968076) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 1139548161054703836))) (node (node (node (lf 11074117765) (lf 3350935) (lf 11074117765) (lf 11074117765)) (node (lf 99517413499013) (lf 1134986279256293392) (lf 99517413499013) (lf 99517413499013)) (node (lf 1144019871287689374) (lf 6863008542915004121128) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1876163) (lf 114358605185036) (lf 1876163) (lf 1876163))) (node (node (lf 11476787339) (lf 3424633) (lf 11476787339) (lf 11476787339)) (node (lf 8633913990596238000266) (lf 1134990677302804504) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128107132035209) (lf 100067638165556) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040943819) (lf 1441840) (lf 16040943819) (lf 16040943819))) (node (node (lf 10035389090457605734408) (lf 1008913529518686238) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 97318323159184) (lf 9371900836136794882072) (lf 97318323159184) (lf 97318323159184)) (node (lf 131405532684431) (lf 8265006138411358617658) (lf 131405532684431) (lf 131405532684431)) (node (lf 9298262528114529304756) (lf 96768432144426) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1253401) (lf 900827140743299136) (lf 1253401) (lf 1253401)) (node (lf 3691323417) (lf 6641584558137745408030) (lf 3691323417) (lf 3691323417)) (node (lf 1777753) (lf 139654889193596) (lf 1777753) (lf 1777753)) (lf 17114603713))) (node (node (node (lf 11208417415) (lf 3342667) (lf 11208417415) (lf 11208417415)) (node (lf 1035920284480454790) (lf 7379472327789397770256) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 46734143692805) (lf 8265042157312772997160) (lf 46734143692805) (lf 46734143692805)) (node (lf 7315693605) (lf 134149948997646) (lf 7315693605) (lf 7315693605))) (node (node (lf 95117487743109) (lf 3539327) (lf 95117487743109) (lf 95117487743109)) (node (lf 95119232770189) (lf 8264898033328603856920) (lf 95119232770189) (lf 95119232770189)) (node (lf 1679437) (lf 9371810779537410097204) (lf 1679437) (lf 1679437)) (node (lf 1135037413930598604) (lf 1998964) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 936845489248239752) (lf 11275624488) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 133602945163411) (lf 837761893560287260) (lf 133602945163411) (lf 133602945163411)) (node (lf 53331750363153) (lf 139650460008506) (lf 53331750363153) (lf 53331750363153)) (node (lf 2056315) (lf 129754184122416) (lf 2056315) (lf 2056315))) (node (node (lf 3959660571) (lf 1135017070347386952) (lf 3959660571) (lf 3959660571)) (node (lf 11585104751532957909034) (lf 8264916051025648255006) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 14564270233) (lf 130851011411976) (lf 14564270233) (lf 14564270233)) (lf 3547567))) (node (node (node (lf 84122371432583) (lf 3539285) (lf 84122371432583) (lf 84122371432583)) (node (lf 57727649128485) (lf 8264979093723850162192) (lf 57727649128485) (lf 57727649128485)) (node (lf 1630279) (lf 139649252048936) (lf 1630279) (lf 1630279)) (node (lf 7047274567) (lf 96766955749396) (lf 7047274567) (lf 7047274567))) (node (node (lf 5301739535) (lf 819738699561877528) (lf 5301739535) (lf 5301739535)) (node (lf 7449485355) (lf 98966247473176) (lf 7449485355) (lf 7449485355)) (node (lf 130305886871749) (lf 7084387493895012302902) (lf 130305886871749) (lf 130305886871749)) (node (lf 131407344877774) (lf 130857722298476) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 83418980840614172431630340) (lf 837768497676632116) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 64324987297813) (lf 12080021532) (lf 64324987297813) (lf 64324987297813)) (node (lf 1008921229322158224) (lf 138551351017536) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16846315707) (lf 134155988795496) (lf 16846315707) (lf 16846315707))) (node (node (lf 1302559) (lf 1144030866671910996) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 100066161770526) (lf 1564735) (lf 1564735)) (node (lf 1810525) (lf 127552476479496) (lf 1810525) (lf 1810525)) (lf 3424537))))))
set_option maxRecDepth 524288 in
private def p44278 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44de21690e7210244d60f28020a2671d8488dd11b1f2544c62e4855f0c4944be2dd912d88523e6a87bc6072195226e420884711aa2274407889b21ee080a895c181004144a6865819d113e080c40cc84b1031449e76f912586f63a4a891c6170aea18c2890c4210f49447e44b911d91821ffa88dc871219d424e84988d2a1d3078c312889311aa067420c90e8a1d743ac40751198a6e1bfa88bc77b0ef2195286dc7790e293d8640b90db08910c4e1898f60a22b1df421b87b8a227043c2a151118c361672887c4690b3144362b484d30a313abe7638eaf061a3a82885c8472213425c10251078cca1b82882c0c903f1440e0fc80c902a9440644e889aa1ff05a41b050fd83be07da054c1d9033a422c10140a7814e001405450fb8662112287cc0fb040d43de2d38626a1eb01bc25450f382ee4282878c35107e543be3b2878aa1db0d441fb50eb91aa224a874c80f0405439e21690e58372084a871c62711262354870c80f11a6428a852c6132149437e44e880b03ed43760f381070421436e44e884690ef42a443b50d99126435e46a88d29de33f6c77850d586a20eba869c12303e943460f48f9b07ee06cc0dc8364a19f1d2421187a4a19b10cc0dc8f9aa14b104485250cb8b9a189a864c765218f069c1a3841507c220e44658811040543163a490aca187121c26448c991962322860cfd50b1542fe20281e3040542f646688790b1542ee44a8f96a17321f444e88cf0f1542de43b88cb10b142d67e08f9690f3230443c50b38b8242c62c590af9faa3e5a856c761211a42ae3d288c92153232c46b50a790ee232c3fe50a58ec2423446488cb1022235c851cfb9040542862c5909f90f2230440381f6a13b1e2c3138fc19f82232284dc1b1039d426638b878aa12f227440b50959f8607da402c8cb1009424e46a8840a12306c4847c751075d42363b0878aa11707dc844c80f210f23544015085835a3e6a841c481095142060f38212845f00cc117507f8c3611a42cd507d89b63ec283dc0b920151a4634986910b7941e636086fca08f088c3499046a0ef192c327816d06cd41d6327864300aa097a839c03d01dd41c605c80e6a0df19cc2cb8740a0db1994354506b8cce1aa2820c68b208141a682a82ec81e3030c2fe40ed81da001c07850678d760aea830c22720c141963398738a0c71ad417a506182d20e14808505f8c2a167282ec0bf0579416e22784ed08cd214e4488852a0b3208c40d50578c7a192c37150558a0614542fe46cf8d5e1b3a829c48b00414146322863d0d5137d617e8df4a09f089c321864b04c600441b4504d844e003c00b82630c8a0da2825c5d70b79412602285970329411e03082609fb701147ed50458d6a1b82821c1ed03d60082820c05b04c540fe0b4818ea07b192c37e47cf8f9e000a81dc05b057a190c131503983d60fda81bc6710dc140d636185fc905b175c2ce44ff8a2213fc2fe4801918620b23efc7df100140ce671869f187111f6229847ca06301842de502f80b6097a459c25b04ba003c32182c08fbb1f7445948239186208a816c221008e19dc124502b8d0a1aa2814c45500ba14fc3468492a04f1b7c812c6b70d7217f2811c6550042096432a80210ea640860dd83b2a03f005c1598366a03b088433a870f049600241b2501b8e1e1ce2458c2910442406412386390c7622c280cc005000e097c32182bca02f1a2c354482f8d760af23eac7d5105d405622980470cee11e23fbc453008e19dc23d47d982fe1f643fb50138d761b8a458c25f001e0af2290c5b50765146e29085f10a351fa645888910fd122b645686cca0231c3c1b348af8442011c33b8246903b22bc45c881c8467197c0188232a01f1b1406282bea01b02fc805c6c105791ba630a85d50c611b96372863b0dd140263f5900791aa203a802c6851f3d400e33486a6823b16bc40988c11109046e08d800f0239400638783830e793ffe8008fff1526153454b5001951e360c2a88d849fff156c2aa8d969ffb31f47fdc71f18e53fe615482a30cd61a9a7fbc0c50bf93fd638786670e6d3fce06085fc9fe302fc35d82c08e0b1a3c35a87048d5b1ab460a485d916e21727f7c5db0aee18c2356c69f17a11aae35686390d553fb62ea85bc84cf09cc1338de69fd7159c7f4c4d30a853f9e05c82db01cd3f9636086fe9fc71b0c15e4fe187f63f7e3c0877f0ca93f767d182190997079c01044c5899616c42624fdb88a6165c339847c8d7b1afc35e85fc9fb3177c0e84fd78bbe074a7eac8951fa7232c43b4fd183ce031a7e7c60d0b123f360fa8fcb90f23f2646088069f8f181c0fa8fc58c4a3f0e4028fc1919622527dfc4cf09e13ef61108223054d3eee0c581d09f7316b43d24fb7890e134c2b285429f6b15ac7d9c4870a8d3ec62438faf8ad6150a7d6c7770f3d3eae3be871306cd3ea66f582771bf11c0e36082c08e031c0c32187009f4f078c3b582051f4b1e94438c817113a23720eac1df07c1072e0ea85b503950fd642788c510e10fce1fa85fb07e53e8e0d981e504313e8637b81189f3f199c3534f9d8da21b5c32a4f9983b23e62369c6d30db219527cdc1e904253e662058f929f2f170430086269f2b084c0f2818e9f27069c1014f918c0615742784f8f816e02ec2fe4f8d8c9e18ec021824a9f1705a41b24f89843608ba7c3c03d01d1) (q (ReplayFast.packedGroup 6 0x87c1a54463889e118a232c44f08c9119e2278466845b086c1164231843608c2115c21b045520f6425883c910f2274443485f913a217a405c89d10151f4645c87d08feb22e43fa4889918a2222427c8c5109d219645b88648fdf22dc3f745af918216ba413c8c1104d221646088be9107232c44148639196218a41fc8d5110920de46a88369053235441444d1907e134242ac83f10a921ce44888728fc722443f14835916a20d231bc8c30c6d1f3e46187ce8c6f228431b488b914a18da444c8a30c6d17be44785ee910f22342f74885911217ba441c88b0bdd16be44285ae90bf221c2d747db910616ba268c85f09a1000e3ed80028fa71f4c00147d18fa2000a934c7451f931dac0f18fc884a31a0410ec21d04a1499e2e68624a4cb0fa415d864b0572498e00b8366a21f175c30d910ea4c306b410951bd8c3a46f290ac5df242943fe11390fea083088c820505d844a4172817c223205d41ee112907a9fe308947f850018cea4002808c227202140761c1901ca4bf1a3c7f24fe3844a3f8a7d5c2271f551c0e11287028497088412542498442092223ac45308e911ee229847a848b088412242478442091a121c22104850986111826084c7088c13142b9844a0ae212fc22304bd0976111825c84b7088c12d44dd88ae137223bc45308ed11e622984788927115424942c1844a0b0215dc22505750afe11282be857b089415e4367844e0d9a1b4c22706d10d96113836486c3089c1b04363844e0d8a7c5c2271f1549162ed9244a34f10cc8d350db8e96436a807c225201d22c616c88b0a4bb06ac0e652058ab6481292dc4890b79496610092578bd614a292ac4870ada1322929c4d30a39494686e8020a49f10e487251bd8e5e46f2926c4870b79492e210914ea49345ac4085247839e074c0c1916ea17b1c9c85e52458c2e15c431852438c2643f291dc727247549060ec9132a17b184c85e523f90fa233a85ec78b02fa42f285bd0b7094d48f6083810b004146ae2e98613235548ee30991f0a47306b48a4523783b2456291ac5b9099148ce3b2916ca36f06748db5231884a4612917c6170ace145a916c351071148ae45e875ca453062c8c15227833a080a912c60d02ee43f2911caf102ee32aa870c22121c148860b8859ca43f327c1e88c2ea43b05c40e7521b908211223bac7750ee6195290cc5690a2d485e2fa85fb0f3d216e460885a901b212c4065215835a02640e648d391aa234c3d2521391aa234c90750a18c1a170c850520f8ed6105c3a487a4a1531d249078839a34242a441c52118c0e1dac871c1df083a169687185a70b4a4612907c76b082e452a906c0d11c39482e0f284caa413172c3b5841d21c5444e243856d2225481e197824f1d41481634f807108b612ba8ddc5d9237546863b591a0a407038401051af8e8a1dac8d7520181a207e28ffc805108547f634f8ca2a3f7120425651f98c2246628fbc60d214147d6110838aa3e71e6428d51f182fa42828f7c043032147b60be81f6a3d717d43cf51d5871647541c651e986ee07da8f3c8310faf000c44887d6a37f10d48df51e58c0e076489451bb8e6646ea8f1c3f323c307b4805c2252015458e30e9162a3bf07b48eec4d70bf9476e1a8838aa3b3108c7c951d782e2162a8eac043048d474e0b880c903e947462dc81cca39f20143f6487d913a21f23f8c84b0fe1473602e811890cf235443350ed8eee43b28e5cf8f239300d4073482f844a20ba8e3c171238b17b42f281f6a38717140be87250c1a162a8e0c69f0b9e01c42408555095946fe1a89090a37b11b42cc482d8c3a1ccc416500d8ea2403488a51bb8c3a451a8dcc1ad0422074c0e7810723713ea6798828d1f5146e60c0916e905722dc41551b78eca1d147e451b582ee07da8d9c33101f6442e8858448a3632324421500d8efa10d40f4900d234d3f2620e91848fff071430880d10ffe3f240fa51af8b96181c31391ad9126235446991a0902f1d848d1480f884a03ec407820711aa205c449889d0c4e23742f287a4a35705dc8be51a9831a061401051a7837246960f48218a3471c848b651a188361e928cfc1df227946762dc85b7075d466e30e879ea33303440fa519789a617f28cac5f90a3d464e0c18020a323061c010514f8c0a1d848a7480f901e234c10185ed0f49463e40181f8a31b05f430687252141462e20d8ed2875b0cfc22643ab875616ec1d651899016227446751878eca1c843c55141a2821d728c2cfa50405460e0d891818bb2073a8bfc5f30bea0fda8bec71f0b1545ee3dd843ea2f3184c2e9871f21e545de8498448a1cb17d48725175886a43528b9c0991fad45c67e988bca2df022c03f8020a15b1d14856516d8b964276302909ca2d7232c41c483391aa20ca8b4c6011f2e1c94860488191aa22042d751678e961d3c32a51658bda433a8b1c5d90b3921264258848a2c3236c436c8b710d945760ec915ca267108c899515f83b2172c8aec6070c4e456e44988d5101e456620f8f92a2af034471051558b96454e3038626a2a31d1c3b58417229f1e948a6d0d90c4d403680683f8a2970d1c0ea5149886e3e6a8a3c18b0b3945161a8838ca2873e3c01051418b5212b289fc761219d44f60ba81f6a2431d2489050e18cd60912843c1d90ec210740fb908721c144ee84388d2a27310b489b8051042d) (ReplayFast.packedGroup 6 0x1d143b591ad1f2d234e4698892a7fb22fc57553fb901620ea85dcfd52385065e40290ba8327065c0048192a7f315740688fc6a7ef1a2c13153f5833a076490453f3a4d64fc64648810a7df001c05053ed81f6228a869c19d03b2171c0bb860d214e162c43a887f200e20348698200a7d71efc5f153e991921e2a9f3d3b310054f9606880cb27c7118c9f0c85500054f7e01f80e6a7bb02fc01053db81120082448c0bf11214f6691b8ae88f0310b43c051e186a21df49cf875107e647843dc50378d7640da9ebd24327ab3f0c87b53d383b24564803889321ed4f46977852ca79f44740e253cd81720af29e5d165112532862ae855f19414f2601d847ca78f115c2fe53c58cea1cda9e1c10504014f060cc83aea77f161c22c8518a77b180431253bba1d63e5a9dcc8710f514ede0ce8761276b1d147d2524b8e92492a9d9d00726594ec62dd8218a1f3107c87c53af8d8a0af29d6c6c5018a0af286ac5b50b66109c86a53ab83c64ea620c8204a74f07a487651ef86a243b41c6838b02ce47ba9d2c03f04954e8e3a291a0a7431a8c3528654a73f0d449cec77d07ed4cae07e932b0a554e6e2f584f2a73303f409c539781fa08029cac1e30832489a9c9c85510414e4637c86f70ca94e3e3378478a71b00849c5c1e7022208429c4c1d923b14e1e0ec8202a52f124c2de5277834e49da27bc587252e13da9c2c58722e345c43ae4e1b81a2116c70d53839006401c4339331a66208029c0c0fb04094dfe3338f9f26fb191439c537b87c220f641e88d0a6f3135c28f5377a6b24dd67e18626a6e7440431353718e1a1ce29b7c1af01454db605a80e6a6d747148d153698efa1ee29b3c06503a54d960d881d2a6c7121c2a05361a1ba3eea9afc085035e07329aec895250720144649282a6b717a4279535983b207da9abc4cf107d4d562dd81cea6a717e428e51f1890247c29a8c6010b82156422d9290a69f0434010534d88f619bc28e534b80b6098a9a4d3010f3d22b631b88aca28301c434f9140a68f43ac3125345812e072a9a1c09703a54d060eb8218a67f0d7438a51d18b62474299ec749250d4cee2698548a67319dc23e4ff587123fd41c853378b76074a99ac86d11314cce0d681d2a66316ac294532f8a9e47c2996c41503c63e4a995c5eb04014ca6243857ca64f130c22c8588a64b1ad4371532380aa0a92990c80503e94ba606892e8a63f06740ec92faa63b10e4109531b81fa228a98cc6eb0f454c5e0208478a62b1c4c7c55313a47e1e1a96cd2d911b54c4629391610f454c3e83382aaa61b067407e81c5223a4962985c48101fa4c2c92c50a7a14e162a985c85b09594c2642d84a8a60f182c0bc87270b154c160dc875108720eba981c5d10e2e168422c875b095d4c062fb851ea5ff032428f52fd8ea210e43dc52fb81f6080297cc86510114bde43a887f21ae20343d185ed03e949de0f19276a5eb014405052f381424bc6008818ea5df21b440a52ed8eea17f28ebc71723ad4bae28b804108f54ba6308880510c607d42f584f0a5cf00f407352e59f3a135428b52e38e9a0d5438a52e18bd21e8a96fcf8f01d54b7604a846f0985459680390d722ca476296dc8d7119249aa3c0c1e906a2469c1fb83f30f02417296cc86d0a554b5e3b087450f453e9607d84251f4a081a3edc4c9098a11fc22c87db1fa6161a96ac03701414b4e00b818ea5a31f7c46f52cf8cce3e7c966c6450e6d49f60da927ca59702fc8055259902621ac92c52c98ed64b1e3a287a4a58b1bd43d452218e2e4882961c6bd0a7a1372960c4870a854afe3b887caa57b116c95252bb89ae146295cc745229d4ade24085288d2b1a5488b52b5807611da959c66d0dc140660dd9018a563425c10351f3a21e11a48f952af8c2605dc7e691aaa55b10948f252ab833a076410052a9a00e224c31352a78ec21e1a952c6010e3e3e5c951cfd50b0d4a86303862703b24a7e449900704014a768448200a53716b40e25299a2c2149a94bc86510f54306300872521814a56079852aa52714b48b087a6a5231624947cfd3112a189285bc60908b642dc2c4528d910e2372945c1b300414a263a292878ec21e92942c4370f914a0e8e2878a893316bc24c8588a50301940e2527f8e66168293ec35302dd49ee3398478a4f31bac3a0c4d30a811cee3a0863d0e7549de3b58415230949d6300871f218343043125273836605ba938c3ff043149be2d090150721222e3eb888aa4db19a423c526b8c2643ba933c5d302ee46ac853d0a7038940861299020a48f07b48d45231817203ba904c7450ec248c23f9c7cf0fe548160238677049547c62678526a36f0e0414a83b0a27b181c933513986a20eaa89bc5990b3a063423c50f3808a11e23e8c7d101ad43a6364851c89f713ec2fe47d18fa21f9a859d11f21ed421e0b89110a0cf00dc01d859aa0b706ec81dc0570b79407e021859ea03306d40104fbb8bb2491a7d3c60d23e123560dc9136919706e489c48c58c26421a461c60d21e523060f191b6917f078c90448b98b86481245bc5cd21d122d630090b29167172c8a848a58c2644f2451c41d1f4d08be331822e9143184c846489d844a22ca448c2252075223e112906684e3197482d426784e2099a446c019203d212e11290188467086c119434f8bb23eea10fc21f069d0d3610f834c8697))) (q (ReplayFast.packedGroup 6 0x564e02a809eab23190c15e558f8cd6091aac6c03f29f9562e31d8246ab1302e415c55878cd6561601f8246ab071a2c12e5581801e0af2abfc1e3244d0a8633582a12afb00e4123557b86a21102abcc39f071555de03b87e3103d1b8e32186e2aaeb1a3c12e5573830249f2ab8c05b04b555be01b80a2aadb015412f556b80aa096aab4c3fb0885559e091804b00e55596ab28bd5083e313aab2c42508422f025e5c0ff01f62f2a93bc74924ed558e12f80150ca955863b085a4aabf09641d8555d887e0eba871c6130eca438aaadc29700aa1c26347825e83c3013410e41638e12058c0f09184aab31e143e155578daa1952aaac0b5022d554e05f8702aaa3076430381f4aa9f155c636554d8e8a228aaa5c5cb0c554ef62e093bcaa931a3c8175547805a08aaaa2c3791e49550e20d842517b555061e08c94837b071c0de553f8716165c1c4553d80c2016c2a1553b8d760b7482e55398cbe54dc40ec81d0d99446635a868f223154de0168f88aa6b21543f255338bba448aa98c6f50f4d54be24085530a5154b62ee81ceaa571c3c1b254c1806a0504a604d97aa56360c2a98d96aa57153c2ac8d84aa531ad436f55278a8215240a48580aa2b014c0e39514aa4b11c428b52ed8c3e4bb29ccc551273113de2e184f6aa4717242a98624aa43059c05e8020aa3f1724315551d80b652c2a8dc1b9085a085a6f5c8db11ba21b488085270b4618926f1c5d9011606240e64de19c6e3c4c16b8f5e85170aec16080b905ed0a1635d867105c21b8a13fc2df007e03ba13cc2c105d909ce005801901cd09b6136827f04e60a2c6f0426d84f20a141368dea84f309e46f155199e9a3c7c1628f5caa2f3c7c72082d11eb947f68fe8c2eaa2b00dc0524f339e8a3d941848f32aa273c741658e3eaa230e44a87c16906d153cea8794f31c660b3471554f3859e53caa87ce431e420b2c7a7550d800e005c0c8550b800a00440c855098036003407755079ee63d1c1678e3aaa0b08f4a81c731071554060f785fca9ff004c00a9166a9fb19c412354fb940627742ac89e8a9f31fc444f54f781a204faa7ac675048953ce16b8f0ea9e300fc1215347a68e0802a77cf8f25cd53b640281f2a9d73f0c0fc54e9855e332aa73c6c10575539604894e3810a008213cc2791e0953869ea919ea9bf104c1278ea49d2b0db474a54dd853a090aa6dc017032953667c7949701cd535e2cc8194a31b17148c6496992d2246c06788e6a9ab043c37f54d38ce20912a68c03d03294d2e30880d503f507f6347934a83e707cc2f381fca99f1a1c3aa54258f425092a66ca250aba2cbaa65c5cb0c4d53263018624a98f1e4c2fe54c5886248f2a61c11302220082a60c0b501d152fe037949ca97b02e407454bb80861682a07c5f5281e167aa5cc043008e166aa5bc6470c9a1bfaa5ac6410016194c0c787390b3952ce31d86fea963098c3a7868f0f71505e0d387470b96108ca0b93cba796189aa57c813090216ba990d321102152b640880d10c224c82a53c5d50c2a52943878f8b294d52ae3368738a953175430a94a38b32528c2ce54a78e7219cc2cd54a58b3a16640b494a3808a063aa50c5f30bea0fe29dcc42327724e22a4fc69104c55276068855b0271526e2bf857d20ff175c83f549986023ab2a4bc03d0082166a94cc6f50902133c94c87aaa47b520c91e531587f24c541f9523da47a132ea418217042a06dc2654f41855e3d02a4ac0b50231524e3c380d326b552468ad8f96a91f1dac469548d83d208529ddc5b50b72131a7c9d3bb1f25522e44b913ca913123c08685428ddb1da437687a2a90f192c39e54859d9639d41b98e92a29f1d248a7548383ca06cc10954818e4e22d2858c601216151fe9c98462a4e7079493950c983c64322a3ec429042951ee0d9912ca8f31b7428f53e5819a4f92a3bc89521ed51d60f285fca8e714dc2be54718a9e51be267852aa8db0d941fb546b8eee0fdaa34c1eb06c9519e3898364a51706dc9454b278b8a173c59354658e8e1d145c954638ade3062a30c5db0aee1322a2fc1d9244d51760bb8afea8b713742fe53d1820a4f4410444f78c12116c27b54598e4248ca986c4812619515e305871f217342e42c55455823e15bc08a54538ef61ee2a28c5c70c161c9c9838879119a43baa27c6cb0f193fc61768ff105ed51363a387451a75512e390871f19dd5116a22944d28963cfaa26c2c505a238caa25c2cb1c6d511678994451e1d512616282d31e9d511e1668f5ea88b0b1c71541bd82ca06f2a21c043288319d4125543f884a106c5fb543d883e104c2108c0ca87733341578c8ca86f172ca1b530d80de4c32a1cc7a921b21892a1bc5c50ba62ce2a1ac6090b1550ce34486870b7950c6300858aa85f506c76f48d391a61892a16c45b0b1150ae91f908c9f071b2c22d8f82a8531c9453854278e8a1d1c69754258e8a1d1c58854238e8a1d1c69a542187ee3f8c1f9541f800e0af2a0ec6cb1f01506e76583751d255066171882ea82f179c2f29184a82b0cd417b5413856a1952a08c7250e422cf2a07c5b50425503638f8cc0a427484c463540b83be184c0fc4e079c0e37240978e52a813172c7e354078c0e172c9ba54058c0e45547e19358a8070274a00c1b11fad4f269e484c0a1571d8420e90ab24d54ffe213835122fd43e60d390f8a35b) (q (ReplayFast.packedGroup 6 0x357aaf3d5e725115b1617486e4ad871c3cb3a56c18cda19bc2d056bf8c7a192c36f56bd885e11326c3c5c50b9e361ab5dd0c918a937ae267854f0dea37ac3d456b98dea03fca3756b785665a52b5ac54f29915ace338824aad6302e4075534f82124d3ab26c745084a5932b57c2b307f15ab68108020ad5716ac29756a98d920bcab53c67504915a9621284191ab55a8e1e783d5186d5a8680390f8ad3f19b439b569d8e2e5a6e1a2838cad33123c2a44fc98e8a3f22b4bc48720955a561298020ad27110c2265323a6460aaab48c5cb0c061c94951568d9f8243ba41ed68d055e20f2b47c41b11a55a363b2944ead1708fc17b45218b661482b44d5b1046a4c8e99180a0907b20f41f15687883a4b22953c71f0d964a9ab42c63904c55a0e3a28d38ad0326944d48020a653131c99484c4acff03cc2a4567d906e0abc1f2567b879a294ab3cc4872b5559de01a844d0766053414b8055014513864648fd30c1e171438f858709c2249a951c55908b64a8c31256758cea1ce2b39c5450a92121c2c056718cda59bea9494530dbd3fde3be8ff707f159b61ea83cf187159ae38f872119e159a62678b34a4df49bc2ce4787866a1132270c4e10f0d599e33695c2a4df175c937566580aa098aa49c8c910c6183c3659492895f1a7c2575663a1ae4682b30c76b0ab2234aa43c63b290d597e1108388acbb1564547565b81f62a02b2cc7250b15595e15783e2acab4684604565382e250b2b28cd5f265a34e2b27c71b11155936ad287a4ac935924b25c3c3079e32fab24caff07762c32b23c4251b75591683381cc9f9306747e4564383c646ca8d8d1b1089159060028007022958fe2ed856b218558f69778528a6b717949ad563b86ce0ed2b1cc753091a3fb29edd3a10bb615ac24384c1099200ec9ed5637a58e17b49135635a00e435c10285ed258d58ce3658d5cac630eec68a4d198e8e1d1468c4cdd99ba1c8438f8cd699bb33743928d769ee708d41514f679ee63d3c1ed8f66ac5f11542de562d97521a7c5b3562b81b2037c010525d8bb2060c92e5629a0da1994371562786ae05be0d5816ea6ab16cc9aa5625835e018ab11c22704460ec24c9c1b11326074ab10cf591ec6161473f55cb813257b4ae5561f8992130c334847cac3b014401a80a29253235c8b583e0924f1824441491d924e24a4010407d923e2474010407b83164d12000c07b000201f2b0dc7a922c251bab0cc1b126854c4e2e2931292970e441c4870f06d124e649c893b004125264a4894b0041585e04e81caa58315b496056158ea21d2c1b256138bb615ac3185611842e08542da85f50c61583e307871f08b643bcb06d23f0b0d582e2d88630ac1315bc31885b10b6a150c2fc8210a85b1824a165607836e059401055638446558aa9cc2d72a71551630393caa18f078c86352018c22480295ec5c9257943062e590c0a16f170c85b51b3881a46caa23c667205506ce0d98210a87f0df4aa2543d858a511a9cfd43f0f4250f296ec5d725b94a962e092a4a6b310d49cf44d18c0e4d62228c45109a142960ec90a487bf19cc1ef41bd80a606f213fc0b904fd537601c94dc964f174c59353a7817e0ae298ec1b926394c1e21993a6845f171c983421b843608ba138c02f04e14a462e08601252158160d6912c918717544615443870e510a8dec5d72379580e3b58407258d436e1ac90daac030d141f282ad05e557fe0d8952cabfb171485e55f182fa57c2ae4c3e1107645ac84b88d72b9156be1a8823d047656ba293c5530902149aafdc76503c620fa961c5fd01824b0a8bac75122e957e60d8809d069d12c602b84b109255686ad08390a17b48ec2f690bcabef07a43bb861f0bf957d60f48210abe706b40e990dd22dd57c630085c126ed57be267952eabb7114c22a86470c7e175caed55eb857a0fe24c9c5b307612616af589850e3e264aaf6c6470c7e1aa2af5c7250e4227f285cc7272171515e2e09456abd327a43658976abcf235c4648786abcb2324846522f88a6115c91755e387fe1132af0c5d50c2a1662ae8c4570c9a1154323856f2ba1577e22984570c2e15d428b55dd88a61154323863f0bb615dcaedc4c10986026c35455d988a6194431f85d90b3616640c58738abaf1e0c2fe53138e3e4c4aaeac1c70b79574eadf89dca91f1d14a4755d18dfa1502ae7c6fd0a91573614e8246ab7703cc032815484fb1bd4507426d88a6115c30e94c70b31099e13695bb04ce3c2c13e8df2ab97114c22a85df098d544e9dd8fd69e97544c7a555c983c6428e20e90a2ab8f16b410155c587d617f2ae1c28b05dd570622a95b78ea256da4f1c7770bf927664f1854f0ab227624f1c9e30aa6275aadfc45308aa56f604c85df098556ee1368df91e2a09ac79855b98c0253ac9de55b7836216f2adad13d1f86467aad9c1b9076556c611a833505553da67b4836d1e4556be1d5825304aa410c7ef83f6ab5b08d41c555ab8212136c2a153138c164c4c2c548c38c2a166a1efc59708f50f761ef85ed07b91e462e388c28f131e242f28790a4eb172c93a55a9a1ee4364907556183b25582ad3c62921d60812962c81911be4b12ad2c5e50bda44a2ad1c3910cda56861c4870f0e6d567e32682bcab3b10645f1559b87020fdaaccc2b90576001cac55597857a0feaacac227044a0feaa0cc0b92831) (ReplayFast.packedGroup 6 0x812be1c8932f864612bfbc5cb2f815fd6305917c8f6b11143da87c4a77f182c87788c7119e57ec43e84cd277d5fce071851aafe311a42eb90530106130abf7c60b21dd5fb66c1869f18c95fa6071815e8f6b1ed4bde57e182e250123dac7b507925f84bf48ce8a3631d948d8878aac17185c2b3960b0e815fa6bf495332fd70f4c57f57e9999a590c53757e7833248728eed04323b95f961988a6eafc7159c31857e187925f6c1de8cbeafbf15dc37457db881a10d476957d588e25782984d309112d5f1e05a815eaf87179c31357c18c0a189a936c6ff26d129c63a881b126d214cc2de47b5af9a5f041e487b5199e078cbea91b314e11ed61e4860f0f6a49b45be85cb0c4e224c44f9007106e2124be383c92fc649b63da860f2faa0f240ec97e10eca5f7cb218a6c8f6b0f245bf97c12f861ba42a5860f2faa0f2426f81d9077a33342028ed309de112465f83d30f6a175437497db0362074c8c18fed006e05c425a926d03ee3b64406875b11a249aabedc331143513be0ec860f1082210cafd88052fb613babf1d7c116f15f7e2e586271126225440288c92fbe07e2beac4452faa1f32bf0c3bd2f820f24be18ccb197250140b8840d23ca460c57b57df8c1e5f7641f84e50f195f56be185d507920ef41e883d32fa941962cd90650b395f6e27281f8af835f34be097cb87922dfabb6c40d089113be43188c909de5db43c457c187925f04be197cb2f795f5e206820489df183c3c685e909dd5f2e374854b0baa0ef41e883d32faa5f5c2b597cb197d5f668c481f8af97183c21a875126d21bacbe557d7877a076426f857b197e10d43a893690a663fb40d891b314355f5665f97d515fd5f2e0ec8ced2f9629babead61918714e0e07e84cf270607e2be5c0d101fa07e4be5946eafa75b9c37f57d1966a47c459457cfa05216f2be6c4450f895f2e406886eaf9307648d957c783c610143b282052f8b112417e83e2af875ed439d97bb2f830f2467c57bf83b2103410157bd888a1f327d3c5c50e4a3e9abddc71f1dbd3e9e0ec8fa6af730ef41e483d315e95ede31187ccaf6b0f2467857b399b65ec61e68c5caf57116cbd557af9a2a0f0462e57ad9a2a0eec66d57ab8b8a18242c3578faf1e17f2b9fc87510f6435c432973f0f49496e3a9925aaf530f441de8c48ad630b7cb5852df85864b7abd3c0fb084a58d2bd2c751086a4da2bd1c1b103a15e860d88cbcaf3f121c2b6961eaf3b06c4bcdc09d1fb15e6630790eeaf2f1cc43958654af2b173c304845b0b0e1d6c2535793890e15ac2ed93c9098219ccbbd879ea70b17149c257918e8a078c20e876b258e235c46c916b110a1d741b883e0af034054bc08478af1f1df47fb83f92f1b1b1426e4fbf8aa23efabc5c33102755dbe0f1840521de231c80395fb099a5dbc102578986a256b2b06d60d0f115e1e2a8852889eb5db427a57858baa417aba9d7532cd633e2bc1c5db090e15ac261505388aa414abc0c66f05dd32ee1e783c3197543d62ad90f4aeff1754a4b971eaefb1094b1b53c98ad6121c2ed93c92c7d5dee337866509815de6267928caeef401c9ca57758d2e0a9abb9c17125015dc62b79488aedf03cc7d8576d88b21c5caf0576b8ade1ba269ec4191a7942e60bc90b8aed319943535717846a0cdcb8b5767899e249abb2c329195d5d8e38f878aaaf70fecabd83f8aec31d3c3dc575f884a4a2241ec7650c1e20f2baec72f0b3958de80390d72c6d5d6e2b68fb2aeb3190432987389a7f103420c8d3ea6fb18e49be537ba6f643bababc63f0ca21ce2baac6510e6d5d4eb3587251b655d46131848d0d1e1522b77c6392ddd5d3e32386510eaa58baba6c6410c921a9aba5c63f0c8e1a9aba4d4330d4d136e26d85fcae8f0a8c82082aaae8b191c12f55cf8c8e115432684572b9d5d0e32086490446088435382a4ae8302d4b9e573f8bd213c2b9ec05102295796af288d6ae770ecc1d5874d06cd54fe110953eae73435c3d45339808e4ce2b9bc63b0c861aa2b9ac043049112fe25f86aaae67010cb595731846a0e42a88d51107155cbe05a8114ae5b18ec31e8782ae5705a41b34089a64602241555729999633dc93b8cbcae4f4054af05725833a3e92b91c70b0e7218e43aa572184b6097402f8690a4db49b49bf95e0ae3f175482f927b11855c7612f805f075d12ee25d906708f15c6e06282c0ae33122c82557178102094c151571584420894176571385564e84b835711877634d2b87d0d7258d5c36b86841d082a34d2b86cd5b08463412b85d7070b415c263a293eca4df1ccc937570785560a8c3458f9eae0b0fa41775703868a0f92b80c44d08561f0ab7fc23528295bf6226842f0f8549b625c926cadf705a41fb517d8b8a45f2298c5310bf95be61ea8ae6adef19c412456f58d6e1ee2b79c6bb0dbd5bc633286a72ddf190c36f56ed8d760b02b75c6cb19695ba62d985b5075d5a562da85b30762588cb4a56e78c76192c39c56e581fa14a2b71d6bf29555b8638687830c764dc2b6fc051013d579e3b095e6adbb18ec3258736adb717142e98b3aad071d1cb4156d98eca1d8462d56d78cea0b94ac256d591ae4682b69c3d518fd5b4617386e4ad475a8c57e83cd15bd5b3e1d583b3036a0d9ab65d6cb05dd5b36152966505555b2e31d828aad3f5afcb4f56c9833a4e5ab63c7650ec2)))) (q (q (ReplayFast.packedGroup 6 0x35d2a30c0990eba1a5c8b985b928c161362e793850b5212aa253c4a7069a2c8ac24c34d094e1f3459198492f5a1ba42bb984b8c2a17540c5971f20ce072ac24c5d524525864bd95845a70a22ec22c888108fe130ab34d25d00414be6337866d0b31491e8ac8d14893358dc91387fb10ea204c24c81c4894f0d342538d7ea0bf00f40c844a7869a1f34c2281d9094e448c2ea905e894f61140ec834d094e417e8bc8d74894f0d344e889cd1ada61140ec87cd0dd21f142a592f9193e0f5462e84a71a820f0c1e78d1519b60d449ac9717046a491c1c444a78dd215dc6b4856f1ae212040ec854b0ba60674253926b118e401c9e144a78baa1c5c3ad905f2bc205c422c92432cd2129a8f1c43526b20d448f19368b08f19bc3705845869a2e8a9adc235066e0bda97cc0d50d96610cc0b92f926b5610e30986cb302e61068c4878c9fd315a47f4583f8e2e167ac1ed777112560ee34f8c5cb0734f54a05583787760f3462458358c861b82c19cd450aa63532c18cd890aa6368ac17c8d9110a1d72b06c6c908b25832c16d28910ee5fd2c15c8cf22025fdac12c64f0dc1606e816851eaffb11cc28c50b98c1642e29f4c57308d2146289fd13f27d2235ab1ec72d25c5589e302912890570ce4226431d902220548b5882b07ba0c741a2824d07614d3622491ff03f144ee89d90fc98eb04940fc47b58e2e56b226dc1eb2c4d0d36222963d09b50d2e22287c682c70d2c0b1834c89b71ed426d83bd1a6d2a769a685188f6b0f44bfe840503c65ef426d87b5304a1774914909b26ca05c4c0d8c75012e10140f1844910862014c1581f70c1a46cc54e582ba36628fa63acc7516d260a630681f723fe1122c0dc5dd26ca606c04b982786622a92c12c3d309b62d1abfec4db077a5ff469b5823812e0cdc0e982ab054606bc9fb58218122061c0e557fd87a60f44bde84db0f6a5ff40ec982119022d2c2ee961923662aa2c10c1d909b61ed43a88b470bba48a40d891bf21364d94ae08d532c4631640b881870302019404b80850b8a18340108a8301f610341988205102220544028fd30fde07d48fc8589027a03246a584590a96185c95d57fd957e5ff45de581f8d563b62c0ed4331f3d606e1968c7cb03315d437458178c2203540fc558b807e02e416f958b0579605622f8588b0271f5c1f183dd1062603e3b6821eaffb46fc5ce55c983c65722bf3c60b2c871c7c87747e98fd21b323ecc1610fb1583e31f8020a7e310348f2517d8e6a11c42d044ef89a615a428e44db888a1f349f884db09de1774b0783bd2c862e1438f860b21de231c467900710fa42fcbf3917cac871c7c30585dd213605c48be8879119a43bc5cd560fa7e213bc3da960f2c2f0ef45c7560fa4522eca9f8c4db0c260ef40ec84ef0bba1ed4b0786172a6618c42b393f10b8a1c7c8fb8171213629e468397fd1a494fc62ee86170c62159ca998613077a0764b0b8d2b14f2341c692818b2222101407e871727e1585e9149642ac1f076427785dd301e171438f91f702e2426c2e2871f03b247dc0b883bd2c1e585c1de981187a2312ab07c5c51a3a341cb078d20b01f0ef427787b5301e601c695580f89de17743da92292c8648a4c0756439aa2590c54d580fac3254fe1e88c7289b7136c1de84450f8a13bc3da91bf171d136ea9f871f0b8a13bc2ee844503b20ef48fb81712136136c30b87c50efa073c0e581ab035e0f44625809123bb26944d491dd2d01136e277953f03b20ef40ff84450f8a160c38f98110bba17148fb817121361df426d8631302a603c76b81cf039616e41e8981730263ffac0bc5f10a8615043db94a105665cf2c0ac5830e3e60449a281cb0132022c35584771db63b5c76c8ed509ce5fb2c05c6cb1929136e2c1871f302217742e291f702e2426c0e781cb035606bcc05862d07a2136cc09c09d1895136e0e5857b189626944d480912086136c010580f81da603ac05c5830aee4d14045814f08ee602ac08d69f1dbd603e64a8d21301b1b2c06a8e20b0171aac76d8ed91c2e3b5427697ecaa7f54fcc06566990ba2022a9fc7b509de177422286e90c2a062cc0587c52bb2230c3be850909f217f40e781af2cd2089ca9f580d888a1f141de84ef0f6a46fc695580b89de1ed4c03c18b0dd218542ee88c30b3a19cc25d81ca8fb31f64418580386661122c00c32502b558f63d087c4964f1e84be644ef89de11143e28b27277f0f4c55e4b2787a658f4c019807248a2c9c30981d90c2e289459d93bf0e3e159cc0058078c2e600c9228b272c7a15d49dfc61316322cec3b2871f277e1e2c06488cf1016502ab1ec3d3300e58f2c04c0cf03f1601e1de87b522462c34c02c5b522e9600e1e98abd0dd215d4b1e5801966a2c64bfec0fd080a4fc687793f1040959a60f69043235211cc833966889df5f341e984eeafb7016c08a5799a92e03a2bb7c10517615b6e2379067292e59a6a5c804889df2af41e984ef165d3d867b0820289df0f4c2778613077a2cecb6d8b0d0e3e5f6c58c97992c1e231c59495fb2ede59a28f8c54d23e158f60ec91b3144913be27783d3165d13be1e9963d0dd2152c1de81d9081a5ff458c84ef08925ffe1988a24affb3b4c21a91b314395fee26792f909e15fe61a8935907e60894821563d87a6103437485770ade152c0ec8b351652133c24081052c7a) (q (ReplayFast.packedGroup 6 0x2ae68b583e29327154c6b8496fae9a3ef23dac66f08f9158e31e836688eb0b34759443f9746058e21f83bd0f6a10fc23a81632c2e58649a285dd0ac521ce4c982a302d2010c0ca47b5879232fa2b1c5d902e25014c30444188823b4a21fc5631572585c23a8163077a4d140b8849b237607642e79405087e34c4a998d211a56184484f942c887f4d140b891bb2c32177421f8325081a21ca21fd6190bba4d140b891bb03b207fc2068873087e1ddc1a8950313e60ca48fb87b512dd158e0b1849b0f7611d49a281712376025cb0b81d91572173c1de9405081a21cc69885631da521ce0ec8449108620140fb860d1b59158e3a881b10f7605c48dd8325236e0e7c6d697650f6a47da0b1d61708ea2ae42e7849b309261b41de83c907a610345a4874515fe2c3431181d902425f1458c83511d96058c418887330e22bc4bca84492216210c0828805166a605c2b785631dad61c611a95ad07121c5c399817123ee2ceabe2c7452f8961be0ec97c5ac061dac45188d711be45ac42497c4845b197c116586d8f96612624d87bb309161a61de83d316156126c24961722aa227c4248893200e0764206820508920c1c76e87b71da5600619b91e2ac2f11d49df9801176a1774b0c9616b0a358ac0aa580188ea4efc9a2817107920ef43118ab909362dfc5c791bb2c322ecc2d88f9726a2224c5d790070f9646fc5cd840d03c6081407981051fd22ec21efc04507bd5e862a586e8af2b0ca457851e38ea2478ab88c89b089110fec28843f1da5540e26d9821012e58641a8969503da55ec05f80b902a94dceb888cf6a36f0aa48db82a288eb0f441de8c4b09362ae4bd083d126e6540c1e484950d563b6461c91bb06a231ccc358c772a665fb423a845b1da9540e1de8c4b079246fc61c537395720f44bd0849b26e6540cc0083c9092a30e462b8c7f18ee46ecb0192690c3254cc2ee863118e6235c46c85ab2fda152c7e9885b2f29600624a981eaa071eec63b5373a6e60f448aa8893200e3e646258ab907a24dcc1e49155112a201430397a1093661a4c009502b0d7188c3e558018c0e455444a8805113e2124449900703b261ac10280f3300215a40828c6cb0d7101462b5869a376460c619986782e243f2a81d155112e216c44a8fd31126401c0ec840d040616ac639986518c911d680a950308e949ee2cd927b0b3960060fc844901926002c32c5592f2961768df87caa6e70f445b34847a6e6211ac2bc61f01c61b7427757a187a20f4c5704b95a5c62e267ce879e9573126c55c8b890bba18647f78b952c320ef468e4b959712126c30c8fef07a231825c4cb890f95136e0c084da97132e2455c9857172a500c1de8d30972b2e2455c9857172a6174bd0586382aa057c2b6811eb0c336b4c2fcfa719e561768df97a8af9703040aa4b899572615c5c480992fc2072a5c4cab930ae5004be58b889717069c20582069713172c2ef8099077a45cc0e58b8b033216e40b886011f2e224c44a840d200e3f4c1038589020a11645c4856d09855f2e55c849b264f46ecbe551038bbe0624b6d4d0387a230e229cc1b10ea210d45cb93690eee18742ec95c10b7a410c34684930a7217f2680c35b03292e5e1138223076914a60aa815f01e6152c2944b959572615c5ca8b9703c6026424d94011a020ef4bd09173039646ec0cc81711a5242fc306908a9a030ef45c64b97a8020ef46824b95b0ae2ae404c849b172a2e5c68083c90b96340c30383bd16ed340e20281e30c4e226c4498895200e2014996820516ee03cc8814d01a3760ef48b98199217e401c44991551f2e2e2a5cbd40115712e561e4849b157250042e585df013261748dd985f172a15cc5cb8893112a401c7e98d030c0245cc0e585b902e24c9a5cbd1551f2e2e5a5cacb9530b63402c2fcab92802177c04c985f02e20ef4a028b84b0bf172c30186271126401c0e6819930be080c0ec8b9ab0bf102c6834d03972e3e64681585d99722de4c2dcf9930b343ac8aa540181325002bd0c3bd07925e848b958579b1e2ae41e88ba9280a05c49a28c6095732ae424d86191fde0f4c59458558e665e12c29c7172f092ae655c984987a62d02876c17b1115380e394933e95730f4cc27984907a6380c3e5849b1572224c80383bd081a2c341a8843521da1d441f981d70bf24da41018205033203cc1da92c124bd61462238ebeb0930f4c7019849309f0f2457f584989362ae44498895113e401c40288491632078c20298490409440e303910308916126079840503c62af43038105089207e459a8325019215b40ad4ab98b9645547cb86271572180c399910f156d61169c887b8afd31034bb78206af7f089c11283f2a8c315ccbf4519b8e66466a9f8c61d24dd440e19291029c07363c7018b28a70b45d43e54e03a7e22ea2253c19d2f7d126e1a68d7f0936129ca9987cc90bb172c8ad97c08fb75224821449d884a081224dc34d1ada61243e6834d0c1e129c42e984f0e3e17143ed985108b63454bd68587034e1d1c43a938511025ebc240849d0936025cc108d7108ee15bc70147db8e3e183c68a80990aee17142ee81a70e8e1f6ca308697308961461a68d68b09b08d4c11485d8f9a129c2ee860f069a06c4b0c98510b9e613c38f845b18ba161c34f887b03a62174032984cb0a3129c1a681b122e635a2c27d849069a) (ReplayFast.packedGroup 6 0x35a2ad2c5cd033a108c3a493cb2b4a179c8c25873a1f234e292bc867200e03f410382050b56495ac38c33114f14dde2e59376b0db0274c364cbb99762c1e57c83bb160d5f0ead2819d0b961d14b1b97c2af1703ecbc556798ada59e2b58c03f2d6161b62ef93bb03a1618611a8388b0934aa44e358018c0a461abfcc6d727215f165ca872b0caa1cc45ca57b38ea2444423885b5172e445abd8c32908915df645786772f3a11ea9e2d3c507115ce6b9c8892aca7594c6b4574d8d1a1bfab50c51f0a36134c2bf565f9f023d4c1648f62aabb06c4aae5659810a5e8ab29c55f151558c6302908c82df0d6c0b7561f844e597aaf8c0871fb156ee2b4943589a615129d4c6dd0f3d4dde3009658a6eb1814be08fc19f821e328b4c5cb197e45a4695535b8c02161a99bc5571a494cc62ab80fd2657219c80385ed0bd24cc2984c4730b354a0683f9061221d491e9239280909f1a84231884f11514a062ab932aa4fb03f499592478b5614b2874c0c921d147ee20c9626938f078c4e3517189a615949b1515b80de04f2882c0652f4535aeb5088929a33133c07e9330938f03ec9d4443f813645c404b843f02c65eca257c5532612548a24dd15b0c4910fe04d84af2a66058c6bc849b138e173c0b1843f03b2181c6b5449b813612bca9981631af2026c8b8809700ca06c424d91bb138e173c24a84af0c3e54cc0b1843f0c0e189c44b885b0f961d44b1191051a32152c2b485cf18ba35c434f91fa9a33022c54e84570bf2135c68c51058c0e189c44a880503b2441268ccd1922de072493e5171813612bca9981631af210fc04d81cb02e2271c2e7860726ed2ae655c88d69f7b181c9ba95509acf45c42c549c7895e026ca9989c69a334d9484d808b00fe060401084d701b62a72257c1631ada12bc24d861901361774318856f02c6491c3dd8d191ace173c7de8d751a2a35c40d384810782220462e88752ca64d12923cd671f7a026c0b1849b095e18642ee86312c32152c2b78d7518ba35c484d869f090242de0b890b69acf058c24d8d670c32491a916c1af22853ef6940849b02c6026cb18922c895f12bc7de52818936058c04d922d0bb25864bd8526f891a16f2923cfef1ad148b68dd8cda895f48b431184aea17742ec7cb522d82c635b42e586030c46359c2ac862502c648b4449900717460764923522d82c6026c3118d670bb258643e585d903621d442de847f307635b42e585590c06189444b885b0bb24d9c25651f7a8661aa28a2c5b92c3e44de02284c29bd7180c6f54d679ace3ef60b18d789acf058c04d8d67013235a26b3cd6702c635b26b5c6271126401c92344af895e058c66d8ba32be235d26b3c09b039605c430185cb02c64ddc5d14d3da66a1892257c163095e35e2687c5b3266d12be21f8607138e173c313889710b6126c04d91bb02c6343c03280971ada15642e78d7518ba116c2574d0f82c635b404d81cb02e2126c8dd816326a235d24e3c43f02c6343c6bc86070b96189c4499007013602642ef936503b2058c92344998eba0df40fb409b938e10fc0b181d9093634f404d87bb0aea1ba430f8fef1ad235d40bb860d1b0210943a285d3033a12626b2c1770b1534f63e58d650936058c21f809b2e9a335c69e91e31af2479420f8d1499ff106467f4d3d82c610fcc308d7899af1b74071935a938710648f2409b82c62c8c0b18d6d02c610fc24d809b0c323fbc66b8d3d1ad2174c6ba89c31b0134f604d85d5093618647f78d3d1aca1cccaf08fad0cde44da6b2c1631a7f0f3c66d4d3d99ae06740b18fbc9a1f058c6b44cd78f76126a4e3c1631645026e0b1809b1645270e308845b02ee1624bbe88748137026c3e547df9f1e03ba04dd7c50ba6067421f81d902c6026c4e389c31ad635cc0bb845b285a3f3c43a887f0192035480387df193e08040e283372b75270e0b183cf1386335cc248cd49387058c2e98d3d03b2067487b8893200e08040798897223a225440291e507fe0f0c68789c32501271e0b18d7902c60f3c66d81d9033a43dc4499007040203cc44b911d112a201424d85d302c634fc0e2955100ca03240aa8337138d34fe30e8d0d82e249ba4e3cc9f01aa35b204dd7c5087e058c24d8d3f1ace026c4e489c7079e33641e191f71a25026e24d819d087e07640b190f723ca0f3c449889507fe401c402820101e6343404d83c319b6343e4e195510192055419b8c9f23c6035468749c382e205dc4e289c31a2256bc9164d0da1ee22547e991e507fe0f3c2e98d631aca334c0bb943507861c5c8f78d0c9acf34fc0b1849b228a359cbfc83cf19b15fe64e4882d031a0f0c6898751086a5fe28a2cd3f02c6126c1e7914519b6026c0ec819d21ee224c803820101e622544028163093620b40b89551078603240aa98011a2945161e78cd3137e47941ff8733228a06341e18d0d0ea25fe681097f8a28b451420f8d0c9a7f058cc368d3d1ad635cc30881771a7d34f687b91e5112a201426881771a7961b60b183cf093661b46b58d6719b2184441681711a7f34fc054586d82c661868f284191a8161260bb935089c7138c49357c582c65d361ea8c5cac2f1204082852ca5cb187c2b9809b221e11a439484c50d464b949d055038b3a16842eb9014a3ef1d448ba91e3036a10d419b91ef2b5e40843cc962b05ed3ef66c092691a81))) (q (q (ReplayFast.packedGroup 6 0x1b3e16686ceaad30e147c5546189b21522a25c011002e04623dac77d0f8511f60b381ee84db0ce404c8fd7035611f40d7984d2b9658ac0aa81b1317a072c136946130c6001c05e80bf032a113417682f3070209043da944b2dde1ef43ca9568b09b02640e58fd7036206ac13685df309a608c11b8194b1831804301860717594a7e0ec929f0c5156fe05f815488fb09b404c833928c21904324800b12a211f4a25c0990d52544a4a8c22104460a8a136c26d01320ce4a308950a813099c4af49518442088c3248641044e3f5c0e582a303161aa49dd82671fb650bc4a8426dafbe026492e83390bbe512c00a801b2b7e572c2a5807b2c32072cc5e817104da5c04c60940930c60324b35892eb18326bc4d08a051312432449f5409926e0eec49d426d88a6006c30e844d0b3209b43cc81d703de0fac17980c9125e5024501544b81324974a25962b035e45cac4cc5ed0f1959ae30395512b4f201444a8628a68f07642e58607268d512ea2580990672057c2bb854b02aa49747eb81cb317a06640d781b103160624a9080210182569a7e2c5cb0c0e3f14268560f8b964a82ad3d7010f8603cc22683ff0f6217f42ff95a717fe2e3ca9a8d30ab4f569c2e586251126401c1dd8bf12a6a637c5bc55a79846569c1dd8b7cab4f07641048811119233cc6dc91871aad54d60ec95a6a897026419c815f0ada055430e91031fae072cc5e844d035e06c408f87bd2a4203044f18442a87702640e55099885211327b6c55d01a63ceec5d8e91a9f204ea675d0992f09339e3be9196900363047484633904620040f08633043d000632c84a3000254d423148d5931a2352672cfc32485235646a85b3035a10c410985f529061ef46709355001a57640ca48d58f7a33e421887bd19ca1cec46a81ad042617ec3dc81fd2c0a520c1b087bf19ce32f4a2584131e760e5c7b64ce799ca59ac9194ce5835a10c410985fb0f7217d484094830bb259142de9029131a414a670c1d3039e014401b9520998f0884b078248998b45ac1ee48d5a1ce0794b0281ad085a079c10b973b00b6088c46a94790042638c01b81d30bba33ccb0290e7035a10b40f381e5042e5cec02d822311aa51e401098e3006e343c1d7907703a61774022803d02e262642fd85f90bea33146638ce90a3e1b7415f943b1d65331e678935119c5331688c8cc719ce338466298e719c9339e9a88cf0998f339c6758cc731cf1d94a2b51198a32147c88c98e58f721f0ac71d0e703ce07940d6842d042e5814b9d805b04462354a3c802126aa072c1d7809106ce191481754798ca200341b3819512d34d541d748d5835a10b410b90e703ca5814b9d805b044617e40eb85f50bb2460cb22869102e22354aec87c11312172c4b4961904bd25a648d860708a6239c3138895100a07d48fc80c912d251e44c156458bb20624b2258e181c2057ac6fc1e3034e105410458dd8c1e03447e2940aadef0e1cb9a46578cae1a0425286a09fe33fc402196f704920bcc31d98db817e0b02c6cd1a92f09635e02880a11c57001c08c4de19bc238aabc7c77d2f1d635696583f8895b52c4a8e81b7043107062e885ab038212b28a3c5d9228d5b6e2eb96dab1a7109cc68835107e60eac1c4838b04aa094c8d487350e5a0adc32a58d1884e56ba6c2c5571b09633e449883707c263361a283ae8b53219c86b85a8b0a7184c40288c92486614c87758cb9006231c921926b30a705c4c2958c98d761adc1fc58c78a8215142478114b18b1a3c19c833b3187402c007825e9d233a441448e989bc3630c6f082d11c85630e16b82d31c6d38ae7908e2b1bc1630613d82831d894a5e3489296b17f1b0c15d58bd835a3f5ac5dc6030aba18a29abc60326ad45de8bb9602b173059c0c7515b8abe456ac5bc445087d62d63a887b88b5314b429585a925c1582608796090be217d42a185b9042162cec5887a50b5e2362c58c5ed023a0822297c7a922c214bac57c1ad042d3ce6210824f1e7162b6011865709da62ae2518462b1530b84b5958a78c8a098ac52c17d1c1946e68dc81e52be5628e99698a1a1d65fdac4fc71f24654f169e2838cb13b074c226989b80aa0a5c12f589983623f5c04988cab12f1c7c8b6589581da455ab8ec3ab0c8a1d34b8e41bb83760ebac49c177015162460f1840504095c6e433900724f9495e30286288b47495c44985a2a8631704a18416f83d605ba9adc5c126b54cfe3a6933e9b0f172c6c3542d8b8650b2b0ec1412c3906ce0f281b2a09f1b14b8d504d873e0fa4826904f058156be11095aea96b0074a5a51418b9e450294cc54d2531429e2e390a6a1a35efc8684d858abe3612c23d8470a315a36302968d2f81623e1c1870f0e7d6226bd38892a63311fc2d493190a91428e0f190d7200e1dac85152ef8d1e41e22d1c0fd0aae622431585e70bc6168c10292ef2dc9623605f97daa48f03f42ab98890c520ffc44987b9200e219c3759246b11705c445a551f8abe547ac44c5570c52495c44947a7a00e435c3d387a90bda571ac43c2f32dee0bb2715c2d51c5562164498628b10719acc40c0430495447e88f81c4b0ff510cb99879eb0fb1ddc1fc587b88ae114c28f58798ec21e32a98c4252a6161de0828d24b0eb1c5c45a55318ec254c495888dd0b4e4404be052b1aa62237408292b0ad33134cb4c49939326) (ReplayFast.packedGroup 6 0x1ee43b185d90e6a1cb49c898771036583a3f9c23532311d8e5c78d2b254a116437597f7112e216c44288951192201438b92331a0e181c0ec916d03f21e242f4876301921b2427687f31a42134c28d851f0a9614dc2b4856522fe29e468e900101f64504a9c8e60a6bf1dc43be8d371a0e4d7c3b88d370ebe17cc8a398971a554d7e38b92329bd332fccb78b8f217634ac2ec94592346341c3af842b0c0e172c8a98895100a07640fb81711126401c9af881b2c1e080c18a8ea2903706640e747f3971e454c44988671a4a61dcb5592a08fa31c5c38f83c5a28e34aa084cb8f32d65fda039cbff32da34545c78bff134e268c0398d37081a45541e48893197e401c1e891bb270e312c69581992f3634740ec91551126401c1028101270e06940d185ab2702225c42d88951fa62014303889b280a11240fc817b30ca0ca43e840739a2a2ffc084840d1a2a2e3c7cb8893200e227c424860703b2225440281f9078a29e40fb817302f6170491d8cbf037e269c4d18449270e08141928199034a02ac3e7881b0fc20cb41948c4b00e63254aa380972f3608d438f97071bd10f16be48b8e821334545c78bff03b204248d98a788213103469585d9171e181c0ec89a51136112419283c51022401c402889303f2454c92b80c90b92152c68e92bb013234848e881d102b2153c26181af0356349423781092d010f165c7860703b234ac2ec81bf134e268c9c382050332169c0d181a52f82074444a8097100a312c0fb81f9078a00ac05587f302fd65c65ff996d26a94446bfb889710b6221444a88c9100a2e3c30381f9019203440678d21192a444483f87171a3a1e242af91410d925bfc625596f8f7a34da09fc0cf027d65b6bf08b8eb2d72254402860703b205c40fb5381881a4e02cb4c40f1bd51afe35f84dca4934924c805967912a3f4c11757f188963cfa9f4c46b0bf217d42b9907f27d24aec0b398b901b65fc48d4446b8bf217d42b9846b32cd65965c7860732ca189acb3c0e10a3165960f48d07171e225440290fcb2c7106c37a876b0f554d2630f86dd26916586402912d21fa341acafd55103ea2ffc0ef912d1a0d657629b8700ac7f1eecb1f8700b2b7656c20c841b17a9656e5e1842518b5656662b841b18fd406e33a83f30706406ac7bc1ad31ed47de33591f6adef19d4b7b5957870243facaac5bd096e074aca9c22704460eaaca8cb5f16d610942108b4d219a2d72c55c6593155653e0f4877d086e0fe2ca6c7450f515d8612e95752ec1652e30d84690a2d4e6e068939b1f8d652604e8fd6b28f51141768c9eb28b100cbd851dbb1a2476aca1c351084e44e41f9838b328322c4226593f82460712c9ec57d221e15fac99c0b701d12fb6c998bec87fb089c11283fcb27706c41d981d3039e64e602a956eb26f52bc1044bed97da2fcac9ac0c1023164ce3908725183d64c670a81231ba564be206840908062fdac22d117308901d642a87e500e92fb638f8beca07706bc81d4f0d859e3c32c1ac639306964b6b6e92b2a85350a454d44b5896a015c249535fa9624d7cb90574d8b7a1af4ba6522d835648b2a14c71f2851512637a8ca88a630834298510581a247e409b8171220950f626998c703da465a790c5dd2c313c4e7899449287a3cfa789cf131e420b24787592b821e546ac94c71f24d648fe91f97f4b24f42248f6592583ce0842c91c0ed0c3e3e3ac90c745305e5a1ac8fc28104ea3c1ac8ec3e9111d438614f90e0b23705a47c5842706cd646619a95b1054a0154a584087810e024cb57c02120865aba8f6c60d23d9645e29f811aa0b3187c36e8fac9f13009c0f090591f1154de32f82d72a6d64560d695f4a5b31bd407f92d90f45644e3658caab22306c41d757e38c2e5f8ac4cd899302d643e21297c2a12b05c484a590d806e0652c85c0210d2e02229e8c48127a1642620c93952492640a41cc41b10726402c83c5b319c147ee0f191faa7af05d49eb590588324dea494c76b082e0d1c494920eb207077cb2b59018eca595ac7fc76503a94ae62e592b8908f211c22458b189020414c589298b1fb159ca1a58fba5861ee2c7bc5dd239b63dcc5745358bba06e43a88439249e62bc84086310b7a14d48e658f980c2097ac7bcce104254dee3b2937ab1eb1d941a3937aa29b172c8a69602b1e706bc0438fd6a7634ec43dc53118dea4c42b60c4110f4e486aa64d10122a912be2e48481095d526630a90672e3d4d5e06e80e50041411e2a794c926ae224a80bd7bf0efa1d441fc902120853daeb6085a10b3a144c2eb931686fb39d41be8ede89cf139c25084629e4b3b4c1ed8eb29d8f0b0c19e4ea18362177c92d4e818cd6405a130d04704c2017c2de437f86fe3b1ca4c8e5c86ff0dfc18383191d410dfe72983031c9d0dde07380b704210dd6007800701450dce1b98e7b1e4a0ddc78c437386e63a041ba8e8686e70dfc1b98f6ab1e3003c003809eb1df05840bf47078e0e087a319c3970c6563b60dc98b50bf60862103c1a7040d63ae2ef90530042021c26158e982e257faaf9c1ad03a657ccc73c14903ca0842c71c1b90ea24bf41d986f9205d62f62018448b0c7219c80381d91a315fee30897852bc205c422c97fb03e558262b79608b09b06bc0858210a57702642ef861b08d241fc2b991030986060c82980db25754dbe0e7936f0395)) (q (ReplayFast.packedGroup 6 0x341c0398d39080e5cfc69893671a6e4d7e94490d726bd4d9e2708b8f14f2464468380731a721dac20381df237634ac306960322ee235c192880522d607e41f182ad2d554646270919130e213849b398b717fd4d9e8c8973f1a62177427089a5135246e4c38519189b65cfc69885dd0fa226944d493672f162ffc0d6991521ba54e4085919103994d9eb9f8d310fa213840398d3914f24d9c5ff841101f62e3c0ec854b040a205440c886d0fde237c09d80d11a4215c42b38d1d1a4a1204b7285e9258d4d9e53c84db2e7e34c42ee87d10a9601cc69c81ad322a03cca6093671a495306b9f8d31035a13845c78a790bba1f4422289a51352159c08881131a4200840688187304207341a194c11c294d9e37a85a90fd64d9c09e578bb16e1382b9fc07309c2188c45e4d19b056157c68e47d189c21f4403988bd888a1f2a3e8c4e10bba111403986310a5318643e244e1910e34c42ee852914f2346468e88bd0fa218c430b8d210ab6138245ec0731a7234544438d310f8234dc2948a790ec22e3c3098cbf2f161c8484680cf079a231c64a8c4b21ae0cd4c0847d1910e34c42a584e11a42185c2b38d150f8234dc3e880731a7234544438d310f8234dc3b097ef171e22f41ff92c711ae2374464909724d6341cb028bff30ee081245ecd25110e34c42948a79134a26a4c7b8bff09ef03f408d8e5489c3346468e80732d0634e468a88871a621f0469b852914f21d845c786132fde137c068978b309634ac38f84e108b65eac27b88bd10b25cfcc05914107fe1e1c625578b80e634e468a88871a621f0469b8b8f0c265fbccb54d199a2a221c69892451a4201cc69c87c11a6e14a453c87610bba5fbc4d289a92f1618c437485f11a561384408886911ae4b1c96b83ff0dd663dc9b18bff1a4a154468c578b9a2a221c69892451a4201ccb418d390f8234dc2948a790ec2152c2b592d99a4a133c96c45298a5264646954529b2da0324bc58d1504da347419c88871a6254cc6908b8f0f8234dc30980731a721ba4c25856f197e349439083cd211a133c2408c4b118e025c4338528b2db5e2c68a826d110e34c4a998b8f0f8234dc30997ef00e634e4c8c8d2b309665ae65f87212fb24232c8ccd152f160ce44438d312a6634840398d390f8234dc3b097ef09c2235cc08d5e3258d5e2e4438d312a6634840398d391a2a1f0469b87612fde2e3cc218c94910f221c68a9811100a5e2c5c786072fde2e3c0fb8171268a072c62580991a3a1aac34f8ed8b1cf02440e8589781f61272c15c55d266e3edc6905811b0222ffc44a8811171e181c0398d390c4e169c2129386b023235c0398d39035a581410b8d0707fe4b22443cd15110e5e2e53c8b8f0c0e01cc69c85cb2d06189c44990d72f4e4684bc557ef971e07640ef978b97fe581468356ab971e032406780d1192a34849c1c6dd05e54aa60b891f8910f03cc5c7860700e634e444385cb2d06189444990d725522ffc2129534a55301cc69c960519cf4684683488781e62e3c30380731a72221c68e85c90aa634940878bff03b210949548204910f03cc0398d39171e5a0c1368c95110e341cb028bff2c1e06648b94887971e0f163b591a10836235c8b5990280e701cc0d688871a2a581421887bd0f7e084c6838d371a6217d4c1583c4910f2e3c4438d310c0e01cc4d289a92706152c3148895100a339c53c92391a0e43f40b881cb2a7306b486e98e722dd339e5c788871a62181c9c1854b0c5222544028073035a04846738d0703be43f40fc8171019e034464a8d212d561dc4bc581d10c3e1b745c78d310c0e20140fc80c91fa6177c2ec96a12a7234aabc5d6ab171e221c698860719ce341c9c1854b0c52225440281df03f20344690861f019e325436e8771019243f40b8812100e606b43cf83d10792312c65f979b012246ec398847b2d415aae44397bc99cf0484c388073035a10dc8d280f303d204845c788871a62181c9c1854b0c52227c3f88445287604f406780d100ca325469087cd0efa1b7430f83f70f3e339c38795691fb215faa1dce910c514e0e03993832472341a9c1cb8f110e34c430381df270634dc3b89155112a20147e981f921fa05c4a1d85d91a565aac53c934530215aae0648b8f019e034464a8d210dba187c28d95398f3e116438b935aa8772e3c4438d310c0e455444a880521fa05c40399405835a073a9c1c887088a1e143e6488780e606b45c785dd0f76452469b8d070c26077c4438a79270618c42fa8617042634841ff80d130e24d329c1cb8f0bba06b431683c5119e202c90e9242878b2e3c309926b230e1c5c38f83c5197d221ea998d2100e6582469284cf035a43745c791491a0e077c3dd8d370c2626944d488871f7634aa443c7650e3e221c46797eea6bf2e3c46398cb24d61c7c6955009a7024024bc550e9a1d21e32730c1d901a215449c14de9b0c6200a039cbff1bd234540398d310f760d326f4c0730f7e34c2084c9c72112502a039cbff32e201cc084996e8ec70abc75941099bd24d7c5c7860703b226944d487632fee04244498895200e20147308a79248e271c6928d070856436c3dc839127220904c048c949cc350ec9a281cb1a3a312cab586ab0d3e3bf4754871f04de09a46958ec51d3217642cf8339115d1d8e6f485cb26be2e3c4d289a90e2e04249198d070856) (ReplayFast.packedGroup 6 0x37d6a7688949b8f1eac5c744b390b2019c0398b0d171e34c430385cd227a22547e98d651a5611bc2eb8bff03b629e406884df113e1fc40768035007e525c99496e51a0e371c2be84b31bea03cc09c813b208201b419282a3189537d633385f50be617c44d289a90a921a14c15842907ee528438794129b8f175c26184871a4a03fcaf7485989be01cc5868a791a3a160403788591b8e00d46fe4dc7971e29e426f85812419216653c8b8f01a2137c2c08073161a34c489e889f0fe23474037949d29ee21640748e1c90b329e40398b0d1a3a01bc00780070142371c05c8df483b729e45c780d109be34c40338073161a076c68e858100de3924702803501421ff600780e883b7019c0398b0d171e181c2e6913d112a3f4c6b28d2b0bae29e40688863100a076c2f58f9108b2167c3d5c17103e5076e9008b8e80cf2e3c0398b0d14f2019c5ff819d03b2076c3d587fd1a62181c89e8893112a401c4028201024607e23feca7900e62c343d5806f1a3a01940ed806717fe1c5c3fe92451a411ff65c781d900e62c3406887fb1a5605dc2e38fcf00d61164401978330c634923fdcb8f01a218440ec8073161a0674af0978508b205c497491f910222024841820110ca349407984f1099a3ec23d5c1db171e019c5ff81d900e62c340ce871714f21eac69587fb1a42184406891692bc25e1422c817125d247e440888590ffa20248418201038a219469280f30ba213c487a8d1d099a3eba8b4ca79171e1fec69080d10c22076c0338bff03b201cc5868d3129d644f268cc80503f11fee53c806717fe076c3d58d2b00e62c340ce8717171e443c68e85d10ff607140b897852f1634c442d948a8ff729e40338bff171e07640398b0d033a1fec80392fa8f572e3c0ec8073161a067430681770b8e07143fd87fd223a401c4028fd3112e4e5c03591f90b1244f469280c91a42116469884d303bb185c2b3851883b72e3c0338bff03b201cc586819d0e2e29e40ed81dd1a5605dc2e381c50ff61ff480388050402049c03541dd94f21c5c2a591910dd234c20edcb8f03b201cc586819d00de04c40958d1d04022044402806b1a5646448878d311a424aa4bc2406b8c1a05dc0fa406794f201cc586939b1a5645a43d5806b00de019c09896ab1a3a152c0ed8d310c3234620edc073161a171c5c78177134e268c2ae94770c1a20147e981f50b12076c0ee866127c534662ed86308f5745a40398b0d273634ac2e38b8f02ee183468c871714f2138468a871f1a6e1eac3e08d308f571ef469c854b0abe157499b8d1d1a42134c9b1861f0dd61eac68381e908521ddc1fc879f0dba4b2a3d5c073161a2e3c0ef81f70ed6106c401880721ae447494d87aaa2d34a44698939b22d14a460398b0d273634ac2e38b8f02ee34640798a79134e268c9de9291113e19843f893e11a42581c06480cf192a2e3c0398b0d02ee4a4422c871726925aaab03c1391f8e01ac037806703b607749f153e1971e01cc5868a79273634ac9de8895100a05dc06881f2a7373464079871714f2581c698939b2323157c2ae9190a73701cc58685cd0b061c5c5c789a7134644f444a8897113e216c88e87f12f163484068813b02720cbc195806b00de019c6258c95273605c40ba9731197d4e6e43188050c0e4e6c97491f90cb611940ed81dd27c157be0398b0d171e44f444f87f1112a218c449886701a2133c7df97872bde04e422c847f1a3a01942eb84c2af171c5c0398b0d221e186cbc55871822646a2b03c7172bc25e14022817108b234645c78073161a29e44d289a930e207cc401908321ae349408881132c0e636465f9919078e3452c8cc7bf225a34e49d18d06b0e329e40398b0d0e2e2e3c0688d21221e34740378d190dd237542b398d6a633155495b4d198e2e01cc5868d19263261c468381e928fa4eeac38d5e12f0a01140398b0d277626944d487bf0f82132c69c8d3707fe4d7abf7c6f50f5543d60398b0d08fe121c68e85d121e9420e4048865100e216c0398b0d171e3efc690910f1a3a1744037855521053efe30880d11f7d5aae38f8d36a63334648b4cd2b30561c7c3e08d369a332e3c0398b0d14f234c430385cd1a3218944498895112e435c402911d2d5634ac0bb929108b25fbc683982b085245a48d285f10b6a06642dc81c500ca01bc68e84c30e3e1d5c69b88810f7a187c69c8d210afa47e42f69318b05701ccc08cb0d27770f4c68a51699a3234acbf78d0703d22e3c0398b0d02ee4a4422c86070b9a189444b911d0e2e26944d48429234a06640e2806500de01b468e8c4b27761a8c352871f22d23f7c69b879f07ee63241ac93a0afdf2e3c0398b0d0c0e17343128895100a4892b55cd3114f234645c78073161a181c2e68625112e447442d87172d56341cb728d0d1a42443cbc5cd1d00de5cfe9818171038a1d6c0e04d0dadca2e3c0398b0d0c0e17343128895100a467c65f81df09be63748fc8d0d1a6d5b960398b0d0b9a2e3c30e861b1a6e637469056ab89c23454a60c42929194d9e0cc85b5171e01cc58685990b3a11640b881c525d201bc8c8cd21221e34723e8c61d0bf9138603983d3161901ce0398cbf07921382039c4e100e634e45c787d12e7e34c48c88d0703be1dac9b395330ade348469284cf298246ec695892711ae580aa60c0732f9a13829b3c4e12322))))) (q (q (q (ReplayFast.packedGroup 6 0x341c3e68073161a0f546258067078f0cecb8041db80e62c345c785cd2f82225446488051126070630981df0eca5f74a05408180e62c346988b8f1a6e020465f817503822254402936a838301cc58690f7171d020604084d31a4a135c2fc84cd00e62c3469885cd171e076c0e08bfe83b701cc5868b8f1a6234dc2e697c1112a201403389a513520f1c0b881db2486341c2149284878f01cc5868d311a6e1734be0889310ce41fc3e187cd1a3a10c4a9780f30429076e0c691a92516042c10c41c1833a61dc950408180e62c345c78d311a6e1734be08895100a0704309806703b617b43af91c50eca07e40b88d07019241fc3e685fd07aa07a40f581ed18962ffc19d819d25420204b40847304760234b85408181e6019c04081590ad261da0edc073161a2e3c6988d370b9a5f0444b885b112a232440281c10c261e2c3c687170d92443c68e81db02e216742d087c30f9a16cc23883c71a0e502c064851d0a96070c98143c780e62c345c789a5135210ac3be90db26d217f49c881e91a4a2ffc2a98105033a4a7a0edcb8f1a6e184c0398b0d1a621734be0889511921e2c38b910f1a3a1e3436488051126219c03389a51352490c0f981f709a2341c06481d70bd62ffc28f851d08e615a42fe8d250efa54bc3e480f30852132a0e0cd3700e62c345c78cbf1a62184c03381c10a9615a42b9913d2b6a349468e8893112a341c4338805114a075c2f585270bfa1df437a8d38838301cc5868b8f197e05d469885cd0c265f0444a8805119207cc8e290e881971f0468a4067838232fc0338d3103b660aa033c0cb00ce2e3c0398b0d14f2181c2e6855f0aba43dc68e8d21112a20147e98d651a56464483f91c710b1076e065854b00ce2e3c0398b0d0f7e1f0469c8d370c264234467887d23561ba469541c180e60f3c58640cbb05601240658d070f7e1f0469c8d3708364d7a065cb8f00e62c3453c80cb17fe07641e38d21038203441ff92271022205407d81da878f01245c78a7900e62c3403380cb17fe434c695819d096616441e388111026232488e81c502e205d465f98551a6e184c84687bf1a7116465c78a7900e62c3403390d31a5618542ea89a513520194037806d1a3a312c83f8571221e11a426284c30cce1a8c24596491fbe06340c291dc896701cc2e98b0c878f2e3c53c8073263e2c320e0cb8f14f201cc586806701962ffc8698d2b03b206740248d2101a20f1c68e85d100de1ffc30a85d502e207021e3c0cb17fe0f1c53c8d21171e01cc586806721a634ac02487fb134a26a425985911a4a41f47d885f70bf213643e083f7294e0d5c38793db07aa312a2c8c0d130c61fac9cc44b381962ffc1e384b300e62c3453c806d189601946908b8f00ce434c69580490ff603440ec91f91006618c692856b20fa5e0c24392dd01d2165c70744b380e6070c58643c794f22e3c69080d100e62c340ec819d01e60804408881503b720143f791f9038604e2065c04900ce2e3c0398b0d14f207a4214912d042a066407987c11a6e184c0658d2b02ee171c2c590a710f601bc3f78d1d248a348406881db0275032e02487bf1a7244b42da87c11a6e1d840db842903d2085453c8073161a1854b4183cf197e032c69083c72c264b621e3ca79171e348406886e90c2a01cc58689a5135234742bd806f022246a40e0d4992efe3702065c6e91a7201cc5868a79248a159c68e8d2500de635ccae86f51bbd01260338b8f00e62c3453c89a7134634c430385cd227a22544028fd31192359469580491a4212cc1e38591197e05d4ada8d0703d210a40658d1d221e41fc8e281c10f1634da0e0c7290eee3e2c1fb40cba27a227c3f88897223a216c2e6806f038a06642d5819b033e07048d284a90cb203ccb0380cd01961f3c42684668b230f1c259806700e62c345c78d310c0e173489e88951fa6359469580491a42186c44b911d100a29e44d289a9105a341c214859102e2471442c93671ef64694c9e811130e12166033873322da34da2c8c3c71a6201cc5868b8f227a225440280670c0e17347e98d651a560124690882d1a0e186c4648a7920fe21643998d3722da1e242f686c903f2444406485912d41216653c8073161a01246908067171e34c430385cd227a22547e98d651a5641fc68e806f09660f1c214861b112e44749b385a11c023dec8d284730142044cc9e482d971e181c0338073161a29e40ef81f703f205c406480cf20fe325468e806f246634dc36e87332dfe029c70043c780ce01cc5868b8f1a62181c2e6913d112a3f4c6b28d2b1a2a0f1c4168cbe878f01cc1e38b0c905b019c76f87330f9912ce0398b0d171e34c489e8893200e29e498f8bfe83b70c94226404980e62c345c78d31227a224c8038a79263e019c0398b0d171e34c430385cd227a22547e98d651a5629e40248d0d1a0d01260398b0d171e34c489e889514f2034440281f317fe07a4024885903b6019c0398b0d171e34c430385cd227a22547e98d651a5629e44d289a902e205d465f882d0e6a34dca498c950f8610dc3be994f07ee0acc15a928b22ce412c1ab90528093216453c8b8f01a2019c0398b0d1a62181c2e6913d112a3f4c6b28d2b113e1fc4402846f0966371cb6d861d1a6e38140ba8cbf2926325411f804900ca0254a7b832f1895381653c8b8f01a201cc5868d31227a) (q (ReplayFast.packedGroup 6 0x491465285f503ae07a47f78c9b01da29948ab91790966644a274cb7315e23dec9f587c1248a076465b8f950f7e1b9465396eb14ce15dcbef8ef7195a05dc957871f1cee13a47788f009f2b32dc3e092450f7e1b9465396eb14c132de3e087bf196d3dee3e08be127ea32ca762c7611cc31d2421092988ddf03f43774de983b237a48fc4e4991564ad40e54e05a97251022e8c5d100de4c2a650d031252d298609098948f2307643c84a5f994229842ac8a5e9c03076426890890405371e7e192009acb1c3cab44d399d520a0c7464d378c8a1d4c1b383ae9a6300dc979449b8c0e076424d4d2b81f6296a692c0293155348621783b29a3b3cac733830b1e7d22ae0228476914f0974ab8825b0c8e001426548558036007c0f793c68d03076491d446f8bae16642ce846f1f29195ea7a87730485139e306989288eb1844730421d841a02f4075d8c70235009623a80251d2501e63ad8ec4804b03ac75982c90d920b0c5d68ed51d7e19dc4578ce7274a099414f82911baa3b647518681009a139c76b84a50cae229c45588230fc608741cb8ecb070239d40e1802500f1139e0a8850901d901d602580290cba1284273812b00e91f960ca818f03c317642cc40eb9d660b2423a86c905863a4c5d68ebf007e3474132829d053e0a446ea8ed91d4600a4251804d0d020c2c72a80b5028603ac26f98ab109a215441187e503c20f0c03c4d1d8d9211d47498bad1d660b2475f96d71dbe0b0cac3875b1db118ce0b086329a2b0284686c00f01cd2eb65d68e169a0f11d476d4ce7807257324d3c9a7156d2e3e54980d514792ade75982cb1d25269e5d68b8f2672341c76a8b0d171e339c73a89a71dbd288651080d301aa284a510ca21019e2ada5c7cb8f175a341e3cc89a8971f2c345c78ce78586010c5d68671048e0a7c76c875b1dbd2e3e1618b8f1759312e7808bff8eb63be25d6cedb059e3aca5c7d5030c3a1b92586c9a514f33afc70b82c71d6526a616186e4934f161454d80cf01a62eb24d2c2c301d9268ec10802091a706b4c10994903a6073c2bd808503024e3243dc1d927012196457859e90b3461c416d1892485202630381df019e53ac31447ff91ae20443b58fb9217d1fee0ef98ce88cb198c232939304351f8681d956e89eb13d4a164773808e52ea3abd31d0bf64bf238dc75107651bce19d809702a91bbe0d38749084664da376c4810aaa14b2330c6f5252518de2e585530bc654bc433886d1126236c31285e5258d178e2e587450bd2178c469456d802a006c08c45278ee64b8a270c613289d04fe195813e8907548c37a889310ce435c9708526833f181c06783332875032e0bb858880cf01cc58693bb00e62c345c7806702e205dc69587c902ea32fcc2a8d310f7a43dc69c889321ae032cb268bfe819701cc5868b8f00ce05c40bb8d2b0f9205d465f98551a6243dc44990d70f7a5a0c69c861d0e6616742da912d19cd02bea6596631125019e3e480671a6213840654067b056019c68387c90f7a34e420d80671a0e1f243de8d390ed601cc5868b8f21ee5c3c44940678f9202bc695861d00ce26944d48777033e2ffc21481e9213248f41fc85fd0672001c9d7419f80e62c345c787c90f7a4ab469c40af80e62c345c790b300e62c345c780af112e43da057c073161a17345c7860700ce21e42c48459015e34940cf81c500ca120c68e84870ada130c2da83d307aa43dc68a8c4b112a0cec402995f019265840ac8bff01e64a82241cb8f0c0e01cc58685cd0b1211643e48067285a1284690913d0c3e15a426988950a32201406481f52aa2077c5ff95f71a0d067e5c7860700e62c342e6858908b21f2403389a5135206745ff810f033e3474a168d210c3e15a426985450a86522428c85170d1a038406d86d70eea44d42fe419f80ce01cc586819d17fe043c2d681990b9a2e3c2b68fb332ca1bac10c83ff033e34e421b8d0708bf501c912419fae7243da057cb8f0c0e01cc58685cd10f2162422c80af1a3a067c22f8d3909c2345424181990b5a06745ff912d1a0e077c3b5928d32c5120e22f8d39015e21e4a188b8f0c0e01cc58685cd0b1219840338121134e268c0e280290e361d5ca6583d50b5e224c241848521ae01dc3f086ed0c6d117e0398b0d0f921ef49dd419f80e62c345c787c900ce17ac26684cf1a42187c2b9851901924f54035419b8836640a057cb8f0c0e01cc5868553227a225440280af0bd607da057c073161a2e3c2a9913d112a201444988670902181c2e688790b12117ca1886610a4e54bc0cf80af0dde066c3ab85ae815f02ac057806a8ddf269c4d186f30dde593a0cfc04b033e07123e4cd37010234ac5c78073161a05dc2e387c91a621f3e38f90b08f9301cc58683d31a2a1efc69b80811a562e3c0398b0d235621e4466871f0c26423469c44f590ea219c8f844b38c26077c41f98ca810312cc69080811a6e019c37497df0a9615bc68e8d250902133c27a8d392d061d849884591a29210dc3be85bb31f6085227ac0730f7e6042259c0810baa448c03341c19012203443288d10f1a1e242f484f481032e3c69b861300e62c3469885cd0102186c69097c1112a201446481c1192a602cc4c41c19a422e3c0398b0d1a6e34c42e697c1112a232440288930382341c03387cd03b70ce4b8040819a6234dc0408d2103b6) (ReplayFast.packedGroup 6 0x21a44318611099e116c27a892703e213c24a9d5df289e5272472c95311c953e60828e5c93c7115c30c89e2a9ef076410252d1a5a20712a76c7bf138116a62d49884a9d702647ec54bb913e1fc409c54ad820a1272a4ec45308ae15d430b8518a3ab10848ea5493912a432a9e1c19d03b24f0aa20c7991bc150f62be8e0ea63f006c00a8119234d24e649c892ea36b181c8da50098bbe114c22a84c109860274af64939a926181c4f789390b964024a1e931f11ba440431295230a96574c7c2531f8f7a4c7c507543d927227bca4990090f7a283c3a28913287a43da804c9ef2926077c5058765288227a4804949d141551062e59440a013244c91990090c364e6aa4ed36b313e27ea804d0f720122252a49ca03127224bca4987c114164b744fd939b325249ac0b888c72bfe435c033920f0f7e283aa49c9391226524c3e08a0aa92724bc2299337292627eaa4cd1450231524e46195e1105b05c438b882ca9171c7c4f95477819201aaa27c0e30dc14026309845308ae201446481f920121e32a24c3c3133951060ef8765208d50f644990d732c54fde2eb90958c3a114c006801f212a166a9f5ce4f1ca20c3472e53e3886249829f0c9dd0d3e258a9cdc9fb0e3e282a97fc71f13bd489613e8e5ca42b4bfc4784f858aae23c24f5c71f245524e67c289d113d64e6c497800d003e006c00a81df22aa181c4498895200e20140fb83bd02e24f8491293e31202572c90a979b1272066485f53e38c0e077c8aa8895100a07dc0b889130bbe0264bd153e193f6181c0ef9155112a20140fb817108a6175c2cd859f0c3a1c5c9198a0aa7373e144f592ffabba280a951c1ad22e527ae7c289d113de27ac9518a03125e18340ef84550bb64ebc1e989132b6e283c97f876b2ef2580a951c92f13f64a8c3e68453118657840b88717141620b6416926aa5ff280c97f89e8a5474a8c4e8535f877a26824f5cf8513a2114c9cd892f22aa181c44a880521fa05c44f593db0bae4d7a9edd399153527ae3039155112a201487e8171113e212446489eb21062a6a4f5c1df08a6175c83f859f0e2e49ac479920113d54e6e4e88f85125e180422a9155229a22544029225077a4e6447088f524fe23a29ccd155113e2124841527f8bbe56da84ad3bb0b313e164f7939927363e1430e845313ba280c2e78553212a244c3158895100a24bc30395b521fa26440b8927ea12b114c2ec892f0b36077c8aa860721294a8e1e983c9122646ec4c84f85a7324f6ca7d85791b0e5d2c22989dd140627ec4f4860108b64a8c3ad8f84a7b727ec4ee892f273627449cc8a0303be187c4f7855322aa56e444f80c9109261ec36e994512ed4e6e3e6939993a24e6c9cc53d588a6003400f88c32bc24eee399818ea73711549cd85dd2b6e4ebe1de8066a7370f4c489539993a227bc4ee8a0f0e8a101c3b59399141e0f4c489960311be2124a99908311e14e6694c89e8a20b101c882495392a623ea9c9c8370806595a9b5c61b2bb14d9e22a85d92b6d4d7e30e859aa6bb1d143b585cb2d1d4ce638f89c4a66f05dcc9453298e8a4a6298fc76b0e8a1bd43d1530b9186510caf05303887263b2915c78b119248aa97fc453001a115c00d86170ae21f1428c85170dba039a97dc1190421254e037806d12a54bde3bb92f2a173171c85c52f383d24f1a974d4b72f494b8e37f97a48f9f172c3e752e1801a007caff994303294b7630a95d8815f1d140574fcf8bb23f3a96dc7452cc54b66323801525b1341e6838e92a5b30cec12f52af837258ba94fc4252ac14a6e2e5849aa52f1e6436f529383b252b49c35291954e30ac07e8daa9d233a44312515ba9f2456a946c4051abd4a1630e85988ba306742e8523b8ea21f2a91acfd70bbe48d2913d0f702ea4d7290dc675311d47860928dc09c5706540028e2aa3bb4a2438f92daa303062c8c050d98ed64b1c86c94caa3ab17348a751c7a3ea47528e2ce752323070c6ea5177a8420af43258364a2d30a8c9fb82aaa2af098c7fc51458676113289ec61f232d3b363a48deb884237aa64ac8db10da47c2297c4810a5d1fae3f58ecd19651fae3f58c94a26b1bac07998fc9d9b1f041de8c9e8fd732cc3f58ecc8a4f1cac29350f58ed657223f5ccb321ea1fac57887c11e42487a3f5c7eb15e1444643898968fd72dcc3e08c9f081e1fac8668a651936441619891768fd729943e08c9f0c322f8419887c9081e17740ec97a701f6625c3f588031032441446f994d258e1baca24875f193632942b3943ca1eb0f4c65987c1193d43a62fc8516a167001c12550a7aa3655243ab5099aa920eca841c331317941f63a6835d075d402636492fe9b8f371cc5d4df581a237d4c5d4fcf8316167a7e1c35122720ebc3a9989c9f7362248a94fb38b96069c7ca4faf885647827cac0fb25413dee31385a7217d3c06851921a9de3034480444e98f7e327a259c4b319462dcc65b8a65248a32dc07684e9248a3292294c5291fdd3b363dd8cb49d2b3a547664cb7afbe49142ee85770132074c8a281ca994f05c4c9447c9880e45da274c0d11c2d12ce2598c9f07a62bc2259cca316e61f04659861315e2491465284e90f7e32d43a284b30ad65824b0986e914ca17c4655922301a24d8c8d586eb25ed12ce3df8cb50f8232cc3b09245194a1b9465484cf0966439c1e187c88967))) (q (ReplayFast.packedGroup 6 0x9dc78a49e193c209ec1418f3093c33c141448f0a93bf0894003801b017e132a4eec245048618ec00382be93a74e9c4e949db825e3b0a4eccef709da3bb24eac59f0c41274e10a81e70571267e0dc973a9333266475682ff1d3d266618182f91d7926065ad824f16ed24e63039534922b10a4087948c9213101444d91550892224c44a9007100a31d4c48417f879205fa483c5752c21058e0ca8021035e3eea040c60d019a05ec0fa407382c60204bdb807280fb0414beb407382c60204039807d13a60f4c48a407d810201cc4838903121227bc03e892f0102260432686472786206446f975f25c62752483c07d02c60d32039c07d02c624bc040898108a601cc4e48a05077a268449c8a07214a0f2438b89991f9e2622039c07d02c624bc04089d114160ef496e85dd00e64e6cae090a5141d045e0d885d9268502060b1811701021f0a473c64d0ca2006c323863f084e44e49ff83512bb20fcc39b95630f8f0d44ad682bc822f1f1c040816313021934323863f0856045cb80914525b2572c35493e10dfe3bec75483171dc9045e497899f22aa224c803860713021df43e3807d03b2058c0ff89ef0036005408b89d911ce42ec4838a9b07764d9c4744907a2aa224c803860703b203f49239397120e1d440d389aa91cf239c92393970ea2069c4be49d9a2aa224c80381d9237e23c49cb81a700e5267e0408a02920f0dac39097571ce11f1e4f7807d02c602043e389069337109495849079406282ca988a0e8f8f260497489ef00fa24bc04087c7120e280a3e3c90b1202069c3e34999a9162812482c607244d09f611a8ff4810301f449781d902c62604328863f04fa1cdc96e89050f7e282c4898a0f22660f540408963084e4512482c65102c618fc13e84530e6e230c0b892dd0dd201f431189ef120a15c4478891313ba173c4cc49058a9624bc03e89ef0af648546f489e884fb058c50589ef00fa09f44f1871f002a07fc00d95dd022e397c07e88f084fb114caf0807d125e07640b18981120a4b8413e89fd133e44cc3df89fe84fb114caf0892f130227bc03e8163120a4b842e2899b090209f44d58747034e16bc40993890f7e284213ec71f0f7e27bc32686470df609f4781499b83b2277c4cd87bf22662782482c4532bc2003400f81911a7a24144ec89db02ee39e269ec4532bc24e6c69e49538c9a18fc4a94d3d93c6282c00684532bc2007c0c8974b122606740bb92671d12128c74549e388a657844fd49998aaa4c322d1d4ad10e2260a0b1c9810eee01f44f7899913c61ef450189d1125e058c30388f11f0a491c2d187510816019a4f1c64d0c8e1bec03e81ff13de006c00a811f04fa53e24ccc7bb13321f044e849998c9a191c37d807d03fe27bc00d8015316e045c47880fd244924e68df936713123e9c4f94907833a1f1e082960e80fb24e44db807d1406251c866894703d2006c00a87c71332241c4e847c7920e27bc4a387c70b765774a5b911504fa2744214974b228a4f8477d4999823251f2483c94703d2278cbe689470f8e16ec3268647086e49b23e3c9470f8e241c8968d3c92130f0c4cc49078f8e0ef41e9890091f716bc46c994c8f8f251c0d689810f8e23ec2ee90cd2e9d23ee4a389812c0a01f44e490cd26bd1f1e4a39239130101f64a389390f8e01f4b0289b680fb24e403e89b691c316641c3859a8adb0e041c185a08a5b3784617407d8852006c00a948d00fa0462260d94f0f8501f603e8429291a03cc260852d225e188c326864724da1f0a296c9ef08ae57dc3de98c104fa14b2260c1e9225a16d421484530c9a006c4f293b1216101f64c0807d0852523489685b50982191c31f91450d511306229845509820524263407d91c215b438b898108a6003400f801b002a4c7c47d85d7221e167c0b8890707864d0403e48fb93de3e144c088e111f64c7c1e1891e91f7260498f88e10ada003400f819111f6241e1e188e891f74c7c31188fb25fe1c7c1e189aa91f74c7c22b95f72892003400d80e901a215f4707817725fd23862b689810c4627bc0068457003e006c470855711f6242438f93bd122a2254afb8863120e03a40c888f71f7e03442c2943c91f71c5c22985d7221e167c47b890702e237d22b6c98111f627942eb90b10bae10a40f484530c9a006ca46856d276351bca4c93b10b3552661c2882b284151be229864d003616649d8d4a110560af29a0cdf5133942c6229800d003e063cbab859e91f7260447d90cd21624bfe1e1899ea163172c6f5892e91f72604214801b002a4334a4689010782526447d4deb82ee42c23e3c7c7128d27b69a081f88f8f1f1c4c0c939136d1f1e31193b113021f1c4f2c61d25ed26069d8862313021f1a4c1c6f5081e1ea24c0d3b10b9627bc22b95f71306270449189c513aa5ad43a288951fa6470c4c093071bd626624c1c4572bee4ec44f789ed25fe24944f29155112a3f4c8e18983260e0ef44ce52ff8e8a65a44f749ed88ae57dc2e589ff13da24ccb5a88951fa6470c4ca9307077a26b269ed46f1205276697f89da8a5b172c29689d91a794ec69d897b6a89f019409c53b188ae57dc4f4877d086e07a43268647289e1bfc9d8546f87860f4c4cc544f93de172cb5a889310ce153c079946f0dd6275e88a85bb229114b64f789d928de14b424089d689eb0d449e241f1a3e2) (q (ReplayFast.packedGroup 6 0x2f5c9eb87bf17bd52de5628fab88323b4a1b1cfab088e1dc419a877b25661df415d8d430ef21eb4b3a8d0704ca59d439d87390b06199c33983632d9e0a5c6ea8ed91d263b542518464a9331754a514fab8efa1dec223833505760cec42c8d430ef252643a896cf052e0a447928fab2e56005c0048e7b01ce385c6ea8e75156e070c57354998efa1dec22383350576350c3bc836386c63c92a45c4471a861de43bd877d0bf610c4a41821506ce522a261c4c30d55522ec6d8f259e4a3b2a978d36d000a5252969d4af272d494600292f0a443077c84589c695772aec0ea485983aa1f646a184470ebe48848d192210be61efc0ef87790ee22164a9892d2a4431efc67981df0ee249442ec92212fed4b4e8c68daca4a35d4c9195221a442225242cc61302e221628adc2550765431e0cb91b4a11f001c9694b21acea5c9a58fd84d24a1111e3ec81d51a86111c58f8cdb0f62184c3bc87710bf617cc9308721230e57f4467880b248605c4a98873b181e10647bb4b1f8fb207546a181df0c26111c3af908f163e2c846a981f6963f423c3ec81d51a86111c3bc87710be6184c8c395fd119e202c8cf9243163e05c4a9a508f888e336a590c17523462c826a9c80d11a2461a6a1c4470efa35040ea877d1a861efc55d8d569a871df46664b8da2b232e255dc75f23451f663be8b9b0fb22dfc6a981d507762e323ecc7d91a86354c55d4f658c4a225446498009a87350c217875103620ebc1a28f650bb217ec98e81d51aa61dc45ab8bb52ea6078c30299049ecb1de43be842f03624244b9581ce9aef4c24bfb4b8da8b22e3255dc1d51562516455d4d538f7e350e2238ba29a2f06e4217908e982717ec2f98213290616d4a5147d9879e2dfa0ead4991eca07540d685fb296d07567b2877103aa111c3ec8c131aa61df43bc85f30f62345c6a1972b2121354e0ec87790ee21df43af85f30f5a1ec43df8d7703620ebcb959531231a36ba609c77118261efc61241d583aa53ea334c6690cce16620eacf650fb21de43b8877d0be61ec4863875103620ebc1a2972b2a62172c8a988951fa607548e18d5283ab172c8a98893106e1d7c0ea50c7a80e1de43b8877d0ebe17cc0ec84d123da05c4a988d53218e34b27b2cf65079e1f628a5c41322953d963b88b4683ab10640ea4d779ab230948638d329a8754c46bb817d22b5345e6a183631a2e0d1c20a8f64a2b71cec66e8e86a263181ca704f71a2b63dc2820c00901453dc630391308fb31dc467c444787921dc467c95670fb21df41e484452ac255a4223843b1da5111e309877d2ac21ebc3bd85fb0ebe06b43d88f750432522c79a84472082210c7b888c90eb61e2aab4d567079217ec3d8834d24c22d42ab3c7d92f715586201840919711f662fd931d07921114ab095670fb22d440f184471082401c21f938114611f66ab386132ac20e4c1e4875f2ad220148b588c931fe590c3c5959d037e43f4a05816182c200ac3ec8706ab3b0d34ac6c3d3158d55a6ab08843088f111c22455678efa0f24ab355618efa0f24ab05567869a2f9aab0c40d08062f9aa3fd47f1ead550e3b887ccaa6b175483255318bb24192a97d02d0b31548e24a8464a443184c3af85f3100a23240fb92210f1553ee3b88c28888f1dec3be84470f5e1ec4a3fcf7505fe0c1ca3f54f9b08e1b92a5bc7b10425527641b8840a9331dc45dc548b86320c34a3fce6b31b63d1a975c56709a64bac929481dab8e4a1a119c65f103a08caa3ed5432b3a3272a37c3910f32568aa24c2a513c230baa1ec6b50cda1e6437053f3852655b23f4c6af0fd2035a9f2c4950d550bc60a9814f05e1130e33484c2a7c32dfc0bb8cf0a7631c7c6444f118d6a1bfa71ad50b04bd158601b92e087eb118c1fa85609c5b3d7c71b82cf1e7d389e71382d105aa0b1c7884e279c4e38b41628e349c4f0b241698e26a73b0b0c1a0539ba02a5bdc2cc535f84820e2a10ec541043a14ea9a0c6390c761bf299fc0b52fb5360e2af8d82a63f005400d8114a61b62247cb5309a1d6271a861c5df013a430a29dc53b0bf939eea1f8e7b06f63a1a97fcd690ab62a2a974cce919c6156c53752e38b6e0ec2831c6fd20f2418a03bc3ed2b89008e011813100ed4b860b48190a5b30cc454f52b18c7618e42fb84d30dfe62d2953c1e9273949b638f97aaa4cf274419888f0800300a400052498aba63724f7c03313dd48be01195669bd717046f544658066119238dc1b10e35032e2e380ca8d9f197c36744678cc6119a81bc2e1206d489e35a9106a44b0504ba04e038efe380a1a6c78506994856ae78072a2c3574403942eb85d65632897c0c52f1942969178072a11340bc321905ca063114cbd950238c3e5f12439c87303252e5630f8b949fef0cd4b444fbfb2a6408a7d4d61930453e1630c9792889f113c9f24d678b8a359a538c43514e13cee30792a6811300140444f31808e5df2785c1ed1fed380e3a68e0288cf00cc2334f058f463c0e8b086ec9def42249004eeda7e64cb2745c26300be40c2744c419249139c62ae8f3a9c1f03443078805119248040f985ed02e233aa6f9c1d9301134f60f186052e2131d60d68de32479284601a936c93fb1dfc99f49ef8cc651fc10d49e9967657f455e49e38c364c22137c26f1f520a241438df284df09bc13b82751bf127864f0826904de) (ReplayFast.packedGroup 6 0x1c3c19c82d92dee197433a94a1203659043e087770e7a0fe4a5c96db0bf216c42c085431ffe3b5a231c37d224e05a416c902d008652843f242e59dda0cd4231912705ca0b9c16c902d08ce528498083f88e7f187c9d444639dda131c387846307de1cfcb3a8ecf08c617d419a84c70e1e1cfc7698eed0bf2075c1ec80c905d231443df873b0e7211c428b854b16ce418c303861318f1418e0fc8805112a18a463b4c5183ae1c5c62899510c2607e440688d1211a31fa39fc4c71dda118c1f781d707b20cd43de87c10f32119c76982f532a21cfc0648607280e07e2233c5f90bea0b94c0d44639dda118c16c987d2035118e263870f1dda0ce483183f905ba0b6c23187bd0f7e1cec39c861b08e217f48cb851b25623594a4d44639dda418c1fc82db05ba3b4c26f84c707b20ce419a956532a20d6c0168c510f821cfc749871705860de473a88b520922564a918ed4805b3a4c70b8edb06f254dc016865f1cea207c82488531daa118c23385c32179418e76984c70e1e1c5c77683d9066a1d7c3c9877d07e265446288e9306f23b3c309878b0192233c40581f29d9f52ac17a4c5197a61094640473f979e109463d44c79dda0cd48bf83f31da60b7416c82db290a50bc2638c512aca5c7476783f70bee1e4c28f867307be11a439f4ecf8bf207ac824851e98a345fc3de877d20de46541fb44c79dda0fcc16c942f290a05c41598ed306720cd476783f703ae131c3de87bf26fa06ec1d58c411ed243ac8318c50a1d72d8c5e4929b1885418ec5d8895100a47e41dd8b5c9ed3294c635c55d18c906ee12e825f0ea206ea263ceed066a0ce41f982d905663b3c1fb85f9285e52147ed82db1da65594b8e83ab233a5f6c7b4854918d61f0439d937d0e721754374956d0af6199c2634f698d1e418a635cf692ce615f474b8a532a9e31ec37a8c6a9d9f50bca428fdb1da61df4ab283ab233a5f6c8754e979d2e0db476750eb8f2617dc9b887c30e764df433393410baa1ba4ab68549098e15ea124c24906fa4044004865c8493010cb95863d04913bb619a8eed18713dde7928c569ddb0cd47698c571dda3bdccad87bd0f7e10645e99459179d3bb677687bd0f7e104c624945918993a0e78d8e9506f60de47bb90611d053fee07d81e3040a43acaa54f1583be4dea77bd4830372085c4cf8d37205d3bb6776841b0826313a776cc3f0842316a628ca43083e2932620cbcf083e312261dcadb08422b9261ac2f705da19b435d92969863022c0e54bc5835e57c24acc6dd0c3e5a824abc281050e3c52456c19d21ee4a847de889702464f3a42ec0ff0cc1196e32d88ac882b3bdc9c44401809e31dc2008415187e0eec6194415835a10c410b95c711a9100662b81ad23023fec9194349882663d2027c04f17a102c60be858a809f019c0278c5516be076442e404f80ce1e140ff87f916ca1004309895712b210540278c71069202a456f818b016119fe8b598fe869310540b880b19dda1c5c996881122d65a6cc7f404f8e8e184c20a81e30eca069c2e2871f325249ac915937b02f605cc46388cf0692401c41b95fb110221f4c6f83e30d6602c4027867f0b0e196444547f9b146019a366c6cd0fba1fe2200c4012b8a56e2200c401187630c45df8c3303c62f148998c3c978b30c41de87bf18691006ae48401187e2f0c5af83bd18a2184c39087bf2db244fc62d440188022d745e08613230e231c86b9687189e1efc1e48c40880343245a690c90e420d1c0ef861321524dec5ea84010f7e2f12adcd5b9186d5716ae295c72b930eec62655c78b961c84b4683bb187d57165df8c3b1866628c61855b9989231e4b5d8bcea6f3186c9bc4e2ba89638aaadac60f2bcd569e23e8f8f017a0552a72c005067608ec8b454bb867645a290cc4d3243149c622c93489e8753940e5419f8c0e6024c01819f03ae3d0a251c897110a22547e985c926b6128c3ae4f4381e649c278bd4bb277938e67138f171e860b2c71c559d835a57d4afb84d702320144999556983264b841c54cff857a4eb415d81ed0bf92fe6c978bf90826107c6014bf999fe2fe2ab3cf8f20e5558615d8f0b0579317e6c28c5f0aaa31aaa92c61d2eb9522e8d4907ea507184c94150f3abc243ccbc253e19192220c3c584cd0e2e147c3fb8390a54f10dc953465d87065a9a017c65d005e118a096c0bf023104ae0958dfd1cb204a4761412b825604b409a8dc88257374c0958e52a33f14dc2bd46e38c721b8a6a9cd8f08b636b26a1c61f0a39304e30d919695771864b0949d98c3e146242cc9d91c39111e30395a703e50d8e2eb84870ef245c42b293912ef617dc2f9952483ab0d8c0ea8859088e1f663df8b4086c72aec1b141d583aa1f646a183630c26354c8cf436386c6111c3df843110b21f640ea8d4303be184c57f8cf321ee225440288c903ee43bc9f0871718250d8e3d883631a861dec3be87af17e21064a3f541b882610645f243638f62522c1b182dd0f5e3b4c76e83111d650d8e1b18859283653eeb368afea837522ca0d88590ef21dec3b8877d29f659d417a82c1111a423ca4254fb9dbe0df4b9583711d95506ea4587790efa032417294fb0e2e506cb958e7aa9f71f640ea8d4329c3077c30997d924d552de73d972b285d522ea458859088e1f640ea8d43296e1df43bd82bb0ec6350aa5bd4b71f56)))) (q (q (ReplayFast.packedGroup 6 0xb419a83632452062c8c081cb2c3e06ac4b1809f18fa10043be8086813f00b41b19181035a062c0e585d92452071c04f87bf06720cd49b780350076278c634858113de310442c90ea86c7071c22587bd0f7e00b419c833506c61df491c869518ee48e46398c7d0f9e05c40e583752e7a2f443bcc0fb1ca91a564b197bf09b663cc34a80870332072cbdf84db02e2061c3bc895b2d5d1de62e58c730f9e2da47ca8bd28d2b177cbdf8fd7039e021c0b8895b12aa1f3c4b343638f7a1efc22583630e3606c42608c571f562f4c5e7989f179913063ab9549042d0d8e2008c7c838f1ef43df802d06720cd45288a55038e2a6c51697f71126401cc4f8a4f237e48e452692371485071e19a87bf067229443de8a552fee224c803802d2452460452681ad148645640ec8a2c813f1ef43df844b005a0cd436482e705ba027c1c881c7031605c426083630d2913062608c7918aa31c48df994f0e3e310477544c198fa1f3c63941c7805a0b9c04f839105ba1b243de87bf066a295c0e384c10d2b05c463c876516ca184cc209242898305c41b1cc7d2fee2254402924316cd071e0b88c57329e650c57081c7062f0f0c62441c78ba60f0c5e088ad16b9027e04f82dd0f7a1efc225802d06720cd438b866d038e54a418b8a5706c6089c38783850e6e41fc2608c57329e0d44aba869511ca4e445e5811b2936317c72c46959bae37441848dce89834714629436387e63dda18bc1cb070a0fcc7929091080231620e3c66d013e1ef4225802d062e1cdc0e382598316072a0e3c335005a112c3de87bf013e09641b182dd05d20b9c19c8a57038e0e141f98f25187e0f0c56e41c786c619b418b87372c3e13043be994f26d252841fc85b30b7616dc3a781d70b3641b422986550daa31f40e396db0992410c2a5806301e61a543bc8bc107862b0a3bcc201033a069c56d4695a00e224c92b8c76838f11e42c089ef2c82071a260c94b29063bb21b1c66d062e1cdcca98751075662d41d99671070a17cc2da85b920fe166c35584530d29096633683170e6e0b7417482e7005a0ce419a83632452096452b4363aec25c8412d877d0b2600444a54259844619b418b87370e2e0c943a88757316a5e94b3885f70bf61decab1864704b21a4c26080c701e6046c1b1877918a63c941c291c498a72b8c9198ade8ef3315456e8c531ee22d7a260c2232fb6522c2a4857f18be071e6ec8e1d0246396204fc7bd089600b419c8335038e027c33683170e6e1304111956b2ada015491486472dde029cc78948a89831ef404f866d0896071c18b873705ba0b9c0168339066a1de4260871b031646049aa81ab26d2252a260c7bd0f7e63c4b6f973d001200dc260875712951de672687791d4a0c6c72747799c9a0c649f543178ef21c2c3dc409f838e0b7417482e70f7e112c0168339066a0e441c58169006e089c04f85b30b6e1eb43a8874b2e425444ca794a107f23c2c2fc973d0a9201cc7268e110316021c2bf8a9d1ffe3b8c18b8ea69c2300b416e82e70ea20ba419a85b32e420e2c1c8833914ae4b84c9e8e571c22393c0938ea69caf0c6472b8e5186123942726cebd1d5a0c2c72e409f87224da43dc87792a22027c38d81b103921f86348956c838f0b74173802d06720cd43d98e8d0fc20e440e481c7207616f4ab78489249a3c423f0c02d05d20cd419c82e705ba3a34225955b0e361ad43d787b30f7a1efcb38866d1d9e3da47268fb71f8a07243f04fc5ab46176430d8fc49c9b1bfc72686450e6e176430d818b1f8b419c9b74f69802e006400d84d706ea3f440438eed809e31f2767c44b2ab60cd419c802d05ce0b74746871b0f5e1ecc76780170032006c05e8375010e4f8c2ef894b037a493408d4ecf80a2112caad871b0f661ef43df973d0232520c26081ad0a7e252c0e485bc9d1b1ad43d787b30f7a1efc22580a731e2027cb38866d1c9a3edcb9e96df29061304c7180371295393603986ff0c8a192424487372916014c825409fb1e2029c1c8838b02d200dc1139053013e014c825950a98d70c3475a4c6988963b4a633cee50eb63baa628c1e907f1310e9a0902b0e024d049e44c3ba19a2f4252bc339066a294a4f7cc6b18ed118ec7b85dd002a0034039933308c618c2429c1a7268d131e1b88853098e0df4004952a90a70dc4c8d8d650c7a5cd489347e583261cec1be424986e20924893906106f1092612483719d960db41b8836f1dbe3a4cb7b8e74805b112c01644c786fa5a9c1bc44638ad6028a172c645207900b619a802d187109c6c44915484370fcca3383f8805b3bb419a802d2906433410d82d907e654ac231421b9dda00b4866833503d24214a4183d906723b4c89383792a564c548bf92a707ee0b7416d8c3b0bee385c82499510a3e0ee452680d1188500b67768335098e0b9423187e506f200b42ca879b0e7500b619a8eed098e118c17287e506f23f6c0b481711da61c5c19c82c318a20b7416d82b307e20fbc70b821b2fb600b472a8271148603445a64271884a03ec51680d114ae1efc5288f691f8900b67698b63179200b42128c670f7a31a210dc37902e2086c74685fd225e0c5418b8e4d0a7a3a7210dced51db6086c276881f16c62f244f7885303b242841384c51866a3b4c75983111dba0c247519549061e39521bcce9306f239d23f2c33508c6) (q (ReplayFast.packedGroup 6 0x12ee57283c3189d0bc635587c10c2a1754372844d2e423f4403bd12f00ed098635585d526fa5c8c13082f089635f7cc0c971f037a198430a87bf22c21ba42b787c1194a12c425d96e7148512ee3df9161194a12c425d97df30325c7c0de81490d561ba42b787c10baa06141c2844d084e0e9c6548c35028a0364b15901925c6018a654c6e528923f4437dd5891bc112eebef98192e3e06f40a486ab0cc21f0437485d5029e0294007805520b61d3439c83850756278461a903b084e0ae2258c6e90ade1efc31c863b0df606f439a97df30325c7c0a48661211e063c008945504be0dfa0dec6150f7e4584374856f30321f042ea97df2f0a166487980450c7619040de84b10976650cb968ca52b4e17f426e8f8f2f953296216923c897717540de86e90ade1efcc0c97df21e618e431e81490d561f043aa826104ce019c6328c7f18fa31b47628c60896306f42ea861530325f7c87986390b325e1402281490d561984435818f0022097c178c267187106f6374856f0f7e1854c0c97df21e618e431d85d50c8218f42cc9785008a052433091610f82545405284b11fda003c008875509ba232ca5199432e5a54020a4c6150f7e4584374856f30321754bef833b2e860bc459081bd09765e1487980450c7218ec33486fb0556053c0a48ca532864be4ae188cb0f7e1f0437282bb187e4124a3e947e994b0cecb6644bb96421cd425d9706837b5f7c2ea861530320bc4590833b0f7e1ba42b787c1118657843969707089a053c0a48c350dca378465984b32092418c0de94c100ce5b1c65a8ca51cc232a2831d0b3303a0a92824c7bf0baa1c041bf83a7874e0ea46504b21a02a2382178d7df0c2a0cec33086e90ade60643e085d5227e495cb8f82f120c5290e9b88a4285e35f7cc0c85d50c2a21ac19d87c1227e495cb8f90490cc21ba42b7814f1642423cc5c922f21d60bc48979035058148be30a87c12092378464650b399421a443aa4b218dd25f7cc0c85d50c2a0cec3e0913f24ae5c7c330856f1641418e1558b21a02a42cc5904661afbe1754c0c984b0dd21efc8b087c120c657cc435856f0a9633ec6768cf917e2338c24087610cc121ae3df886b245e0f3463f522fa5365f7c3e0981906d644fc2ea833b2c3248ba94dc7bf10d64a5e1e78b48a50b06246185257a9724c3a77bd0cd1ded21ae374856f0baa495c4359285079e2cd2942d61924c70eec033486bafbe175492b886b09020eec0339619079e2ca2435c5d530321ba4435925724c6133c3a287610a964c42931c3cf07762cbcb0c8066a4af21acbef87c130320dac83187bf22c21ba42b785d50ec2152c1e783cd18da2b8463095f3090219845e8522fa686025c0d782ab0552629c5905195a0ce232a89fc6150baa4dfc33490f2a2671204330c425020a1982875c33b0f82606487586152fbe4124374856f05de44bc03b844ca1d71ba42b786150baa5f7c80a94b91642230c859d5e10c961c3452150a1a9724e6cb53950290d75f7c2ea87c130321efc374856f1b7e364c6ce8da9079e2d1c37a886aa0df06240b1486b8902173c3a291f110d616bc1e68199268631f2831c6412eb243ca824c5d52dc64be487941cd8bba06b40e6503d8c2e465a29dc05d0bfa14ecc9a503ba88a0bb46174fff8e424ec27fdc22704420dca7e8c2671e2630ba7e6d48909a6382a72ece5d29a13f2ea4b87de9f8b1c2c3aa4fc3aae255ac0aa4e0b800a003c07743079ea20c1c7324dc39c16070c6e143fb8eee0fea7bbce93058b3acc1628ebe9ed3115422b854100e53d3e1ab90389e1b1ddcc5f4eed81720afa775d41f048d3b3e79382c51e553a9e2f08ca09d4b002c00e81912c3d3a362128db09c5338a4b52841b184d38ce7b18e47058e3d4a716ce2d1c663a341638e429d1b3d3c719c2d5059238ca72ec017001203ba180c3011e4d1c56329874d00420d7c38a4e598c8a1d4cb1d4b6d9916323c5b68c8524222f5a72bc17d23863f2c9a54e4f83925752726c011000a065271cc17d0c1a38c67e691c29c535a946034e27b2a664ac70ec073247938462ec8c709bb35cec1d9816926a934e69088bf094230abc69c4377806a28441bb4c3f9c4e30fa6b5c1df1ad5373e15c93a7018608426b5c74515731dac157841b1572468269cc41b1d6931c630e92051c0a4a12634c61d0b41158e9d28bcd0ac5317e15d82b90c7642ca629ce050b31310620e84e6987f38e461f82d71e1930fe71482cd1c6130ee20d842119712f3600b800901cd2f2e8518802978f001ca6d4adfa4c60afa52bd00f01e20ae252ac0390485293e5b38ae118ae31f499b8c72949b18e49664a43a11e62e4a2d49ef88563b4a4b3c02d08991d3e21586a920561d3c9b443178d1655b418b471b885e1c6a4b1c4191ff5256e69c827704d23a624aacdd5051a3b62472c1cf0356252a456c1712d3921660378bc6805b0cd40168c69080331fc200877b8842019a34ad0d503623f0a200cc7f32b2109461d431783623f5c35540878fc648ba016c335010e2b8419a844b005a027c1b1402d810e295c3de87bf066a00b4200831715bd10061b18ae315862b6c1bacd6b2fed0d8e1e18066805b112c19a802d0f7e1ef404381c718ee2b8463e8c5723f62f420ddc1bb0755071e89c97a506a206ee34781ba813f1d440dc84c10765021e22587bd0f7e) (ReplayFast.packedGroup 6 0x137c1198dac8fcf10b4ca984008edf3b4c2258ebe8d9b077c34d44bd855a5aa2253c6c92dfd08ce5d980ab894e366411984bd01561b346ba986b27b610e40d68751172e181c98e8217021e01cc91e846b306218a444a88050e3343f40b893452a7d1b3625e8067077a35d2242c7b71db906a63b7888b0352121444046af819e0ccc9a6417f87c60f8435786cd31dd02ae25384bd015608cc38c8393037e35d40bf8c1f22aa100c0b0417f894e08cc25e8719015635d41c981bf080a36cc06bc16122a902ae25384bd03be181c0558d752112293a055cd99094e08cc25e871917ba307416181b1037e077c3038d99080a22b448490fd03f22a6c0b8802b30ae53acc1886291272224c055900701ae42fc3f381a30fea05fa5eecc0f22aa224c80389c727562a6c08298571add1c6625384bd00ce0ef438c8c0e949f2f748aa889f10926512339cf31072219ccad0490983be181c48448ad9006201480388951ef5196e4219082897b08cc2538d99115a12f432d483b82e23d0a25ec1ad0862085c9f185f90bea1ef40ef86071b661d948aa945922da225446a88051192502c921878d019205c4364875b03964f8428f84bd1db1196e32d8a9b094e45544499007138e307232dc4a7046622b432d842f21221ef41a281df0c0e293c41d91551126225441b8805119207e46d98765051e1e3241dcbdd196620ec8aa4a4f8466129c456865b085e20aa465d56d039520ee4498837083263fa32dc1bf0f7a5324467883b22aa224c44a9007100a196c90188cb17f522b645684a693f3193c01049f5a152019a456d1af1b69209e98491548e336164996469b8e922ae21c7d601071d196e696932d183d0bee46488050eca490c3c588ad03be3fd41f242b183be6022147c2cf07c908ce1198c3f167508ce61a84a71b32495c3a8842f0c46181c3de8b3b226243dc44a88051192224c8039395183a06e495883af068a34841268b97112e209c41b81df07b227ec4fa89f91b663a9c3b292332486502c3c698ff15360f9438c80c9019e1b2415882fb2446196c11996ff149e01b434d828ea5632cec8988cf0a53f455494dc41902c3224c44a8837100a23240b05257967648c687b889321ae4e8c6da522f8ed61d946db5203a65a30727fac2ad1fe942cec80949d32893f462099902894f2ecc2538d509a2310e43a89021035a3f74048818723a256da4d1c1ad2102268a253c4a71fa2344485951e981ca5a2a875d0cd183942cec359239183934467e884a71a2235d4311985d2f69344668890a1b0b6019a688d15f1a214226206889b08920ca465550498a9201ca7e8cd99094e3b147e884270d2a3f448248d0199e2188c39d84270f86449c1be909100863402824d04920c71ef46da4499912e221444a880503b2181c8fe85cb093141268aa842511261e9cb1a97a70dd61bd40798a9b2b76368a7fac805119207e43c680c92d513f46762915f1efb11144434ec5ac0a30724ffc1d90c0e10942d287611b65129e5d98d51186a43344ff8b3b21ee224c80384a70b9a303c0ce92a1087e03ec54d44a7894e3072753c75103725314c95931d08d63a9a4ffc9ff1aa1398644a915293ff30d486689fe9843188c3e149ff986a109c4ff8b3b0c46366487b8893200e35546fc8e6118423ebc0e38e99866a5bf2730d2ab01e6109c1a883ab07e64ffc3e197a51f5e3c2c0e391750d82497c3e38235066a06d47db8389032200dcb834d559aaa2cea4ffcb3b186a36644ff8d51260e35561e78cf093ff1ef44ff8d55255a30124ffd0f71126401c21397bf0eee1ef430f8df9184227fc95593c301e603ec6d28a9b09a615a42a194352912123417291971f3a410c070851c9bf34ab460e40a9884a02a26f3c607253d12663a284989bb7036c9014cc98a9216e48d24c73877e31ca654c50905ed313e91b8c1c8ac30cd411a87f31fea15841514c3f87a635d261ac36316752c8603383b919e12c5606781f294872c541e78cc892af107c4f748cb88320582435c40302c119860ce93b48a5b0abc1ee44018bba4d9446580372bfd05860ef98ff0c2649ac921940b23d205820a4c6f51e090516bef85d50c2a60640a48145041b2c848504145afbe052435587bf0dd215bcc0c87c1028a054c0a883390dca083425882f118fa319463f8c6d18c210043b0932889633df478f82d71c810bc6141827b851a3732130c6cb2fd908363558c2f23fa053e6ed82811d310516bef8615029260643e085d5028a419ca4b8155029e08340dec2f7037a0bb2106c6ab0dca422461f8c2f23fa255c6fc827b1bcd053e30a85d5028a419ca4b97df02921aacc0c87c104ce40ec0a782f7037b4be4b79414f8dca14b20a2d7df02921aac33098190f82051400986410446089432780a50dbe0bbc6274145afbe6064b8f81bd02921aac33087bf0f821ba42588145029e5454052805500ae3fb47e296ef05ee3784a24414589625f7cc0c971f037a18540a4886b0f7e1f042ea82610e6a0bc42269721028a1b948138c35016e11f41068a42828b5f7c2ea8149303212c4b9086ab028a313ea248fd1246237820a2d819037a1ba40a484b10baa30d40a2972114871ba42b787bf0e020dfa178d7df30321854374856f0cc205240de84b105e21c5c35587bf0f821754226972107fe099c03b82ef0d9212ec63295b518f9))) (q (q (ReplayFast.packedGroup 6 0x43349d7417f9aea36d43a295332c1236646d189091306236c43691f10a523622066c1ad1aea06fc8a487bb1aa236cc0ef84030c261d944fb8a9b0662420c85983c9269a46c4420884301a2033438e8837100a2324921817f0f1927de2ee89fb13ee0f248dc8cf098e7177421c90e50eae62bc7f790292b6d313e6ba8c1d087e5f2454d4719809235d43638dad189e30743e5871915364e641de8d512f6a319e8df80668e33455444a88050c0e48e438c8d50989f35d46d691551126401c0ec9381087e2a6a623c0ff0dd9126630b84990c6130feb609135221530d6b0c85b1268a025c0d890dd3042060491e969500420e7c60fc10b00c52fee0ef81f8967710dca4648338ee210e497e8527106527fe37598fc8d8f1b1c26c48878ee2043c419c6f90dee0864369979723d51b1e1e98b3a8ab311ac82144d9809235d224cc43903721d442b88757042e40a431785bc84671364363404980922eca06bc74d075d012602480d72c0a307411988330932366454d81d91b8d1266419804913fe1ef424c8445110e505c6da4499809220cc0ec823301ae27fc5fd87bd1b3218442139401089a156419d83390c5222544029817191212646564bfbac0a30746cc86950f7a11145fd8a9b3176224c44391651b692fee6cc869503b21844222867f17f636642a785591b46306e2ef80992f3d2fee3148893200e456444345598ab23622590d46f05dd27fe06b80492c0a30744ff804901ae20cc5908c2093ff035c02488331a02581460e89ff1b6a1a54590c9571ef920ce41987c11b5920ce59088331b66012406b960517f63072607c2352dfe3016a5e82ee967b06bc0e94b39af8e0572590c04901ae06c421388330d2a1f0c2ee95ff26ca00dc0ca835b107b0eac348989c8cff061c61844018cfe235a06bc0d70f7a36d43e08dad235e354206bcd510092035c1198d99107a27ec4fb840100ce1efc6da85dd03be06b430890a9241e33c446b91b9100a54b454d8171233120f66d687c31aa236cc3b281df0092035c0d682331b3210c410b85cb24922a6c08790471b4512b631e86a681af08cc6cc80d7095a2a6c6a88c1d16421f0441e4b219aa203446d989f39796502a256c0d7095a1f046a88c1d107b48446d64561900a290a256c04901ae08cc6cc8d51183a36cc8718dad196e30746a88db321c636b42ee841d0f425b1c4fd89f7095a18442b093a30e8a42ac41e856f11ae5d4c655863122d6232419c85f10bea0f8c3c6844d29120ab4364844305e655ccb1549f1846a3ea206bd0631aa236d40248c1d01ae20ce3df8dac81af36cc20c81bf3146035a024c04917651ff6803842528bd0c0e00287fc80932cec1818049219a0d8a024c0490f8220ca484cdb50dea368a419cb3b00921efc6da8db327ea30723e3c42531610c0e02487c116760c0c1b145618ec2368c6c48745073b106c94c43039b6601241ce83031aa2439c0eb82331b32158454d920125b6200a2b0d0e703ae36643b09843167e32aa1cec39d167512b60ec81df18090e761ce89091aa10e7602483038f7e36d2024cbb300922cea17dc0d11ce1012617d84ad0ac210a43bb81e907ee0d143de82331b3236b487b88931066435c86687c7153603442ae8db5009206843a484210f520e7418183191ce11f1e86687bd122a019c6da8ecd1b4515f6b39857c8ac336b425687bd1bf236d2256cb3b095a27c459044ad967627c425683c31a5912b617d87c713e236b43e182331b3243dc44a885d195610a40f4877d254e12b42b08c7300cd27c617d90cd0f8f1f1c59d45f78bee17e41fb47c78f8e1f0a42ec8c9100a605c2f684e08f8f0bec119862110ba1f1c87b8893200e313c03347c7879e08cc678842b21e23ebc75282b3056a071c59e87c70c7e5d5242ec85d1a520f0c59c485d9672306c119862105f606740ec8daf13e627c41e78cef10ba2cf6213835121e21d44bd28faf22ea3c2c36081bb20321f1cc689671071200f4a0a42fb9aa22ecc59d8dad05f62cf49184b3f8672220259ec7bd1b65290e0ef981685f72ecc6d68a4305f63542584c71707210bee6d682331b3250dc0ef82fa9487290c59d93d719e10bee30792490eca2a6c59d90f73086224c44a8cab106e0ce417d431d855e0c723fad9630dea03fc781429b899a350a119c7f504663b1461a823321d61fd2119c2330f8208cc92287f50c2e1efc58495330bba18c42b38bb315360a6c60781d9167a2f746d94b3d8b9e509c6978da5034e4b4a14dc5dd2bfe109c9b280370d2a1cec0ca801106b6028c1d5829b1b6a10946334b09976608cc3df8b3d16122cf411987bf03b22cfc54d8db310e236d259fd427033a0f546da8db303b21d849209185188e0ffc8a24b3d967608cc92287f50c2e2cf489186310ace36246aa8a9b00de109c0ff90f106a2113408d913911620e24a8592d501f6372259ed0d51aa92c2659e8b3f1611303e6c68d8b2482346a59fd241167d2fee6da8bdda482019a3fac7f51aa1293e0ec8871b12e21c4baf493981e61bca34ac4270d2921766d887450ec23a348c247f58fea08cc30b89392a6617743e08a9b0c6248bc92289f713f636d42a585671b12368c3a28481263630742008067082e217249cc7f5167636d47e48c1d0786019c216918a92133f2460e48ad871a474c1794881885a11323fac7bf0467) (ReplayFast.packedGroup 6 0x9ae1358f88813f10e404f4d218ea23482319c36f0c6513b62179090805f13b401751b387065b0a065c60d0195467e2ec9256a02f173cb9f4e07803e51e2530c9512e25183e26f8a608383183c0e04df38bbe6552538c435202d18ce13a8632914f088c45347ff883a1ffa2e8c5550ba114d63098df28933111409084990f8a381c53893af245214d41e48ccf17e6077c8d95053a48a5f8c6504a71888a1f1470381210dd218542ea919f275e06c40b78a710ea256dc21a9645172e15ec7859052a33f1754bf19245088a1f1470383bd00ce06c43a8843519420eca703c49919730f4c5a341299c0e64c409491e08b2318542ea82f705de02e4bcc449989324cd42c8465b835a46022c8c591233e164422287c50932048429a865b077a0f2465c44998b2212648cfc34d26bd12662c884450f8a12640908615233e584c9d781b90ea210e410b90812e3204628cfc1210dd24e6c0dc87570872467c10b44998baa12649cdc3d3077a196c5825225879256322c8c591244a4cd691493aea44b164437485d5088a1f1491c922503625e9453895b70d1a12d40e95225869a4cd22c8c34d024211149cd87c50b224c520e3c435038d164630a92250b214e6e1a697b9219a4c529cccf8f2f314e0e8b387eaa6f70cc450e5371900a60223bfc77f2c794d7e32d8c08a66b0ef41e48be4a653184c846926b18194bce902930aa44b10dc0f4877d0c2a4bcc8cb9224a58707a43be91a725865e9298ac3d315a513fe3bb8733233613fcaf052f38c2a07a43be85fd09aa135c21b83fd25e617548f9928b0042469402e8fed29fe4c4639a97d4992b17f427c95e093071bd464a89828b2307a42c8530f8cd21a9a8f9c18d13c5440e30a8469220615c48f98f8f31d54c0e6ed815882df060c0b7527d82e26152434c81110d249f281ed03d091e410a94cc5750c2a134c81e977103d6376cbfe904299d710e40dc8fef0eae40a410b47ab8c26201446487ab19d5311e37a8c46a4df1d4c93751678c220354194934c8b53155c37a85a8899f133c94c511585f23a8a824d16722291af622a8457209114fe2ec95b72b821d440d88d5508721a345cb93030f9a1874c8886bd0dfe14fc2478fa31fba40440c4859ca6071d440d88439172e1764adb95c103160744030809d20523442975c7332e614b8e3978faca5c31b4c8cd52db80ce29bc55390a915014b4e9c5857aa59b42a46ae52b7866e614278ac6131e294ac6ad6873f044e1dd23bcc11b0ef1421e38b9086a55f0cb461e52998a9a4ada92bc18913c548c61f9946907f148be5f8913115a538062688e01100a169c730465bb0a6196a912d44b1f453a9e1868edc9beb3a9c6ac40a7814e37522f5d8bb1bea371c2f5889502e217b422c88c9307e1e2a2f5c0d13176371c44a85eb10c63e428d8c4032361444e20191128d7b41dc35e50eb80ba14fc09646298a9e18a4a385027a5f2409a4fcc1ad21ba07a43bb90eb309a17f44fc84dc8c534cd431452038a8601ca80fd205203d11b6236859ea3ff3b7475183191ca9342e222843d1a163b4a416d07f105a443a8ebccb9049e30ca36ac6d504f1409681286e09d1b18347464f7d88b2475a694cd290c61234e0d688d31ef947c682c86dd09a6159c8f88f611a86511c7db92252c7d45260d8835109b636cc8a4957b208602149b248d3835a234a8f8d0590dba45c43988f60962b1fac58a91ff3005466626d991503d2042caca81ad21ba58240399198a3d7025c99948d39b6608d446993330e321b740429495025a0bd28ebc4cd0a2d46668b78021030e0732766cecd0715462e1a890f107565ba415a86912ac5452615a82b30caa00843a9955ea26b1cc49af4f0188223c02889c0d1269944360c3823f0711442e04b97a29a1710242018d0aa1f70b5c70b4e698dea39a2875c10f3229424e84190932341438e5368a77215229fa85ec065266542ce3a493b8a157038c9a4509f811a45a2844c03722d1418e0be945ca08f03249c1502baa8a32e27f4c1871fd13fd60d7807f03a53fa611f83909f53187c8864f7d810a64940104f7bb24e625a739c70102361bd47394f618c2e4baa798c6af0fd53c0e11a95ad1d9b475c1c44ec58ace1d02761c5bd0d2263e258acb150fd53b0620490fa9d4f42a467a4ea58aea5fca746d09f285939c6a15858a823b1d249c481a70239399e2ee95c103621d44b11843931ed13060d887512c4610e46c482170982043c0398c349c3b0bf41ee49f18bba27c26fcc6db2aad102e0ec8329081537266e78eb29b6b03249a44db3830e639a6d8c6171b5f159c9294da5837245d26d1c40d1d8136360878e1c9b1701cc95791130bc136263a884392b6535d673a8ed50b0a3b7a6aac751087235526b7c685296640aa6aad5430f710c4e73383131e7d13f627e850d0bf9354683d8de093f719144fd438f8d920e3a030c1ad076601849818d2f8d2240ba030c68f04be0184adb4d2d82e261d2694c5f50421346e0a9851a8817102c0d38f609a03013c63c4cf1809e2f4a677c17d290132b650e8f99142932aec5e8b18991310240334c4f8afe3b0a0f8cb3516522d1c597876503e12a6e2a98b2893f7192c37f49f7821e3fa2484cc29217a2fc238cd38b02260082363c745081a61ba0bfc049019b1b1c6ba8719189e03346da817f15360cc43e48d510a53)) (q (ReplayFast.packedGroup 6 0x168c29880c119720ef41e987a103fe07c43c28445152e23c44778a2500ce3e243f58329187d3e261a885270bba1ddc89a914923e114c665c85309e7f1c8c4454f31a2224b1a746d097312d366630686111b31342e0f887bb154e32e6be484dc908b0d64ad644dd89ba21140f886190182342c2ee8e8d02fe30240ef876b2c06235c65c9533182e18c4bb39462997313744228e8d1812077c3b584072c06235c8b583e3055a2014060817f0c1a07c45248cb924021f245fd8c17064a411a746cd0b0bba1374422874503e218647468fef2a66305460b86310ade260c60c4e8d89ba21146858a4903e20f245f880c102fe18344a189470eee17743d0844507a20ef45e8806706a2149ca82840f229232e2685c4dd262a21164228d0b0f4207c48b086190bba18c41e893332be6025c4af4d0b8a5221140d685dd0792342c2948daf818207c40bf860d0b8a1d143c283c9150229bc0ef876b2c06101c55c88d70fd645ac7e983e107a20d147818a529a170f440e79333006e36bc0c083c903e221142948daf018205fc30686190bba18c43a2840f212632e44d989b71a1536bebf287c91999342e4698c56908b0f4c42285292c1203040bf81f107922bfc58c8b3503be1dacb0187c911ae0f44bb38ae1165e335cbca4ceba60e0d8a422c3d3108932e60f887850fd63cc4c0185ed18e75c3c4204845908a2c64bff87c8908b3e240f89307275d13760f8884518e61374a9981f10f76367c0608cb902fd22ae3bb9198839b4ad445581cc99731eec8b086190bba18c42b7854b1fde28346ca8dab23d654e42408c7f039a1a7c85b4c7383e21eec675490982ee3a32422c1f10f7631cc0f88785088a33ac65c884506821fac4848a85149606b41578dcf1e7d242642281f10f0a03040bf860d18e6357c0ef84031e61211655381f119d632e4060817f0c1a31cc4848d0b03be21148898d9e908b07c46398ceb1212342c36e88449a1726f46854845a48a33ac65c81df018207c40bf860d0c32100c9a680c91b5e17740f884dd1b2a36ac2aa88449a1732e42ee8619088a26ec60686311a163afc84d93650686061c0c088d2a27755a4b984ceb87a62d2265cc331154d31ce0f893af0f764334615490983e20f248f044998b8a1c7c73841f183e2111421f890883e312640f889092f9a31cc9d74909921207c45524499997207c61a684992f9a44ec9d781f10bba399c604992902e2426a0f8c49912125f3489d93af07a646c4569875107a61c7c30685c5037210e4b048b9700e64c743ab924f247a17e43758fef19d616f4317921d16322cbc59a8b290a9a07c290ec0e10a32583428e51b18ea20f4c38f8a15143e06e421c8403319a3c5289dd7cd07a60f249d7913b247246fc5f8513ba19a2b4a882c3bd14392426be48908962b135c54e490989325f344848b15185232e46ae81ad0bba18348418843100a487487e4b15985248e465c4909af9a12644848331162a40f438f860d23623022484c4992f9a2c5481e85c5275e46fc484503d9cce4eba58ad31507a61c7c3068b15066246c458c4b1587a60f249d78da515fd1b1e7d3817e89ff1cec76f449982fe0306222849909fe46ec06083c9162a40f4882843f0d8e29a2882c49909fe0f2481e91bb17e229bc4c8898d217b06b49b04c3f882230fa81ecb150e8a0f24060849909fe46ec8498ccc876f0edc0334f01a732385a422c33101fe420c42287ef217a04f226ec7bb1855030624c84ff237618540608fef0a625f2478040c1893213fc8dd844509ba0ef403380c1087e14c2060c0c109fe292479086ab1de31ab476c44dd89ba126427f91bb02423c040ec83c919d24ba47784f018182126427f91bb09692c5624c87bb09fe46ec1e48cfa89bb137424c84ff2a6646ec298c3c914dd137626e874509fe467c24c80c10eee46ec25a81d9079210444c8898d2702168c40c8ced11be40f42b392793299137627f84990f7654cc0608aa72f9230aa25ac3c917e1030627f861509321ddc0f485fd322a030484286e90a6217544f281ad219a48e4b2284b5162a1372297c6f50a5d12d6321864f0c961d542de805d096a59a258ac4ff0932185484287770dd2645429885d52a6656723ffc77525c113fe1e984991f1261540b887330f0a13fc56981d90f762d2420887ff16322c5459783d1077a2b84033978927051ffe20881d90f0a428c78087ff0ed643d4401916b07a20d140f983e315c256b416387ea962b2c5424c84ff0f762d243a28ad303b2243c9ea87772532168c59a4b1589fe2b4c24c8f890f762d24208874530aa05c439987850baa2894bf18b15166a416498d8b1889ff126430a87bb16921d1427f96091fde606459a8b2913062cba27fc4991f121eec5a4985502e2289427f8b2f0c220ef40339307163244ecb0144ff89323e243dd8b4909fe441458c44ff83d213fa92bd41307f147863dd8cfa9f130f24bf54a4589a649bc9764499888a4ebc5228f890f8a126421f8c7398e630a224cca4509322a927c4ca45275e11143e28f89087e30a43a885d50c2a06e467585bc9f13126452283d3144d29169d784990baa11141a683c907a23e2491487c51cce2914b0c8bbe9f130f4c1a693af088a1f1456987510dd2175430a81b9263a10e43ab809f03ce085c2de90210a6633ac08c4d3d880a34f26f4c5511bd1) (ReplayFast.packedGroup 6 0x6c43fd88870ea224a44de80972c4621ec0bf8fa7063a0c94bb28cf3046a45d4155844908aa210e93f974a8893025c7b98255046a0aac29397170da60bdcae1962b0c760604bce86a6863b24a44de833310f605fc4f681d9081a60a40b8979d143e149c0d88751012e0c748e8962303b260a40b8860d018211249a68843019220147e98a031b1e211c6cd97ab302e1c5cb988cae943f0304c2f431d81823e9c679840d063a0cdc11a8f731eae5c1cabc431d83b203046d38d57195e01f4082831c93db21ec0bf8fa7018246fc67949bd81820f4463b487b818246ec43d49bb879a31da494c0c1153d221e0608dba908f187c2b492532ff21d02419d7c90ff703040308c228f9337d469946af80e6043c90a4061987e0182205cc93191624a464c440983020d4c93943298e2e1cfa0cfc71f29c1021eaa480931fb90186199808700c245541e8889f10920ca40cf8121275e10249d78329033e04848aa8895100a181c205931d03ae07dc0b889ba88131304ca28832833f0ca48aa889f1092067cca28a80833f455444f8849112a20141e88607035a033c0cf82b103e6157c0b88c572f363512194d155113e212484283ff2f610c7e34f8d8e80c3021c1618333035a0304477806124724ebc21c875109824c745cb821703ae043c6e4807329d231d48c6817e80c323bc04382c3066603042228329110e10240308341063e10e48488d891aaa0954a7397bd0ee21abc53f84031e811abe06082c306525ef41aa9953088a0d0406782c3018238dc7ab992301da100c9ef89af1f3a3c4a18fc0c12f7a46ec0bf831f077a29da18fc60d01820ef4682840303be1aba030c0c106520ccc0d684450ff610e43a88d8900c209342ec8d5502fe1bacaa4860d0432075c3e48841108620a4402980914fe100c157831e8ff70304bd44409910e0304043832911de0b0c22284371b4a0d0420480cf0682653c71b93ad01da57dc3e644099eae102453b453f81da186ca6c4111a71e0bda043c0870a5223bc9d787510872455444a88050c0e0ccc29f90fd02e20ef4423889f109223244498837035a1114c5e840307a2168c1e487fb0ebe4bf44dd8a6f304e499c529811114c926ee9a2809e8a7f211c9d79155112a3f4c06084450a7e05fc8e18ccd09822a02423d155113e2124841884682231d4421c9021035a0ecc347909106aa2e5c11a81111379211e42393af087242441aa81ad0ea20ecc5cb81210c0e0304222833103e21dc46aa89bb193626dc3a88439204206b41d9868f21220d545cb81210b9608d408886d31fca0bd406494951a22177cc198e9101fe35324dec0731fca1b4c17a80c9292a27b24ddc68f0686487caa4825f0432003c00a85f50e061b4c3cf838305dd211e8aa889f1092420c1e48ccc8817455444a88050c0e211c87e817113764d14201840a93770f24539484787923342419c9bb137a2a1461a8c5a903f0d447e9978930c23c0c38b817103164a0c6db44dd8c36451a205c6070b960f249578846810f0ccc0608445275e43340f888ef0a7e05fc04384c1263a075c8c68cf2810f0ccc443843901824b64222853f02fe183426e80870682102a043c43910661dc497e8d8906d6030496c86eb046a09940ef824d317a100c4208f571e364d3441482972a8e0c8c6fd8087103d20ce06092d9088a0d0c20541118ee24bf46c4868f087242441a981ad0ea22e5c41986f702225e5c7f48020910f030443dc3c919e521ae0038b148f9311241e8840318a913760608d568697184c8c34333818221ac199834b09ba62dc5688ac522aa227c4248531881e5ec226ec34b06661114298843f10d62b1456b9155113e21241de994515922b2c8f1922488670f1458b434b818221ac5a09155113e21241a5979519550d2e060886b275e0d2c983984e869710cc0dc834b0ea22e5c806440b88063d5a199c40b0666455444f88490f9221ac26e8a1514321044bd844dda2aa227c424888722aa224c80384dc86671f24060886b15de288c56880cf06660764208934d3006179463947c990d61f243039155229a227c424887b15d6287c443c40f300521ee8669105219a1f248aa889f109221ac2079803077a2ba23e4c0c110d62bbc51183330f922c5c8669868881728942989155112a201444990070c0e102c26e980903b22b4a26ec86b10f62b12205c40b018221ac8668b410c0e455444a88051971102e26e840b09ba45544499007077a221c564440b90d603045778b0b08162b4265ccaf1144a0ac458c44dd8a62181c26e81e90a6221ac65c877d1676275c21b98d49973455444f884914523b0458848bd8f4222f2656cf030e6605fa435c86b187f1e84477c0c1117921ae435844503b214c48aa8893087e401c9c08a24910f07640ff9381195921ae0f8853110d62b4c9d78b491632455444a88050c0e2fec0648751087203042228d551226243c0dc889f10920f44c5e83c915c20c94bff8d89075e2bfc11a825506aa221c7f282ec90d72b4c0f48b49263a4eba2d1d7e710d514c60608b4089bb13742e58847077a4dea26ec403077a2c120f8d7bd0183111426e843f018232e46d78d0a818314c426e8d0b19720ef420883d303b207c43c280c10b461fac8b38a928b471ddc3d081ff088a23c44778a2500ce17742938351226a45241e88a5281831374685874503b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1de619981d911b60ccc65a8cab195a57fc0b88c910362185437485dd084e1de422696390ad60cd4016989d227e08344ad4cad995636fc0ec80671b3e4564707881099571774bf18778992336fc0ec861303ee2034468834b1abd1de609081ff0ef132260c4904298eb4804639d7a7100530fe30988450e420ffc450870f119e05c486f4c27a146632a53ac43f14e9307639391ed162b46244504975884a2112199c975162a1f041998cf297f7106c37a8f74962b0ccc57cc06119b50cce1e78332873b35046b48d6d1ae21dac1ce4af78dea35c2573c06115152b46269994a95930ffc1014a1f80c235024facfdf24ad12f606484bc93db001411b909e937b1b7cae1497586661f143e18975079e2fc24bac3cf19f2592c87381d712ea45e40244975a1ce075c216948321ca43340dc83cf037e526438b90110c2633ec45088cf101607dc0b880d72a6925c6214882a91df0eec69d4349a59a019a199c333069223bc4b88c2312ea32bc216898f889a0cd477b440b996232640ef840a92eb33cc6dd89f52c0a355a4b8c33306921f2a4b0c6f50aa203fcb0d48ef86660d245a048dba31a01221a4c3490f82018460887c111de211c46d817f10ef01846a08cdb0e8a468443b91c291b723bc42387d5835a1864b2285dd0c62152c3e080610faa350466d87452342236c43689611ad22aecbef92451ae22a2cb5c8d6c92c327444e681ad0bba0f3462e8f211516460c9998c47030602149c68d7091df1f0486680612f5914be6b4852f1ae1211e3e0883b80c236021a4c7c111790cce0308333193e32cc309834919622bbc5ef9605035a32640ef840b085a439c77b948321ca085c840883a86930ccc65988ef108e0d245eb8be328fa21121a4cc8d00c2327c4948cb3069227d418e8c9086930d2464b484795d62bcc4238ae691df018464f88ef2c0a2f82477caf3158a2b9c42290cd08422ba2387c5d9036254c42ce874d0e1e0eba2d1d23f26510cce19985a30f8520eeca981b1103e0124703883b0931207e2ec95d919c1168e477881f12c21f144948be717e62fd420d85a292c31f144948c2b185221144aec41b181124a60d8842d0fce4b74703481f91de01844948af9158e2bdc5818b0121ce106c2fa81e5103e2574298492991de2d244948b4692bb1c5ca4c80489253211420d8b1891df43345f888ef084e11341e6802c91df01848668c10917b01845914333866622f447789291a6632f44238d04925323bc6fa831d19e523be6de8d5b19ee34d41a384130e423c5245ec8bd066623bcb028bef184a309c18e8bfc91df2d145858b43063a2bf245ec33300c235ec6898d7d00c20c7466c433386661f144438067117a30ec67c86130ec214c499e87170e3e235c024880522d62324bc295e10f1a05c43648ccd03be0f8c0fd82ad01920bcc19a902d05e922f6854831d1ab9221e033887b99f636fc1a4c7210c26357c0ef8348908f106c422c7210a61210e2108530903f2bdc8ee8b008fab018466d87d380c227d46a045a38a621c845f845318c2642b2199c7c50666019c206c3bb17e10cce21496051da61dec5a4431d8c261c8421090c484071d4c8ad41f18e2e1ccc6f5817e818308d489d406187a6018203ec7170e3e451c0bf406180c2076403e831d22aa224c80380c1081a080c0cc93af0b4607c4199444989a615a4a44930286670c748aa8893200e1034a7b810103b2080c0d281a3113e2124bd88f9900fa0dac44a8805106e181c4ba897119362fec87e98bd103e00ac17e87d30faa0f8a0f8c0c106660c743039155112622547e9807d00c2401c0ec840d04060664a7b80f30a624ebc0f891bb02fe168c9c085cb046a3b341138345103e2a0404b833708920aac22a88432429207e8aa889f1092224c41b8e1d3179168e22293848a63018418e91551126401c20694f70202076410181a50346066444f884907a23e6403e836b112a201441b86070182111429893850b462fec87e98bd00560bf44ae89613025168e1e88c568a63428418e44b586a23c0a030c31d096a0ef41ec807d22aa227c424889511922014449883700c20ccc84199450b460f445248c29128e250c5f0806708922f4225ac061181212d420784b5063a455495c807d0666211444f8849112a3f4c30385cb00c214c45f08c29237630747818351275d12d640f807d0666018425a481f991201f41998845063a455444f8849112a3f4c30385cb00c25ec49d791bf06a22f8cad68cad103d211603083d117a112d68df8c2a80fb12d40ec83c9275e0e4c18e9155113e212444a8805112620dc8038607081a080ca7b81a3034a040403e8bfb21fa62f401582fd1316263cc0947d58faa603a03ec3c900fa333214cc171230501f625a840d108e0a649d78333108a23bc0f883c9096a076418e9155113e2124449900700fa5ec464681b1086a1d441d9825521220d741ad90212f4a654c4c88ced2c561b4c9c8823905ed211e25a831d22aa227c42483252ed90a669d788ef086a0f2425a97e51b4611149d78845066606c447784350ea20ecc12a909106ba0d6cca981f1063a0d04c4d82910532072c0e981710bb205fca688195116a003402287170da619e4a0982f4908b0f2468144b580c212d2419c72b10891fee23e85fc863b030445e831c88930cdc224431d90660ccc06081f1275e) (q (ReplayFast.packedGroup 6 0x1264614960512520d2224cc31d19720122199c31d06661774bf180732ea633e45f885312c0a1f9c61d433380921774bf180731972126218ec2c3028a4bcc19980ed0dca211c18e8bf0908f0b0cb028de129e6112c4e9431d85860ccc37292dd09320b0c0a280ed063a603460b433386662fc43a29605078a3332199c5dd2fc6491496e81450666126661496050fce0d22199c31d182a306452487210666228218ec7e7063a019a220c44109311b1e5a386cb165d126657f80490c1a05f424c8b468883110416186e5028a28840768b47165e1b2c721444195fe17540a28b47144a1c8492297e311422ca459a8333918e219c62341cd824a02a40e68333088114260be8e30888310fc0308a8b03b201842204333866607640bf860d00c21b1c53580cf18e607e2199c061066654cc59143338f8a018454585d50586033c3748e170a120ccc29f483b83b2459427b88030bca6022405c16929a114be39084ff962a14d21f0cd7f0d9635b20e6c061182202a409288bd07c214bc2ee84ff0c3218c403081cd0ade2bdc3eac7011db907360bf82c301da1e2c03081cd15762bdc3ea41cd858603b43c58061039a38f440598a50e4a391c1a094432881202e66a845b19a51ff66b4845b1ad91e2e030878a87c313fc297817f00c20f8460847d58e0239121f0c74500c20f8443b44ff8a5e018466e84fe8f17033c06a8a888a5f177416180610c2a4bcc3e2852f2a664584bb597df182206b486e964515ee1c04077927b030627e46e78f231c8a0b2c7a8452f8a5e0b0c07685dd25e618541a085a39bc2511497c90128a5f1f140308c1100c21d143ea83e18bba5f8c92290852bee64541ff84cd01e614ba092c0a9024a0f846dd441581b63eec0d581af1bb5102e30e82c31c2e3b7c3c994d887c320ec5a48cfb0f820f8439d804903b205f4392840b1cae2a9ca998d9e88170b0c09080cf1cf238945e694d087c333ec0a287c10bba0f845538dbf0a6a07046cf8535101a234440186130dd2152c0a297e303fe36ac948872126561e2a1f0c145019e2a9a0e0c6cb03810cce3c995e0824b049467b8b0317ea018466f9605132a1f9c66187c110f504966dd8333024a0f84024840b0f821054616892911dd10563e0872502fa168c4949262881705f458e99290f822d2a1f0c333024a2d2461587c125ba1f9c3e08886866704945a496051855049642387c48153102c199812507c2105467980a90f8233e2054c613015205c40bb80492f0a1c5c45087fd118d1de684592aa882b33ec205c3cf02490f8609280611a7d04963bc8415066604946588c8b15de0f8464c840b2d0e06c446b8fd3238601242ec970914c64d0c40543e199b20f82405c3cd185d0f8664583bb192504963bc8333082a0494c2f804886df032449c41258ef210541998b0707c217640ec8afd0362049467b8989130e332c3b5841d2d0e235c46e916b212e0f8c15689c714da0ce4b0c8de31f760364c434125901636ec57e85d9165a1d140ec8d570ed61074b4390a3114643d446b880314ea0dbc8b5861103e60f8c06482ad04920cd475f82f3024a1b7454848c5ae7634dc12f480b9b762bf42ec880b2c32460c0b88b45118a0f3463c4b45879a3152405c1d910161074b43884511ba3a34550480b94fe356430987610e421e2c61f88cf0c36202c9008d46965b58641244afdae521764a11970d26e60eec1e68d051892428c87a926911460cd4401836f03323afc0f99343024a438a1f0cb45162e1dac0ec841d2d0e235c8b583e3055a0f8457e88451686201453a96a306de184419a81f3208e2cb2583c779082a33cc50d89bb15070cd46484a1ba4c633ca3e9c33919211de63e5841586661de43e0841489ef108c88d4415882a20ec45e84f714361f4a535c43f14d529d6b4388d7100a0dbc87e4a1b943607640308d41160e35b250dc1ff00c2350420e90f50e8a0d1498d88a31ae203cc7f585b72ab913de0308cdb09ee1f4e030897489ef076427b8f7b02fd13de09087770bba186403084f7143635b227bc1210bba07fcbf184f71ae1110663a8d6c882b018466d86c710761f4c541883b00c210542208a7492eb10fc5454441884607fc22044158eee17740ec806113a2019c20a89750e8a069c8ec97e30b9e52bc6b84b079796480220ac1d900c2019c20a8d6c92eb27344ba8d68950701845834a1b81a23c024bad103030641fa3bcc3330f8a1de450d833312ea01242ee8bdd2bfe4d940b88037032a05a460e883d195a33e48e183cd10ea435cb438a831e42316241ec1b10bba109c41e4c1dabfe05c4024860d19552f7660e8bdc99c31d843a284990b8a1c7c0b8922b268a40ca60ec0490e76076460e9241281a3b7a4bac333028a25d45528bdd19b25c246ae4cd9884e10947694bdda4c633e24bac145066625d492080672bfe33645324975828a2f746708d0312ea309c5344d03828a324401683cd14dd33865ee95ff19b305c43098cab83b231cc0fb4c91884e113250dc7c519222c0450d80490e3e10942984a1b960207640a28871143532463e28c911956012439d819302fa50447434cb982fa32b63068498995705144ba8a269923293c5a3477999f61f145a48779192201240be873b0bba498caff9365006e06540b48cab1b7e64a46af4cab884e50bc22683f311620eaa648c145154d) (ReplayFast.packedGroup 6 0x38364648d1c9c0f2e041e78abe9c0b108c0334dfda59652326fdc2a304aa4c3a6fad3e7056137266e495e09b9b4eb42fe4dc985560a8c25c868b200537062ba98e09b6f5e948d386eb252936be5bf8da3879e2af26cccd9f182e428c6a44d838dea2cd26bdc0611771351ebbb98ca9a7f171438f860b1ce134d60bb81fa9a3b182cbb14d159bba373416b8dc09a2700946ee48878b8a221a688c19d0b9a4a82544c50f151134360308ba885c31aec17086711dd5119676a84651d2515366cb8d8f1b3615346d34d0b82fe2eca681c4e7009107be5e681ee85973d341658f1e99ef115422b920299b31aec66c888e99c3003c9f74cdf884e0aea66cc77719fd33567068e3d0b0a391a099c1331bee38dc0988f5a99a709cc7ce80ec99972adc70b470b852a3a02262c70b2ce90c4e26285e0860f55c4aba830706250a1e1438f5d051a37da091c1231ba9330e34798c2997b18e431d958104bd015601c805516063a840514cb9800a3432656c2c3057911a62349002995702e416f93de8247385c0918e5495cf2b9c51e42f985f23472645c0392d4d31d616180e698e717d48744b45a75a1c0483c92cb1689311e12282430c76507a61fc5f3260130ee0308abc983b17d49a94bef98ba01845b34bdd9af201845da4bcb8afe5a642c04b458d1a150a596c4d32a790c3e185830f1ca2398a187c315061e3c9a185ce6b1e6a0c2c7a3427b84f63c7a58ac25d04b618e40028246960f096c12e800f2b21261e7bc8f1d05ae38fa341c65f0d0609ae1cb826a8b1b003c00380a4866344bc03b8986865b16342fe4133960e04ca180c301065a0cbc545430194a60cc462e42fd85860aea107d28b0431047e05f820f023d0be617e8e6505f2398a17ec2fd06012c1e09a812f1c7d1c4e1f8871306d1102e20582aa87db1c341f686c2960700e4ac9404f809e2da257ec57f0a2d2bbe38f8048826737140998dfc8b1b16342de4acf826a3b5a143c289050e37fa183c30705fe0bf47374a9593d628f216ec6b505ba223c67f87770efa4d043704a9185b21b047754a8f8d820b6e16d93cc9513054417480ec94eb016c0964a6394c629b62ae8d8294d719c41738ce694c759745494a218cde4c5a4fcc0d3175d27ae1988ba2937728f45d4806f157909461cd825090b314dc7f2407190b22b3c0388ac290b301b442c49898d76413c4c3c0f1058124e64c38939251a36024c3cc111856101c6044939882210746a04929975e1b2c5dc48efa09e40d246dc0cf01aa2a52466d5e10a0e1ba23c1c63d0c961b82361c6c30f05221e3a2876113d515862b088d683f71834bfa887f10f2203446681fb0bda5d8a2f7c0cb1efa17ba43dd20f2d0e2f6243bd20f082e1002439c5dd2809211e90988a0824b04940548cf300c21f0466d4845831e62e4b7d483b804a3b6a3f6c799224d1f6e1688e92824b0f3c09245a39db643ec7494433806a3452205c035264502a605481250f8606fc3e2840b028a064c02481771ce9102e3e281bf0866064c024873b02ee102a219c2c3037e10cc84792e725e6175430a82c31d26385c16b8ab71db61aec97c86e088670b0c97985d50c2a5e1483296e70e1a4acca6c8cff29e5102eba98e86857f146c28c85f92049073697c902483831d8485c4125838233cc20581cd0866168c05482c3057e50040929619268a025c19d85d900922f1c43982b904aa1424a2197330ddd142615597691e2504962d181c1024a142405447c994aa090c02181ca8a131d141e28b44857f10cc2d1840b039a070409280a9058660dc9a2833b21fe11341ff88450f921424a2197331c223e340248bc7057e1bbe392965e8a130cec04b8d0f268a142415182ab0dde50ba3e3d4f5203e090a377c0490d16164c74544338b46070409280a90e8a10ca2d1c40b039a07049318427089a0cec4dd450982fa18343a287251ace1a5cc1b809706760aaa24cc2c30b45102e0e08cf30a121bbc0e687c70932012430e840a8933076471c440b81521264161852f0932176405486ef0f8e449420547c7838202a40678a9e8b8713dc8b285e5231d14260e08a9f039a12642e181c10152308c0d89605085a439ca41973b1a6e075c3e3804919e6183406785088f8f10b40d887ab8bb262722e1c499039a070409280a90b8607043d583bb17f91eae24c81cd0382049405483bb0e8a58141e28d048ddf07043e1460f852253ca2e1cbef197a58143a483c5199514be2ec92051c0a078224cc1c116810cce2b484d30fb6465a18ec425258a52b20e6c7cb0383049405481cd0f820c740e083328693019c6ce8d931b52069c3a485c30f8d07060e08349093201246cc852f196e338467c452f99f20b0c3728ce914de1b2c307449985860514076844114dd0d260e0953319f229bc1a4975309fd0d262ee86170c62152cbf192452a6607040ec8cf919c629bc67687610b9e033c07e86ef0f56019c3f6944f26c907060e08fa7009107061a482c3028a03b4220814503b22a4c552884501aa0704211934b31d2019a220c0cf1c2d0d262ee86170c62152cbf1953306922a946d480cf107603f403395ff26ca05c403281f3239e04e21a4c5dd0c2e18c42a597e3248a54cc3b0852f151e44cc54b433395fe076446d8145168e14bc512431d8f82110418e8333069233e439d82c30dca5d4ca0e8ce88693))) (q (ReplayFast.packedGroup 6 0x224c44a8171106e2014464838d094e1e341a2828f14c940c601a8fdd00ce10c4453839a9fbb027c01a4fcda5aa45a27abd2a90721083e9d0820f329e0ad49538359274208d41c8827d0e6a40148244f2f9f9a3cbc7ab80209f9b1cd40c683909613181c0fc81f30bda05c4584916c894f502c3b2878d0192129a25ec1df28161d943c684bd07c93dc62098ed29edb339c8c8413382421d440dc8d8904060a4414981330252526c29b96970f7216048188c3e9eaf3f7405a82ec9e731954767d117316a1b0435a82ee9bfb172c060420f806e083a4ebc9d71bfa653a713cd890862451485348b398fe22cc62b42e5a41e0b92708cc2f0562315a01ac623006920fe309883e999318147ab41ef816e07ba65dc58328212cfebdc8cba823f016408f4b039f9a32e252bc293160528868dd8e10922b144c51048d3a3d6234a0b1c163031d131e1b584c6921f62fc52b48e5a136239210ec21d0a890c5e18b95828c53180c31447158ca21c52448cecf1e0d1ffe2168e2688cf0b9c233424986d609223d1c6152a690d5e309980886371c5c39990de860b08fc1c8803d05d90306672968d02e22c2201ac7c3018200d2172c2b1196903061b1835705ca4c1c293842d0372654c1828a0f1abe077c1ea80c118fd0c16ca9852721ee227c3f88895100a224c86b8745234226dc54083d518ae080c11a83350da643a4ae182ef2dfe1e943d186c50d82032418286f5063604ec6a68f710a964d8c6a240c1840608d419a80c10da65b2c3ff435785ca43dc44a88050c0e0d5c65a8aa7056233ac6af435786c643dc44990d70c0e4c1c9d18a8119360cac06781b9085a227c3f88895100a439c10b81d701e607d40e1813685cb0b941b1842d228a5b4a172d0f71126435c1b19307085a45149d183d518ad00d64878b4912261f0c30385cb0e8a0b9451286271126225444b90d7100a22148d08b19260e10a40f4877700ce0fdc1fc842106ae1ea496386eb0dea17b459a889105660f045708335036e00d40b8838523f241645974891944a181c57893ad21c6033c66480f31eda50ec597855f22e22ca2172cb490e8a224459f806705ca2c6448a8429228a229c79c42e596921d144488b3f00ce181c1ec935d05ca440e1e08ae085cb2cfc19c8cd7046a2cbc172854f8a9e2cd2448cb4915e2440c03383c51632245421481e90eee52348a283f911223ce2881d30721ce2c640eb8ab8818343dc44a8805009237ac035871701920304b7f800d0da543d60248deb21ce1c5c90b50e98ebe17b497086d3009251dcb7f42e5811a043c0d9894b03221ccca88863d0c8a0b94b66975b0d4d00d611a92eb2e6251bc38b94150eba00d4c8548ad8ec2077c45698fe889f113c09b508da496019a456d08d30f20f8c1a287170d920ab445641b7885208d419a91692e8e06dc8d250e38656289286fcdeb00913ce63808b4915c22cd437a8f3887373b4c1cd8ea2a01f187c807888f05760ae4ac480c30a3e18ec00387d108f5024e2ef8092a18b428c55550b780c22e6a773c0251dcd42b62a58993021e134c0ab808b153942860d690dd13a2043c10881e5139a45bc8dc81cb0b6205c44fb93511ad913be269856909de52246ed49838e8a260a0cdc76b0335427e5ac817715a929fe6038a4f14fd424e06794e0a11705dc69f5067835a47324e4c92b00c22722823c4190165023604694e492d306c40c0835312d140d60d6837725ce072a80bc0730232016c80b4feb8b823faa80bd953320e0eca809c06116ad30ee61d8b229fd705dc6724f5ba1ba1abc8b74f3d885a19fc7134f0988e65a82672cce52f811c1e110895a8167077c3b28e0122a65a34449889502c2401c41b8feb02f605cc9c383e331fe02cc38381a523cd38be7848f3d05ae38ba797c22527ba3f72693c803106e3d6a691cfc31e5d347e0ec91b4871f1d940ef860721ee224c44a8837100a2324921940b24d61e340b880c90e2e0e3a4d1c7510872102481089a2899f347c69384cf1a45400e2f385e527253fae30588829fcb062c79a4fdfa2da137638b871f09b93f460b8818b325201227e0c1b1085e42047a1809e9f4f14dca7c4f9982e2062c268819700913e360b8818b28ae012226ec4dd00913e261e080669efb184cbfb93711129347668e80489ef74ecc03349bb975228f44dd855f202d3de6c1a906c9d13078c74493949eeb627c0244f5b855e077c7e883e500ce0d149824f579f825fda7a8d90918453d06bfb885d112911b62eb846c9e6b186c8be4f27afee48cc2af806f112e216c88e90169b27116c6c94d7b820a35ea791cabd2afe2e6a049c1b1030e024c0e8490983b2242278ecc4100911de60ec8778907f1d9441f4f1b819e3c6a41fc1df107d3c6e1958e149b935c1c6e44d7b8902173c0d387470b5e49623accd7b1afd174624085550ba6067407e85d124b21d642d747f58e8a1fd215fc47b057d3c06833907f1dbf028402bc05300ae3fb2107d2f5041d3b260f188709d8343e40334ea18902173c25445c78b8e05dc0e24e8d8f0a1f12745c17110e515862b092c89cf32e0c1e78ac09ce301e47644e6586c62c8a72bc5dd26c939469898765173d391e6ed851a9c8b0764a7b820107fe4f0271fd92902fd38de2ee93329073075c41c48c191822d42718cbbb1c3b2d5c5cd8fc91579383e5c083bb1721) (q (ReplayFast.packedGroup 6 0x556c14b901701460cfca93803b12b102c6216948332a658140d692a31e7a3d6c3ff8ef71a6e074c0e5804306765ba415584ad06cd00d601a80b1079e30ea01ac03515f202c6089821b0772019c089821b02ea00d4058821303aa11bc21881e907fa1ef40dc97a50ea2469c68b835d329e40346c490eb2a921a3c92f813910b2304c82592c30b7a298c2c78e848437044c87b821b08de07a401a82130f7a075408980b103725e943a891a701e63624ca7925f14de33e444f87f1112a3f4c8d5804918265a5c67494bf19c511be08983cf006a592401a80b10226084c3de8a6f21ee22544648805112620dc303846f260a0d142398cf9097a3332239c335013d11be87b8895100a181c1dfcccd05623232109c1130786084c033432d990632148a88c8e8427044c1e78213085a30840f4877707ee0d741fc91a7017e5efc08990f7112a3f4c0dc803529f6080c19682b5077e01240bb8deb01961c5c22c9059132233a4369865526a208e433c86a519c50efe4f2861d0da64b8c32a432d82264eb441787d121e9084e089803519f643dc44990d70ad904e6bdf804903261cec6f58e7b130a11ca089c3bf08de07a42148035022607541fe87bd016206e4bd28751234e345c1ad900d329e362415990eb00b629d4aa4853d168e2bfc48989e92fee1c840108237112a4a0c196943e8227086c5a485e1042611bc21481e90a9e1ddc1fc91a7017e03cc1fb835d06b65efc058860722aa225444f88631fa61fc48e1804913ca18743e884cd0d8a4eb42d48b350226465c01094cd165e034417d813909e60c9419780650d922b843cf823714c117860588a248a9f084c2f0854f07762c422f0c21308de07a405891a701e6153c5148b4b19de45548d187210092224c44a85ed0bd21d7c94188671b8e05c4599861b20fe465c5959319166d153e5a38817042511ce11c89f488df2c6423787bd168e5164109446f963246bc5a441f1a17601220cbc17d0c0e065c87e40b1816200d459f80b1006a07c40ea8061037210e43a892fd172e11cc0f491a7020e043c0399099187643dc449886708de5edc3e884cd0d7e4b944c98db71ae111be058846f187643dc44a8fd302ea4ddc0bf447388de02c4030847322623502239c0b1117911be01a80b115f1086e01a9648816302c41b1803503e202c421887bd03aa188c3a8931d249e1d5c866951b3256075c375821b01e643dc44a880508de44c44528d4f0c52352a237cced0c5233a2058c0b1077f498c109431395362cd2058c213006a07c421887bd03aa181c31181b90ea24c749278757219a546cc95821b060e02c418983bf0bae11bc92d97d2877f1bac30390290b7a16fc312889310ce5f42189cb1306262cc2058c04901623f549de43078a9e2cba10dd92b00e606e45cb8ca52a36042c2fc90cd2906376c23590290b7a1784239851f22321ad472c94d4842700d457f40b18c0e188c0249437197602c20f8d86b006a0efc0f8821300ce0ee41834213877e00d410981f183d210a4a3d821b13be20ac0f843bf806a43341df8a0919f644c46af4a09a1ee224c86b83cf0adb4e8c66643bfb2561c04866842d16922c645fd8b34871f1d2421097ee8427084c0334359a1ee22544029131114a3572189c5cb1ec90c1e67d95a91999084e57f8b4921522c620f8d177043500d61df83590786019c0f88035143d07c62b6843903721d445cb83070ee21ee40ef8527071e00d4311835921ee07c444a873f100a3f4c504817f042605dc0658459249e085c840879f28e61b6458486d327221a1434681190b7a01441894b0980c227048fc88ec94130c1c1c7877108721d443dc81b9172e149c01a889d14124b8244ec06113a1084e1ac83070ada07c421c81b90ea22e5c3b887b90a4e0e3c311889d14121b4c90b821294131a3c6c4489d88ae362a088d015022119b6c5f94e725f90e3e183838f060e018401a8c9f0ada1dc461d8d4103be0abc863817f2336223c759456d806a61aa1dfc307071f33ac1acc03511790d4e447919a860f00d4bdb40d786aa035a147c24f08423cb211ec3d507863132107c8af0ad907ce44e830681831d9496388d7100a45ac46488ac806b00d43de80c1168e07cc060803508621ef45a386072062451455290f7112a20141e1806703724c141aa82030f7a35740ef8a0914160ac46598335046a3ce431d95c30db619b47ab8d9c836f0efc0334133968e0f5463e40c1806a03040f4935900ce0a3c0908133036e07ce0f4935906c506de3be843103d24d649538359329e5efc3de891320921fcc15a82b3041e06da099c3c32205030609980c1006a10c40f98335046a0e3c87b89b7136622541e18fd300ce46ac3a881b9075e40841a9835504063ce4797804883e704cc7ee83628267030458c8133046a37f2099c03508623dc404f806681830a3c01a86071a4e0d8c70890f7112a3f4c0908805086246ac02481b91b12080c0608c9b019e0d5c19581f31612075c0b8823d04764fcc10c936d1eda370a060d0f7112a23242e686230eca60e4672926b0182332406481710e2e1b240994e118c0e43dc44a880507aa3842693cb1915e21d9469382b0851f00d414781e926b2019c84e83c3086220ac512509d806a0a3c824c43113ad0a3e01a84310c0e40c48a28a81144a077c3b285cd213a43dcc1c8ce50e2e) (ReplayFast.packedGroup 6 0x4e408996050c0e188c8c080490f8617047cb8893112a227c86b88051fa61fc40978289026a08d476682a502620724a87863d2e9104d6090837705ca3c6c64d4131806a06b48c0994902265814152894b28de0e440f281b30f261e6c7cf80f30bfa190c342904f2b86266409b412f852659947668645209a54443cc8f1305de32d49d18c9a825300d409581ad03a6176402481cb02e216fcca48139022658140948e4d178e45a48ab80430c86065416081e5042204bc154868508dd04be38581fd025e374c6e882ff1bbd04be30386271126435c45a87171ce204d409780671f8e0bec0ef8d5e825304e43038035025606b40e985bf0c4e225440281cb02e22544ca4812102265814311982103021f0c12782351b9e04a49b684731e360aa47fc8c9b2e961a140ef8dd50e3226640fa8131189d04a609081ad025208440f3903488e700d4b0281ad0256044cca486230f86093c11a81cb0302608409c860703a616fc3138895100a05c44a8812126da016c78d91571936191c0ef8dd50e3207d4098857f13b50cb601a81ad0256652409c821701e611341928335065a019409b87ef1132455209bc137027a033c2af8ca2865b00d409581ad03a6176402481cb02e216fcb02844d066a373c93085fb03ae17d410b99490272044c30386230c4e22d444a8717100a1f0c0fa879f019e0cb464d8f2521fe655c15395110c8a5da2196c29100b6098c89386452a220cb2144c11300cd04ae144844b0512044c3038035027204acab5960500ce481c459412b889606b47eb86ab2c0a188c095826f1166019a095c1212aea096cab88bcb025511be4cc8eae8513044c01a81ad2906085c8408289095a0144237844d114e11cc4ad8039198d11ce09c812108e511be23786aa895b0a2401a81ad290604e4090811303a6072c7eb85d90d560654021844d114e256c239c02d067d0a2601a81ad042e03cc84094830272048408996050c0e46042268049064a3e5c44f87f1114e0a240328051027a028cab7854b006e11bc804806711661c1c0104289806a044c0d6844d114e04e48c080491f2e225440286230f8649840eb96050c0e072c7eb81710d5622d40fa8717019e485c03388b312b60b9caa04139822600d4b02813905124b6a237d051299e37ca144c1391842044c01a9605035a181c86e86af00ce0a24ca49343012e0cec9a2896f0b96176412b916922ae1fdc02186390c8a058c125873d03ca42ac108810f1b2e18941fec89321ae0bec1dd8cfa85f70eec2b642898226019c01a81392c0a0f0461c8c7f2152315a12bc0050022058a09cc1390c0e00d408981ad2302012455396051502019c2e091508147073c2ef80a3001200e44a5424fa2d25d1c15597070546095c1089769242d04e601a92a30cfe1abc0d690dd2302012461081130c0e0bec04b86ab027208843fb91b922de54e491e81c9036649cc1ff844b01e6043c0a0865d07fa4d246cb8ef5049e31b463f863718c1093e033824f0512348a1fec6ab006a58140d68dcf048e19c428d8e2d1b2e47f477a4139a546025c355807f04b61abc0d691812c0a0ff422589e1027207244af91b8827351bc4a581b3028204e417b93a685f74a8c33f86af035a43748c080490b82072c0b8818108de0cec4a882fb0042613408582570de605742a58625112a3f4ca188717242e5da428795b101dd11be0e58181254619fc35781ad21ba1aac2378221070e48f417d802108963f0cc2682eb242d11be0e581810cfe1abcb0283fd089611bca0482fa88df1704ab8825d02ba19142a583690c4a3f5476643fda54619fc2e081ad2302498410b844d247a17d42fc810f0296050c1138a9d1d9a365c94743bfadee40b402194d685f746e42d881ad21ba072c60f912a857f089c32082210ca61cdc1c5421b8c8a2934a884139828e05044f0903a822700d40d6842d21ce654c872821702261ef440f8049027242ecb0288d5199904e610d8035035a10b410b90e70bf6044c97e809f210213b41018139202e14dc38d805b1f425814381940332a643943de881f01e62204c1089a3064a11cc148863f05f61b8481a82bf29e625b210dc035022613b487385fb25fa10b40d6809f040604e4ca990e5042e1ef440f804928061c6c02d87510bf24204a4196050c46086c1b3901128520efc328871502fa3f04a1894d1008a3f4c88c889514c64ef21dfd60511aa29a210dc035022613b487385fb25fa10b40d6809f040604e438d87bd32a6581444089a3052e23cc47581cb0eca3e3209cc1ad085a085c87396051e7a41dca6a4113806a044c1b581f1035a10b4b029483133e34dc3d54113806a06b4216821721ca520cca990e72c0a044c4cf805b0272460cb2289912a4104e63038035022604e421696052906267c0d68d37042e01247cb8895100a11348178335077d04e6058960514e602bc53441138c4600d40d696050f8602c4216821701e6439c0eb90812906654c30391bb1102084c0248325022604e47cb8171202e225444f88b50e3220143f887170c8e19340fa92170dfa033c7b4854b027a01947eb85810dba25ac9ae897a842706b42169081042e439c4408187022504e605890e70bf206b42169081042e520cca99605202e1c6432384550c9a23d437e85410a964d7447541138bf2073c9aa81cb0b62177c1d9967700a2)))) (q (q (ReplayFast.packedGroup 6 0x43c40d8849d1d9a1a443e182e127e63eb41c397a288df0d44213913921e2650476643fd806a28546f5871732860f0c523436f83b20dba18dc10107fa0c6c024846f1f2e12f64499007096b07641ee431b80923e5c44a8fd30b82181c31184270d2a12740e387c316920c6c8f7449d86a23b3421390f1096a634400d959e88df00d42378c2b00ce10ac8a283c117a111be02480350c0e11bc0e38c2a88df0d442e08627112a3f4c7668f0331a23ebc4a743fd82020ff424e436fa68a45140b883ff1f7a0dbc10243fd88de01242e083fc893b040423780490b8200d4303849d0cfe136c03387491286251c21083c117a2025c9a2833b02e212f460a98f3004259e459c8c190a961bd4a1c44bd928e250c9a88483182e30649a78448895f3edc60d44ad806a2b4a24ec10108de00d4239c36315a506a601a81a888df1e840248623084e1a5423781d91f2e224c3e191ef0636401c21391390f4243c497783510bee46743a2831d093a59fc59a446f8f42188c3e18427006a47bc18d8ad288c3188caac445d80ce4f2c55343fdaa8a019a1eed15900cd0e6611382211d99065e8f28f931439040eb7b8c8b0395040602481970202040a1c7c03517ce33bc60542fbb116072a080c1010f7a04040cb838f065a2a040248f971126401c0ec82fb0732019c3e783c102e24d1462b4399a2b234221c7c1010f7a01240cb8f97112a3f4c58c91ab1ab9065e08087bd00920e3c0cb989f19f10e3e0808049071e0e647cb8893200e4cb403387bd05f6627c5524399806a29241cc87bd00ce00d43118c291fa24d141e08cf0873300d4217871b2802451418b8ef0871f01247cb8893200e0e3c3de9395313e2d1a1c7c049006a2b4c7f587bd18510bee311842f0e365bf48a2833900923e640e586732ada29346ba41a995aa0f0c60040b387fe10bc8f288fd11fe02cc5874103a1763332080c2fb1abe012417d838f0b825514540806702023514a0092ad163104062e089b1136a3e5c44a8fd31126401c0ec8607084a12742d287a7270e040c08086b10ece1bc40d181a90e4611749ad41a9911606a4c0a438f85f60cb601a8c0885f70bec1949211154e01247cb8893200e4cb403380491f2e225c42d88951fa620144499007242200d4a00989f1b7e36549d58419020a4e1c6d585ab065a615cc328d98865b20dc0ef8cb5302e0abcc818d991d661d7c8074329806a46bc61542fb85f601241948f97112a201468f4329a4222d2217fc4610e464d6a17dc035185646b40244087a45e00d609a80352472021c0898a1e85cb191c32686fd1ed10a2622c986c842306b458f41fd8c0e189c706889483ef181c2f541d18aae03fc37a93bd1126219c86b852b0bd20e3a0d4c17321d9028e05181ca82531fdc1ef838a81f35114a7e8e2c810f077c0898035035a181c030808719b627344e880f91516371c8aa819728b235b444a817f1afe467c30d88050bb207dc0b8907f2a4a166c6b4845907760f340338c5d2cb25e8c03284af1ae2482c52240f9806a4a8c0898035035a4374043806119b627444e681df0c461f347dd811300c235a401a817f2d2238e40be8d6d0192430430f90ac810f172c0ef8113006a06b4303862300c203e40948a8b22aa224c44a90d7100a3f4c1588c9f035235fc8dd817f03a205c4043806707825e6c62e41d18c0e01849fc88b503ea16246b68717019249c2043c9d1139a021c9d18d808353044c09480611516172c01a989f2d1a492403e817f0c3635b2094c035254603e62e581df022600d4303806101f205c40c5817f0252594c3128895100a3f4ca1885890e2e11640d481d126a235b4545880903ea36d464f41d183be181c0308a87101247e40fa8c9f1b6a358a0d4c0f902e200d40c5817f022664a43ac4129806a03e40c5817f030e05c42e581130c0e01840d4809712de04a40e88d6913a2019c9a890a1247a1d1c6b689931ae20ffc66b86250902327c44988970b5e0abc41b839907b9074626086af186906a608980612f5e00d4089862309821f2a07cc5cb03be0f6408980350c0e188c030813503a2594c3128893112a225c4028fd3110a07f4b0f812923761dc40bf8a8b1396273c6b489d11012020464f82352e621c5ca18935b02e611643fe845d0c3e256406480dd01ca0844033894b0e8e07943ae84a3232e17f434c8f171ae2133407c88830eda06a2108c4390ea21024b5641fd8226074409a80350c461f348dd877102fe181c2e580612ca6189444b885b110a2a2c6b48c5d101222e48a08c9f065235b20e8c113006a01849a2981f307635a2043c5df035a10e43a88d5507662f1404341c98aae35c2043c1ad2f3a021c0e84139844e47d209bcc0505ed04d6089986a82535edc089c11324c604dc01a81290f7a58140d6813512fe460415f4135826e00d4b028ccd026e00d40d681290862085c9f181e50bf61ef4089960523020124144813920ce16cc09a41398ca226e41b487cf02e24f1209bc129006a06b4218821727c617ec089844d051204dc016951d29bd04de21881ad042e4f8c0f285fb2c0a4e9c79283690e9604d63dc81fd073504c60d69181057e06b410b867f1b1904be9fd819a825746040e580a30022252cabe863d06d24f12094c32d089600d4b02860702520a242e583fd0c4d04a609580350252019419681ad3292) (q (ReplayFast.packedGroup 6 0x1c3a0e8c5cb22a6224c803932d00d217643118067035304043e1417b806a30a4034802b015b1764043c5cb027d00ae04381d9005603dc0568363010e02b40158c21150247941ff91551126401c44a880509a2654c95580f300d205c479a89b7278635342698569286a150c9c885b901ad02b60158b18810f00d4604802b8b9600ac8a98893200e4e545a3802b0b96454c4499007265a01a42c19395253500ae01a8c29010e172c26f923319ca1c5c0b8969b0b9633940ef860722aa225440281f90056224c41b92330e3a1d9466483e5015a0b3c3f4417388be2c7209fcce5210e5a32080c1b10e361d44b0c8ec281ef2c641ac8ccc80d3065c3de80490b82181c0808627112a3f4c4498069006a470c1c78bf080d306a408080490b82181c3138893112a401c7e9846f1d82181c01a80490b8204040d481970f7a189c44a8fd308de201444990d70eee01a445a87171856019c07b85ed224103de01a860727f207d460b80cf0e7e2f82034c0690c0e00d402485c1020206a40cb87bd0c4e22547e9846f112e2214431889321ae25044a28c2b182e019cb4184210aba034417f92c70f52178c3b487670de23e44444858508b622a43ae83c10d4101a602481770c0e00d42e081010352065c3de8627112a3f4c2378897110a2b4c26d839900d2416436e8717128e019cb4183c10eba2f4434b83352dfe56c48f480dd29c501a60b9817b0b82181c313889f0fe2224c86b8035128225145f08c2b00ce5a0c06781d10656108460c92c70f521da43b386eb0de245c460a855f027e3a4403484a301ee3cfa0d4c44f0652076402485c10c0e04043138893200e065c3de81a8889f13cc194c0351812065c3de832887fb43645f14387a7fa2bca0fecbe717ca45445fa41f1802241020d4d8971abd065e02490bb03e233e402485c10c0e04040d481f10c4e227c3f88897110a22544028893200e065c1c3853503fa308439d8c8d131626444c6975301f643e43e792a52542019c0b8817308b216b40d297a513fa1d742d293910d2e30e411c986d0cf2338c36d92bd19d10e3ebd38cfa83fb01242e08607020207c43138387112633b499881fc870f14ac0f8c0490b8204040f886070c4e224c80390f90352065c633838683e307c418d43878092170408081f1070e00d43038c290c4e224c80390f92f4e34ea1c3c1970352012430385c10c460ff20f8c3870352065c0f891bf00ce0764a488048870f01242e08607020200d40d481f10c4e227c3f88897110a065c8df877d0856019c3e7871f254a1d1c1e0817108b21d745e8869730da1fcc60a8be10abe128c09f41f183e2065c0d4838f0c46181c02485c10202189c44a8fd3070e224c8039872871f07c40248537020107c60cb81a90c46181c01a80490b82189c44a8fd3070e07c20d4c1010092170401a86070c4e224c80381a9071e333c4e38bf2871f0e3c0d48ccc871f01242e086070202189c4499007138e06a402485c10c0e189c44a88c9006a0e3c5f6926a8353113c6ae84f3035113b63039848889f01242e086070202189c0d48893200e3b040d481970092170430381010c4e227c3f88897110a13cc610853d09da0c9419a89b118ae1f3c38f92a501f605cc95085ad034a113c3ae44ed809204040d884f30a7a10bc06b84ed0b82181c313889f0fe2225c442858f13621f3c38f92a501f605c40b992a12e6216b40d28c570eba1696197844f8d3a1a7c146844e8b1f5b7439b90012ccd14f62e086070c4e22544028535193514de2e08fb889e701242e08607309204020d4c1a9063700d461441a9806a3dd460441978092170408081971f2e06a429b8aff00923e5c44a8fd31126401c2e0810103520764303846f09e6181c02485c1020207647cb8893035222547e9846f100a14d429e9007063612742b6c42b089a153e7c4802c8a7b181c02485c102023e5c44a8fd308de224c80381a927b114de0cb80490b8204047cb81a926122c6222fc60724224f2c58241a9912e447444a88051126401c0ec8177033a4aacc9f806a832f065c01a804903522b1c5f68dea8353012430385c10c4e22547e9846f03523f4c8d584ac83e342346154197806a040402485c10c0e189c44a88c908be3f4cbfa853703522014311819703e200b4b7e453787aa2b5222fc035213e05dcbf38aca83e300d45ed845f1589065e01a860705623022080c049217604020bec61f171104060cb8a6f009242ec0cb8101009207c47cb8893200e07648ac8cbe8203012485d810102fa1ef421381f1032e14dca00844d06761aac67d9033084a3b9229bc17d0f7a07c40cb8aff23ca109467d417d8092065c29b94010a9e05f429e454f8a6e04043e9804903e2065c2e086231f7a22d43e197012f4a1c6c19d98c50f922adc7ff8cb28a7b1cec0b893452ea61aac8198efc8a6f01240cb85372ea622d229bc19720c601220f8c19703e214ae01a8bf089e74564587449da2b22c4218dcf971126435c2e095452ebe4ab45874197809213cc7cb8893200e48dc080831b093a01240cb806689e70c6c01a8a48832f065c2e086070c4646fc1fed0af070d065e27983fd03b23e5c0cb88951fa6107c53e87bd143a46ac53d44f38b82181c2378fd31cc1127618d81010092170401a86070f4229247cb845d112a3f4c237438786a2109c86a913927fe) (ReplayFast.packedGroup 6 0x1c2432ece4d0395153e2a796051f122f422a7c54f089a10ac7c48b6703b231fc529887118f918de3be904307f118a6215877d059d1896612806916b117ae3a2871f305e4a222f1d7050715178655e85ad8772019a0b9cb171596172c0b945778aee310c9b145a98eca42e45bf45a5882610645fe458f970622fc5a8458d8f7a2eea2b6cae524222b0a29ec7bd024914de5098fc9145514ce11f80070baa18548f983288a57188c09244f3865e3afa275c3d515791396bc2804889872e445c083b9157d12f651f8a2b146a432451844ad8aba2eba253c8d516f1128e2a18545091a41e224dc7770e7e18740f091631f5a2454088c045022111b661b8ad916b62efc9568c3c88bf505c033445b96d628b45a693b716d1113e5568a1715ca2b0c5278ae287cb188c05443dd8a0e32a21d2cc7b179e31245b2924118f10e6601b8844859f006c0078007002e0b3a1c7cc37077631221b7ccf3079e2d021acd4a52072528a196c9e118710ca6bcc81bc860f01a40598623060d0c6e98f9214860f17643e182d983621d44761871a856b64cc813425f86ba5c72059c02b184210ac3c3802b18421df421581d100d2188c15a89ef2e0200b40809251108a010c01b800901660c6cbb0895b083e41443a7866715ea0d94a1740b3af4a1c244ad9447224e29bcbd2875100d21aac3a78d6f0bae5a5c24384c30332152c0594101805a1df42158101060e5d844ad825f05b10c1e3a897a503760ca49be96e704be1bfc1bc895b074a556cb4b830686530df416c895b074a3b0caad85d7060f40cc0a742d9a05a0b64a5085a0856b00ac610842b1055097e16c901a830b0e440c2838c83a3020c61097f71126401c91b8069015a019a080c6ab0e9e18e40e84083810604040158329056a0c1c12f42b583b2181cb1390cb1a220ffc44a844d100a232419f835900ca0a7415a817107220cb438b878903f20b5c74943598c0e432c44a88051baa070c268432d883e34aa194c10100560c6c2b6825e863700ac311970107aa00b2183c9ef083e019a167d7bf2d5d097e6f38b4883a31d3c835846c810704040ec802b01060ffc21596271bce628424e4083a28a020a047c5cb1f79020e015810118421df47a7976100d20c6c19c83290106097c4ad89550b1a0b3c67340838efa5d84bdf806903a2054c041808f2bb6008478596790c360c1a0e8c0690bae49540e8895507362b6a194c3390efa5d8403486ab0e9e175c31d866929420af482e96791ade47fa183c1d1060e3b5a18dc02b05ff188cb8042cf8c760af4a50820f07e5074630390cb1126401c0ec92ab07aa074215ac5cd033a447c865425f95c2076430390cb1126401c1ee41d1820a456462241a98e5a436a0c2c38110c905ee1a883ab02f60054ba2417ba1e20ad415983510efe05ec1c4838b031a061439a8fbe82f743c415997bf047e090480c918a827f145ca0c8518820300ac31180f7adfa1f0c7d78335038d035e1e08c6e8057021c01a8c29005604fc06b402b806a021c614862300d2021c06b8607117e03dc2ec8101035206c40ef802b22aa224c433817b0ea210bc0ea95b7316a11fc3758d9d265e371c54c96970a6610645318f6e82f7077c6d08dc71551040607b80d70c0e22fc0438069015a36fa07bc087168e4554c1e80d79aba021e06b808700565fdc44a88052816224c3b28cc901ee139441f40f7806a305a06bc32d010f03dc0df80d7010e01a42c1803502025fdca2c98a328360582080c069037e160c1c9929e81ef035c043802b2fee5164449900701ee4e5457d40f781ae021cbfb8895100a502c3b28cc928b2181c27588b715fd035e04380d724c6333206bc06901ae17640158d49184204040fb8a8081af021c07b40b381f64d1a043c087097a5fda043c087245201a2056c18b0bb25e8c0d893670ea210bc38d905b01ae1a4412f93f32bf20e4439a80b2810f021c3fc808713860e4c1b5890d1222172c8234087a2aa12f458c9155010e224c8038c212556596c0ce8897223a225442e802b193626dc2e6842f32a61d4419c83d518ae08d405695c32ce259bc33283912ee656c2056c63b0c863b3a043c02b1a9101c601a939e8057021c0388ccd24c601c40158087015a01a430d842f01ee5f8438740f783b203da015c087015a00ac0bd82711ac105ee0438d5f1bce02b2043c087015b01c4034861b006a02b46058be722aa0f3c39083bb102e2254565928317ee0b3c60640ad806a30a40bd80ad00d105ee038802b00d2186c01a882d28b22fac7938ac6810f209c015407180e2021c6ae413fa2aa3dec449408780e200ac413831a80e300ac034861b00e217647f2914703164dac396907f010e0cb461080b30b963514033855f093502ceb0f842f0ea256dc38d97a320b61a4cc22849280e301c4196802b1632029e2e6819d1f2901c6610807106d63eac2e598a3016501c6034802b105a00d40908607027e12b487b8895100a23242538071014d04fe01a84ad3072033c5f0402b82f604fc01581d115010b3e0b8842f0e1d07460e882cf24c6172c8a98893200e07645c642cf80d2176431181a883a3172c8a98893200e01a48cf85d91fca062c1b788e51036091c9c383392bc505ee196813f80d200ac2ec85cb0c0e05ec9089153027e224c44a9007100a4cb40e8861b155229ec217922930ce))) (q (q (ReplayFast.packedGroup 6 0x15cb8f82a900be414a38ac0a122ad1c3e2ea94a92f0a00440b28d31293e0aa2385c0a916fd04deb7881368e0f52a4bc281651fd91bc629b8055066a1efc31185dd2c0a0c6c35886db01521a8236dc23509b660848b4809d2e86008415982ef05da4d5cb7896ef2d991ac60428b3c8d43498c5bf4673b05a2e4c1dd8b828a9f1d940ef8235066a5bfc17780c9055a5384a05871710060e2c41b97028a6f1f0c29b854f00a914de02a83352dfa14dc279802b00aa19cc11a86a1027a184c35881710d8a2ff453b92211a091b161e18b408d630e241c883450e2e3c5468283c3162d1a8629b84f3005619cc02a86a11fa2062c682874707491a8609e82352e620e2438b83451e2a355a339c7c30ce6015421787868d0b4d9c2ec80212b6e02440c491d08ce714dc3178a1a8ccb1e1c02a462f80aa0cd4314d7010055171e1c88169071512f625e8a328b4b2eec5ab88bf1735167680397a7138e2e7a117cb7f045e2af229bc0551d3214da2c7c005211114de3e180550a6e153e21887868a8f0f0c55e453789e62d5c2a385371769151e51d8a33314628d21d2c0490c160e9229bd7f71126401c87c854e89eb062c47243a5846a0cd4024821b0e3e5b3434b83a504f913ce02a83352e01118e0ba877888b70d448789139233a62349778546889f309c78e4401870216721d2c1711acd0b662ec82d8827b169460385a5083e3412059c0b31565040629b8a4081672afc5608ec9155501b6be085cd15790156059806d005a324402a844d07fe10b42178101005604f422780c128be206446f83a519024b2462c43a5a8be401c62b98cb1a0504f6015802d089a0ffc63d812518f2199462a410188b62ab2036c101016601541d2846300da433421681b921ce085c84085f909e616cc3a18d2f07560d1412f83d5168e04f458c425f87aa2d2209ec41b08024682036c463074a040402a825f0b1e04f427a806d18120cbc0f944f5865e2b4c212876e827b13d4615806d833a01b419780fb2556204c40a911d0fde171c358813c89eb2b5c58e832f09e9163e552805502020e945538a2527ea292227ac4190edd097e05984630c460e9408080550152109c12f817b328644e427a8a4d1c6913ce1d9954900b640bc7618119091a18bc2a0446382021f0a183c58f16f106ee5dd97a716ad040602a83a502020f5401587d882030e941ea80b3038e01543df96a300aa02cc217809f0f7e0c1cbd281bb06b6071c3be8629192201a40809251031e0e6408a803d02450c1e5118a27060e28521d2c05509d502ce02a8f89005a02cc22687bf072e0d8c1ff8ae315b62b94309933d11ae2374402916b1192425c9c48ac308522b7485488ad15b10e5e7c48b6683e7106c3b740b39f1200b423180b3189231e45b28c7b074a31540f98ea3072e21da1d2c02d089a10a41d240b388c63e2402a84f3006a559405985cd23ca2f545e9914f178102ce01a8ac301662b8a279c4631f1201545568b6916ba47545b544639f1200b4b80869d086211321dfc02b16ba0eec5ad41f184922de202ac055005a1a141df844d07fe10b421781f10c4657fc5b38c7d0d7e315a0f8c1f100561b6c63c8a51018231ec0ef887083e32d945b492b916d5015634280552bfe0efc0f8842d085e118c02484f30d42329c33946a183e210bc1ff95ff02e235742ccd82d1abd13ce0f8842f2bfe2ee41ff8171097360b45dd44638d0a015472b85dd036212e43f0844b0b3107c6aff86230f7e118c0f884f30d7e19ce6148dbf2d0e237484b89c7154913ce6ae81f108c61efc60481d91abe21c454041f188c607c45cd4463b2a6439423141f197722d5caff817103e21074c168049031619ca0f8c7bf177501563428055013e1f0a02ac685077e015421786c500561b6c350842f07fe07c422584f28db7356c53f8d588d8b10bc1ff86c50e0e0ffc21786c503621b6c5aa8a3b176e078c94480fb11ba425c10485a7079a2df49148049305a17ac0b8869f039e177c5d346db8db635dc5ab46db8b9610bc1ff81b114821bc49148049305a17ac0b8869f039e177c51c46c5973e2e6495c8b9c80ab0efc36d8055005638a476946a1984a2a84b848dbc83e32a8c35f91dd2306012202ac3bf0db61a8434287510e3600ac362993b0bb2012402a8171325236e202ac1b1039655b402a81f1149a0e4469b46db8db61f0a383cb59147e5c245de46f1879a28c236dc6850d421c6c18b86c52c5a3b9420c8b568d8b177c16c46a1877e2e6c0158d568d0b1a147c4802d0f7e11341ff86230d420efc060887316ce1b1435f8c7c8d8b0efc7c48c5681832f0c5e98b4d17aa184c06080a88d7f3f4405446b1af420122342c6a1077e3e24678802d0d6200ac62a8c790c2600b422683ff08621a1463d46b1835a2d945b48a2d16ba2d7c1dd860516b6196c226804907fe10c45b5935d305a157c0b88b6131e6028a350c3bf03fe3e2401686990d3b3404015804e8d3311343df84428d0b030409246658c2603022a7c9c717090efe33285d90a9e06c4914816f230632449b282d9005a1f0c30a84b9077e1f844ad4673879a2dfa2ccc6150bb216644f08667820654ba2ccc5d90316601c299907f26dd12e630a86e90bb2414435584bf097219a412c87390b3119962a78695192219943e18e57107a57fc1ad990c8ccb1a54bd2871b2ab6) (ReplayFast.packedGroup 6 0x2b4c8dd840c847304dc02987bd1855086e19481371492044c51e413780a604dc11c833104360e8c3a280fb11461f046ab43a38f8236ea1d0c74506a9086e11c80530436109c4b387c107aa2d041e6869519e50cc611c832980a61f0454f423980a604dc0ff821b0636172c11c832906621d147dc8355a7da2e6a198c053026e07fc18d83290b962eec2768d5e86530ca419898890b96454c256954a86630ca421399530dba62243a285cb22a6547caa58f971752152c2ab8049101e46f42eb994b176206642fc8a448653324419a842712ce2eec034817b079a33ea11cc21b026e08e415a8a3d24222a0215aca41150a45540348607083222548f288051452619c8c142398436324419a8427147a01a40bd967b14dd086e02987c1043604dc0298067054a07640d396831f6636ec1e097a71f4a49dc4b3802d18ee200c43a85e51aae0eec1e18cf304722d02152cbbb282e2ed211cc235237601242e28f0307d22c848e982ec8437014c3e08137147a2a7c30385cb08b904de3de805280bf29b402f4089873e3b3202fcd8f0ab6366a02bc55f12c5015610d859080a7014c3df805f00aa0cd4044888100ae08d418d81370baa0ad429986e9248a4c449918dc92e865d246709018826f022402b8055066a113409b805f00a608d41d0413780aa0cd4648808880bf015419a80530112220402b82352bfe06c42ee805f0316061c0c09949089a1ac415f842f07520c6c1528021259e04dc06e838b2dfe0d54a198df882d708d410d8591096e5b32044c16b0112014a0b5c05500ae08d419a816b2c0a196c0d6821b329216420b5c0530662014c02a833500ae1efc2ee86b106361b6a02fc4db084e0d4487888e732a644e488696b680a7014c02f84f3005636e2044c08900af017c1f2805680bf014c5dc405780ae014c0b58db880af015c02f4237a3865e9c43a41c180d22ee20b5c02b1771017e0b5805309e6017c0158e0e82d7014c5c0862f19e9017e1dd8d3280a7015402f8235066a14dc029888102d617543df8533056a4c443c38427097a0c6c374924503825d0c99190192e91017e02a833500a6220429b87bf02d618542ea805300aa0cd418d805f074652d43328329211e0fb423e8239046e40641ee8f87204e0bcc47782c087bb4914bf18d312e92124a194c6e90f4619143a683dd046e11a4194856b2e3d11a646186150baa41fcbf184691e02124e1d382a887db18542ea82b50de234c46fd82aa87bb5e1430a85d5056a1bc478097068747017c29b87bf02d617540298055066a395caff81b10d6206240c19403089a1ba4ba18021038208e414983a320c213141d843a38dd218542ea95e121e6141c27c97e301ba0bcc06185fd0d8619143a684931c9d070629b87bf02d6185402a8335056a03741ee82ed282a57841f6898882d7015419a8053110207040b54305846a0cd41c885c72a1a55a482f83052dda5bfa0b5c05502d608d402f80530a6e0cd422683a187425b74ae195a32d3e542c92292d52e0d0e861c8838b2ad20e8c1d0839f006e46da0e0c5370f7e05ac02a823500be012402983352bfe11340b883ff07520a940e0982d194e357a1d4c44d036217741d4839f07165b74ae190532d3d070629b8055066a11341ff80532bfe05c4a01816b0302177435898210f7e0c6c15f823500be012409b93572dfe1b24c168e5082d714dc39d87bf00be014c3118055066a11341ff842d02d602a40c98e7906fa2de44608ab082d71efc02486232bfe05c405484b880bf014c02bca8300a9014e29b805f00ae015411a81c1097a175419a8533056a4c440b586e9248a37247fb974900a64b520b5c2350712252c83f816b2e923fda25ec5d509e9070602a8057046a017c29b833504361644b66924504fa163c0e0440b87862e12198c055066a1a620e0c055046a0cd460796bf2d3e5442059d42f21fe39ea02bc5370f7e017c3118055066a070420580b3089a12f437482b5046e0cc42b5913f00ad0cc630a85d5296a42c4194908f24a262e494592fa865318542ea87a32f0a192c38696bf06624e6417942b58c2a175415a8007065112f63f281250e1d102e0e085370f7e017c3118055066a177434c844d0d6221cc71b81ad07fe05c404e80912e9e5d0c20581830dd24b4c010440b8092049425c41c18a6e1efc02f862300aa0cd420581c1294e491438584bd047208dc02b937f0d4e1a1c3448706897b16449be942e81671efc3118125097a1c3c1e780b28de341fc887908f2dce5b8423e82c120d2570a0e0c53700aa0cd402f840b00921efc311812516fe39e40e08abc8b235b3435397692d95102e30b87bf0bba1a6492286312fc61ac44398e37035a5d0c03980910816060c01081e70b22135c32186452bad164630b84930b7a5c8c3aa87111929102e71581b30329017e29b86f100be022602a8235066a164404485d50c2a14cc7fb930f0d0e1a2c76f82a28113015411a83350e2a56c4044840b25aa568cb7f4715846a09f4a858fcc8b23015411a83350bb61c542999245056b18542c882b503791c5602a8095846a0cd438a95b1012a5b3438ec639149a55a4ad04715846a0cd43df84b784fa542c8b486a30bb612dc04a956903223f140b285bc827f17dc09f83f28e1f2ddc1e18ab087cb1efc1f2405f8de2592202bc5d50e1e4df4b91871524a2)) (q (ReplayFast.packedGroup 6 0x7ac0b483fb05be057c2a590c0827b00b419c8c91098e1132081c0e30dba416408182f682671a3c384956d0cb9035e30d81e0809f00b412f814502660ce4027882b086210b421486af02b604f40a080d703b605ac11e4133805a0ce4027882b0862097c21486af02b604f40a08145085a076c0b580d702662b8a06bc02d0672013c415842908621abc12f815b027a05040a2804907fe10b4104816b04f2035c0bb982d005a097c0a28049041209e4027882b086210a421683ff0672056c357813d028205ac06b83d50975035e06b8f8923ba2b7206bc0d715c909e60168339009e20ac218825f08521abc0ad813d02820514216816b072d082612f83e5005a097c0a28049009e20ac2168429041216a42054209805a0ce4027882b085210c4357825f02b604f413c814190e638dc0d685dd237257cc04b8d2902823fc20adc02d04be05140248339009e20ac1ff842d085210c4a9980e30c2e4914891857510d616fc0ad815f0412042c0328039014a05ac13e84c305da0c1c0bb83ed074a1dac1d18cce87db09f40168339009e20ac218825f2a6610a40a2842d01c615d40ad810b02be491430b886b041200e4052816b074633021d2c1a10e924b443d2430784fa00b419c804f105610c412f95330852051421680e30aea056c085815f248a185c4358209007202940b583a316010bb613e802d0672013c415843104be54cc2148145085a038c2ba815b0216057c922861710d6082401c80a502d60e8c67e427d805a0ce4027882b0862097ca998429028a10b4071857502b6042c0af92450c2e21ac1048039014a05ac1f2802d04be051419c804f105610c4a998429085a038c2ba815b0216057c922861710d6082401c80a502d601241ff8e79305a09f40bc8b7e84fb00b419c804f105610c412f95330852051421680e30aea056c085815f248a185c4358209007202940b5827987462ac212fc02d009e20ac21887c2827b1904110864f1379032e7e9880500d6138c06540c183b24c84a2f4095809204f47cb80950182224c8628ab2845f01245dc88951fa608ba104c6d505ed030630080c0827b0124300802b173a189445f8bbc81830c1ccb390ca812b2e7c5609451170501567f785f10aed013e09e804f03b600b419c80550c460514226804907fe0254213820904f2097c13e82ed018109e6016833904f1097e12f8305a3ba60b40bb8b1884bf097c572933718b50826016833900aa113404a8427027a0514024860d0b8a0ffc027862304da54ccaff8171041230a46df8d5d2d0e235c7e985891b263672104c1710d7e1662060cc5901823f24571413387822c3a06bc3c11621025606b802d00aa051419c844d07fe04f402781db012a082409942ed87aa2d1a13ecb4b07aa3202104c04904123e24c16817715c102560168339028a08d404680950e3a5b34967956904f9082612f84ba81af00b402a814500920ce422681db009e04f4221802d0bba3fd40a282bf22c227c433f953304da171419c844d07fe136c82180212c560acc17682f304825a7cb7786df1fc21ae41c080c72a5a03cc9a781992f76513461481d90412204c40a85af10da133c06b83c10902318a09ec04f03b600b419c8055028a11341ff813d074a0fb42068279846a0c14b6e95c32b465a7ca8680e304f1103655e83d516cd0fb60168145009257fc0b884b917710e9609e802d067211340278442827b00b419c8055089a05140ed84271f122d9c11a89f1011a025438e96cd1f3e5da42f140558f86013e02787bf005a0ce4b7e404f83b61efc02783ed081a015422e83c317fa34cc68286130eca153c364878d118e401c09e957e80ab10341f681db08ba1efc02a8b0b16861d1c1d24055805a0ce41368054874b00b41d2807b1681117620683ed0f7e3e24680440d805a0ce43df970087db1efc027802d067218a2027c02d06725bf402743ddafee224c8038b5717361064791404f809e0ea62a38066809f076c01683392e02013c5dc4055846a01ec02a404f805a0ce4b7e83a900f63e2402743a9805a0ce4b7e80670e8e0e941e0804e83b7076c3df8623075204945bf43a983b61efc1d1c52b005a05140248725067211341ff83a31cf2381c3a292870c1657921d1c02d028a012419c844d07fe2ee41d18f21079a2d9a1d1c02d04da17143398171268a58b42f58bba83b700b419c87c32d7a076c9318cf300562dfa0edc1db0059017e02f8a63153d0cd64998069140d0ca65558ac12e122aca181c5d90ccd08e62ce8892843752e4a4b82f6826f2d040898abc80a70c0cb97402d80a604dc10d802d047210b44b387c107aa2d0211cc02d00a6086c3e082138d8a019a016c053026e086c3e08a03140200b42168213131d00b63de87c11b7658146ab8bb5035a019c8548cf3078200b463b82353292164432186452b861e64a884137843604dc02987c11845086e311821b00a608e40898329125e24b41d1842d089a259c19a8ef709d6084e0dc842d2102085ca41821321cd0e8e08980670a8e044c3a2892d125e58140d68b9b234223748808f8916ce65245d4855f0fea4d749de8bb10bfe01249c585d92c8a073c35891928663159456843298472044c2c680528427405c1098718847304dc029823916ae01a430380af18120ca403384271922259c19a817b079a2fc2194c0690786) (ReplayFast.packedGroup 6 0x406c87850c46047a104c20929e50836a7398bf31690826ac48d0683fb1bec78941f7915e23820edd5172b1254620dac025189505060168140800300040ccc0d91b5d03de8bf91b30b3e407c4224001800203dc19d8785192200aa0bdd20518a503de01680d901ee05ce61783cd2df105066a88f1281ef03643c2802b084e181401684612f4a03dc2df85212f82330c44a8025100a23243c685ed03f2032466594d3107503de01687c70f0a3a4c07b81990dca341c76d907b21f503de3558ed920660a0c1bd890515c1000606c8785005a188c000814101ee00ac5b78b4f23f62aba0a0c001005a2dcc0b98461000210bc06c8785005a00ac0bd844d052214840a0417b805a03640008785005605cc230842f028204f4646414182820754c5a8785036a06640fb817a836b075429f87852162050431181b503aa14fcc5a861b1e160d64805943d1e1229c20daca5f0b0248340bd4199a21e4df4b73943d06621bfa0bdcc87079e2bb20b9c17308c1050650c83cf14b1000606c86230f0a000408fc0f700560f72000c461085e03643c2800102e6047c0a08521052211320a0c02d240a10bc22682911a420eac0da91b3203e063c2cf411f885e0754c5a814103aa1e1408f4173885e040a0a0c13d16fd040e01683ac8003118421786230f0a00ac0818141000214841489700800300b490282650c4600ac4f781d50a7e5c0476a8e1705224384a6e80cf01aa34847518ed91baa00040cc85cd14920c5495041418f0a118421781d5316a047c2df97c1112a201409e8bf10a6a29ba09ed1270b260de208fc02d0a7e3a4c6658e170d820b5cab08edb0c361b92081c7850056188c016833f2e010366230842f0e361764adb869303626272047d939076101c6b188bba809f06c46ec83aa805b023c016804f0672047c44087bd02061f0403880d91aae2d047e48c2281b30364027408f805a013c19c811f11021ef4081808f0f8201c4136844d027a08d404b8f732e0e0e7cad6413da376361c3558dbb1aae31dc6118d8f0d3e648438b813d1c92366c6a98eee827b038c36e93490fee0bda08fc13d009e1f04047802d04da0ce422687bd020601c4221811f035a08d404b824e820700b419c8c91020604f602787c100e2084a081c08f0206013c3e08071023f019c1e08c76820700b419c811e81b31f040388dba811f01c402787bd024a013c3e08bb500e304f4303802d067201c4440810301b2050404790d91811023e0a080d9020604f4047816ba4225f0c58c414181b21d140168339020601c4440813d22aa224c86b9655084a03660168339009e01c43de88811856050409e804f0f7a023c06c4141805a013c19c807111021ef46158419009e1ef40818d5e811f013c09e80690c3a00b419c807111021ef4081808f04da46ec2ec82092c320834355814117e248444008c328283200461e413d805a0ce4038888116ae05ac0a0813d2f862af20b5c141005a0ce403888810206058e212841b16a504f6016804f06721ef42e5810304da11341ff8163237601243008bbb0e8a05ea038c103027a05ac0ed81fd00e2181c01a862321b205cc1e191e517ed07f601a8c2b22aa224c803965083b70ea409ec13d0b96040c027802d067209b48dd844d0f7a012403483ff28ca18045dd817b82b6615c5d884831751056e5cd8baf2cc22ea209ec5cb0206023c0b58163006a181c0fe8cfb242240aa081c15b00d2013c0ed842702f6013c04787bd02b64554449813d020633ec5f890d72c9a2bfa0edc1db027a040c22f847283b7013c09e87bd0206056c61591551126401c0ec8363093905ee1a887332b5a05ea0adc02d067232440ad4163811e2dfa0adc14103b604f64b8802c8207013c3de808f005a0ce4b0287d3089a09b409e80690c3a46ec2ec849b1fea1e643948103043649ec0c1991b01be33ec22f8935126e008209ec02d06721f4c0478b7f072e047e11a8097023e00548b4411f805a013c1368339089a20cc11a80972e865c1c15582a30bc61a2c369408f827a047c047815b02c600d411e9131181108f63038035015e2b2a0b1c08f027a047c0ad9211079e2c6209ec02d067232440ad808f023e00d422f85ad15a5047e0ad8069005a00d409e8339089a176404787a1023e092206fc1ed05660fea047c04f011e1ef494b40d9a3ca2d22047c04f02b601a430e803506d600b419c85d9089a1ef413680d90412023c06f811103c21e640b140df8bb200b4618927a811f176406f927b0306023a104c02d0f7a0ce422685d90c3a038c36e816385ee0c0c08fd61908850366016804f04da1ef419c844d02b601a42ec861d06d61ddc24d87990436040c93d8183011e5c5417982b307d64f1c0b1408f82e200d406480d9011e25344a78162820700b419c844d01c6615c08182f30de6047c9a1415b805a0ce410488810282056c55e990f16ad08260ad85e083b7019ca0b8b5682d71ef4027415b805a0ce4226815b085a498a0adc02d04da0ce422683ff027a05040ad85cb16ae2e6c964979111ae58b47e993452c3205c42ec93770091056e09e804f005a1ef419c969282831634027413d827a00b419c8c91009e09b41b59345012e5d0c4f68141093617640c18d651fea455c3239043256e058c05f83fa828300b49a28171067232444f6809706d60124726819522d2))))) (q (q (q (ReplayFast.packedGroup 6 0x9403a80690c3a000401680950e6606641c8817102824554081889501aa20145219551159605ce1ea8bc2828318740cc8733072206340b885c70a4e654c88786ab0282082455b87950da21b5c42a8b951f7e036c0b986ad1c3d05ce7de966b0b9a152c189848d2b550506c5f900e8207455444a880509a22b4c1ea8bc8804b01d402f80690c0e1ef4000802d012a040c1ff844b004a326c86c8cb4804b1ccc30e81412b32083c0128b0d238e1b5c76d41418e6618741c8818d023e1e544c494ef288904f61c38ac4812b0924a7d407580be01a430e87bd000200b48dd852f012a500403a844b0d56188c1248b6d2066076a07bcbe719a209c4534409580d2017c30e81b12c8a17648dd802d0a5e1ef400086230206112c1248b6d023e1e544c4853f288901d60d891830bb2060c7fa88c480e30cec440406d9e7a027a02fc0010056097a000c071005a00043de8faf00be01b403a811719f20f3c5a3407580e21ef400081c080db01c4bd2802d1f5e1ef402f8427000201b403a80950e3501b60008071005a3ebc16c87bd00da33e2038c05f084e451403840d780d22dfa038c427184200b403880d70d2a4354878913927fe07dc8f787311096091a06bc071084e308401694f529a63eb462394a080e33084038835107120e2c0b887170e6622d4024407180e2035c034804903262dfc73d8717116a05e455e40d780e200b40b98c21084e187403897bf0eee017c866802d0c46035c23680f727ee175c1ac87991a0e4eb467f87d10c860fbc9f4906b07563f2c83a84b1051a345207bc6ab01b340cc76c40d78c3a449c3cc837106f204f42d1835b292e063a038c071009201a45bf83791a5a449a038cc21084e017c22681b12f7e1ddc01685d90c3a378c7fa9365028e054c67b90431b9a0fe2036c22f07962d1a02fc427000200b402f87bd1f5e01b403880751922035c148852101ed035e03a802d1966036467c4075832e381a036c05f00021ef40168cb32f4a3ebc38d806d042601d4aad829103964d9468385d9178e402a03ac00100be1ef4bd2824f042600b4659806d0e36109c0d8907d0efa3ebc0a092052cea0a4c5dc81bf000200b465980690bb214fc06b859f2b6e236c0b8991700e9084e01686e5287a1ad4370866f01ae0702036c02d1f5e1ef416c833f0425017e213805f06a243c4016913925de1e04c4686bd2f7e650c226871711620e240b888b50092634c19f405f84da109c016807104363244036805f05220eac2908c71032640041be406d80da2dfa02fc071043609b403690cd0eee109c000802d0c460de4893819324a2423c2cb92e70f321e6c02f811529e64eb480587d10a3e0fbc2be8e951d2e12b452084251455086eb02807104da01b4213802d089a0c6c5bf821b29ba0a442909364843706c43bb8379224e05c438b879b116a01242ec816f2c8a086a136c06d04bf00045dc422f879e2b8a03ac4471c7a371472180751c1101b601a8069084e00040168623045e01b465991551126097c226826d00be09e663882910a41017e659813d224e1e6402f426d94b2323cbd38bd680bf32cc3bb861d06b20de4422803d06f2165c132858300be1254232405fad42160402f8ed684bf00b40b9406d80d23084701861d0eee109cbdf80350c4608bc016844d00e20c6c12f85b50bae5ba42908203052201b46838cd31f3a33642c0805f1e95097e30e877718e20d643cc853f0b45036689383791d26423c2ca836d25ce3b2c06c8cca8437109cca9802d0d62086a117c069184218740168777084e654c0b785d9036200d4b2280710d620c6c10dd04300420fe415b8cfe80e3109c0814001800201242e08785032e01c438f821a80e311843c28001005a3ebc0cb8daf08c210bc038800100921e140cb940121221c6c226833b0d5658b438f81331efe29341c288ca8267075409998b4812b113419d813280e300043c28197005a2dcc04a8071049e1e140008049032e08ba127c42d03721d445cb802d201901c63c28001032e01c451e8bbb1736106c11ec32b0edd01c63c28095000201240cb802d0f0201c204fc1b9085a00b4b02926121ca420410b85f9206a11349d387c30ea2027c6c4875720420a4480b8fa11f4e53ca04ac7850002065c0168b73000201242e08785032e181404a8f97112a3f4c237822f8e3e170410dd68d1735025604a800100923e5c3c28197045d025600080950092086c38d871f047a0a5c17d423d8f0a00040cb80490e3e1cec7cb88951fa622d49ad817108b258841958a3c843700040248785032e01c204ac02d067e1e1400081970c46086c11e96bd012908f63c2802d04360004024819700e210bc0ea90910e3662d4661823d29a6158c716423d83fa511437281ef20a901c685a807084371e1417f4213884e1cecbd281d5005a06c4848871b06b6330c34783f903da084ca6993df1c59084e789944520da53448e495191cf63f64819407196fe1c9c038419983ee083cb7440f7a40a05ec2f980f6823f37848388f1281b30fc4036c3ef1b990006016800102262dcc0168001023e1e040dc842d0f0a03648a284611a4219b403686e501da183c716406d823e00042309305015a10b406c9145005a1e04089861b250201b444b911d10b622544648605173643bc4dd8abc823f0004089819881b3000404f84608003) (q (ReplayFast.packedGroup 6 0x1e04226994311620e245788be102525b74a8682bc8127024c25740258222044c0a280248227044c5324129822605143f58a2f03b20674094920914cd04a60898145079e29647d783c314b5044e094811317c104a609e8129035a1fac3c2862316e646040544129825212ca09ec7bf004904a60898be115e200944bb897300de175430a83c31baa4654033411f8f020d8a089c113193e1efc08f87eb0f0a188c5b981292bfe062c054412996e6076408f8113193e1fac094897b12f22bcc0ce83cf191e03ec100900731960f5464e98d3185d04a65b981d910e21faa08fc11f16e61fac03392411969047e2748113869a1faa088c049193e01845b840bd85923d343ad8f5280bb14ec05e805d022902c608080610f7a04446a080b1182210643dd811281631ef401a80b0822701846088d7905323802088c7510362588c30e85d902de10d41d98f0b1d86094c34241018f7a4c9c5d140f78f7a02c63dd8bdc815f1874397866908e219e2047c9cd00c224b203ac5551ad1017e02f80af00ea0d0c058405f815e01d43a9864500be06c42ec91bb020203dc9b2808f26dd040605780750bb21d4cc9d40f7b2364dba057c7530c8a06c48dd825504060ec4057991b230502be0d891bb0c8a1d4c12a83b1015e03dc042805f23065cac29c87ca81ef17649b240af816202bc14e8e56815f017c31c85d9036249bc03a80af023e1d4c7f6849104aa0ec41018645237603dc088972b020104463a981b104aa0ec410186490c8e05bc1f4935705e903de2bd86e8815f01d41a080b080eb02c43a986470c8a017c0d885d9237601d419b833b04aa080c8858f2107625cac9328a710f9501d60d885d90ea619148dd807523061a441d8991b076501d68dd861d0606192432380b10bb2017c03a916324f602bc3cc8111092203dc0818d43004205bc19e904f05e90446a9995b70f9502be0a681ca80eb060c8dd861d06061d4c31c805f03621764089811f015e54cc07185bd02221a342cb937900e902be02f8639023e46ec30e83030ea6192432381b10bb211e40f08793015e16f417a84912c55047e30e87990dba11e40f04113867a02c2088d2bf0f3d040e06d84d71a8503de0a991d081631d4c322864300be06c42ec91bb0162288434883b30762496ca1985bd2892124407b83e915bd03de32486470bb21874a228f13122a07842cd87970306450a058c7530c8a06c42ec91bb0c3a02c407b8fad22c65cac34883b081ef017c2ec81b10ea616f424880b10c92191c32180f705ee0bbc05c802102de0a2a07bc5d903621d4c2de84910d2250cc32486470c8a46ec30e830307620aa404b80f70206060cb9593570eee4e62081c1b10bb21d4c2de849124b61924323805f0c3a166c93d850126ae05b4a63410190e645ea07bc5d903621a443a983b1040602c4322864323760bcc1f4888d058102c636e805f0362176430e80b105c61e640f0925b2f0102c63cc86dd0362176430e916303c2496c08840af8bb206c4937912f0ea61924323925b0b7a17f493d84910186464a03ac64305ea0b04bd287ca80bf18740d89644809f00d40924025993e01845b9400180be0094057804f016201d40008069022e1ef407b8101084a2572080cc2b0832357a07bc0f702d6040487b8893106e066c60441019ad62b2a07bcb4923ca30aa027c0af00ea0004080804f01ee0ffc30390d91632479460440f78002017c01280b1015e01a403a81010c3a1ef4016844d01ee1ccc089810305220eac29084008207040c1c84113b17e0d4a081cd0719961e54a7740f78c3a03dc13c91270f32243c41d404f815e01a42ec805f237618740d896450002009403a80b102021ef49b28103089a0a5c027410380d200b451091bb089603dc3f6811e81ef34e407b410180be1ef403a80af0c0e02c40009155112a20140808a4b05623032080c00100be02c405787bd22aa225440282b503b2181cc0440af80be1ef45dd8001173602c43a280af0bce2ae2058c02d00ea02c45a7800116de017c3de8b75004a22fc30080490e8a3f244518aaf01f6045c51740b180ea00b402f87bd000251f4012806901622f8c64e91e522aa2bcc4498117200e271c53340b1804a01d402f80690c0e00b43de800128fa43645ed94cb23ca224c57597a7022e297203ac07502260004016842d13a62dcc5088b9a80eb017c089858c804b0094089805f0f7a1034216802d01620eb2012c001004a040403a8e1d004a163402f4101804a017c3de80010202040c8dd80490c021692081c24916fd0406081802500be1ef4080812916d60f545604129804a2d5c02f87bd00023f241944103804a017c3de8001173e2d4c0818ab302c65f0a081c025000207c4000805f0f7a28d45a991bb009208e47cb4075804a00045cd802516ae017c01287bd1776078c02f9401004a58b42e58075000200b43b581630e8a5e44c9096870e2e235c46e916b22022dfc8dd82af00920f9c30093bd068a220c0ad854b071a471c09484cd0c3e1b5c28b4075805a2dcc012c05f00ea1ef4000802d004a0ffc081813d163215b4193876e827b181c87b91e5112a20140b9802d03be1dbc0fc82d1058e3a4cacc8eb28207181c09e8c9b23ca0ff2012c05f00ea181c3de8001005a009461783d50279025630e94451e26036c3cc87950a061fec7b5402580be) (ReplayFast.packedGroup 6 0x5c844488981006a1e5404a87de81af035c07c410388963ca2057c0f9000200b40128225275a028c6238b07015e3c34089809900fe022c0a68153028e04a415c94e7111e030c08185451b2e1f447178069130104a6006802d1e1a4eb4112904316fe1f440344113801a03e4112811316fe01a492e906f0395044e0168f0d275a030c0e587d1178d02be016802501f2000411280a3160e311c22680af01321aac19640af839602bc089882f283256fa089c00d275a08946f0958901720fac15e90730c864bb2057c63b057a2f1c05c861d0bb24be40578498814700b419d9345012e028403980a322d103e667987c101d3336c054c06116fd028eb42988081430034007825680e70aa4c4182a2803f137c06986cb0dca03b4721401580021a840d6801f22e6005200fd605005a06b46e7800100e6009400a99491fae0cfc1bb80f88037483c46b916b082e00b401283470a590056b028001005a009400a801b0092196c5cd806716fe105c907834711ae0abc662401b802a1d14b0286010036172c5cd8ba9082e02a40ad84830abe2ec451e83c113ee2d9c2d891ea802b005400f8bba80e700140d696053042061c33f80a2803f06b4b028001005a1ef400f9821030e19fc095401f835a10c410b96050002498c2534015800200545dd81ad2c0a00b43de843127c6420410b94830bea129c1b0801f0bb214bc00690672eb202ca00fc00d005a065439d8ffb06e63d0c1214015801a06b4b028001005a0094311865b00922eec3de843127c60afc84084cb247a274ca41844d0bea17e49b68719067e15fc00a8f43153a05c437292752a0e2e442098b9c8037000403340159b0a28f2006c92f0142003430e80150f7a114c00d800100e617648dd859b02e203a400f89ad07762652074c01b006a251a039c01b006a0054000807302260034050845301d205c46348733002a006c00085cb2a8a24041e7897c82270034050845301d205c46348733002a1ef494b8cfa81d3003400a87bd01d2007c50740e9803600d400a800100e724ec1e188f8803f005400d80010b9600b4012800d00e6114c7de95450192033c06a88e91f52267200dc0a1001a00543e0801b135e007c8dd9095121643541e189a0803f003429e80148037003400a87c1003624fc05087bd140e3f2448591bb0249006e050800d0c3a00543de87c1140e1d14016802525ee0f144d7400d801a005607489d0801b003400a802d004a193431f86e72a12006c502892b301a279a00dc0a108a64c2c0b1400d805a02840398453001a193400d863f0c3604a40b580e6802b172c006801f003600540008113126226ac01a915d1291044e089892e82530284326863f0251044e01680a100e6114c006864d003618fc089950901ce186c0b5c6e12431044e01680a10c9a18fc08981298c3605aa089c035005a0094006864d0c7e1b9c089824b03a2603449e4113805a058a050c0a101d3018449740a18142282c0748aef267203a60b9811301d205bc4e040e981d201cc32684550c8e1bf4762411381d2194431f80a10e6e19340c78953214a04a4370811305d23d8a0c7c17329da03a20b9c4df13a205be31f80a10c9a1b7c3288737005a57a47c040e981421f340b7892e8143028403089d1014203a40b7c0691405028607480a1032e003400f801b002a24cc48e8917125605bc0009417123d05be986843f11c503a60cb9161063602860cb80a1009203a419a86af02de00d4501416f805a003400d80e70c9a24ac000891f11c605bc9de889321ae483c4908777031d05be22984570a9615744ec892481d31f04050c92f032e07044e481db00e658240b7800d003e01844e280e9032202840b941db80e615ac17240a182ee01840068015137e02840378dca81d30184039960902de114c006801b0bba5f8c55d80e91382386c4df41c1832e003400f801b002a00d4499891d0c0200d4491914d12420f2448d9307077a247a0cbc92f0f7a22720c7c2bd085231420b9c90300c223da0b7c8e300c223b20b6c069024905ae370987a82c7193400d82bd02210506716813d85e60092094c07308a6115c0ee4113a4ce00b4012832b11e1044617a94f3004902a62e5948e810f09a479b402596e6009404380a9010e1e143f58cae815302a40438b7300c2327c3df8cae810f2dcc01a8be116e6018464f800100ce457c5b94025804a32bc5b98087006a457c5f0408796e6021c01a91551126435c0308c9f02222ba45ec81130f7a593464b411380c2044c64f4087804a04445b98061193e021c649803500d22f648dd811383a232ca043c025010e2dcc0308c9f07b232bc01591bb00d1021e0128b7300c2327c0438cb3237604a2043cb7300c2327c0128785010e581408981d117c1044e0308113193d021e3c28061193e021c64c412980d232ba089d60517be4904658806112ae327a012c11116e60094089806700c2327c3df8cb500c21fac64f924117c2581464d411380ce0f0c578402580c200942c187eb0e3e184c64f992924d605c446388cf21ae488c3f587650bba21cc40d887b02261efc64b41138fd6009438f85c510fa161c25987472456125c42f411196e604440898c9b0fd6009499b992902e257fc578411396e6018464f8001195d04465b98061193e000465787eb0f0a2dcc0308c9f0d2a109c89c835121e2))) (q (q (ReplayFast.packedGroup 6 0x3b9a062c0990189051e19d805f018e03be02f8b66818b0cec02f80c52a662d9c063c06918ed031619d805f005a00945b38c7d301a319204cc00d01420cec02f802d004a051412c865b245217640c591810132054c0a6869d030a16e40d590430e6a0084abe95ab0712261c08887130a9a186c06240a1801a0cec01687c9014205340e580c70306008405c81da818f05340e5820302e200b419d87c900be0124405873b285e33e43e78c36814300b4012833b0f92168a043c6413049017e02f8265005a021c33f80a1062e563cc8f8de504d237ba050c0a101de017c17840a181de0284225805f010e072c6878265005a0e0406383ab051a09dc6f68df1072a019a077c05f01de3cdc13a8dfe81df0284225805f010e072c6878265005a053c063c38132222c52043c08700be099401680250f92031c13d822901de0a046ff40ef805a09943e481e12065021e00680a100be072c1018d0f089600b413294f102b6004c07784151bb6202c0d583af22e6096c35581fd010d03be02f8013039600f4016826529e200940778e5d017217649b2825b028e021cc8f81f91a25080e0169533028a39720f0c05f0396544c91a85731fb6449c09440c784ca1aaca008cb72e6e4144050802d21c2017c012844b03963e2c06394f320ba4eb415d82bd02ae4b040f6917f07ee15ccbc78f0d0f85031e050802d21c2441c3cc91270129017e0508265005a031c53581e100be1b8c101405f814205340a98099018e078402f8a6b04ca54cc18f895b000255aa0a3c28304ee3c1a02fca6b00be051a0f0c09904ca1aaa02fca6b04ca39044ad802d004a55acab698350c3e017c435882f0595051e132802d0dc641b4ab68087810e3c7a063c0a1028e02640a68265005a009410587bf0d56031c2588ce70c724d04ab68efb1cb60c6475440c79db6003410581450bba1f0405081530132078415f82650896051cb0886ad0c6217d42f8814d005a00941099507018e107c8b7896900cd084e10582650142112c0a981472c22026435685dd0f82078431885f12a66051402487bf029a00b401284a304261a54acc85a2842709841a48dbe83fb07f4034831e841700b401280a1029a168c13280a1005a339c31c956d0cea22bca6e8fcf0c76080422581470132054c187820b0f861884ab0420b805a4eb43de84a30a9a3b5a104c00d0c6d080eab6895a8403053468d41e184ca40cc0f081fd84ca58b20fcd06d2c521aac24485130a1e56f20b1cbb5184636ec6c78da703b2069c37a93d08273003472340a19f120284132802d0f9219fc123866b027209bc04c86710c76113466f81412c3a0be209cc0a104ca00b43e4867f048e19ac31c93f3050d02862268265005a009405080191bc202e415e863b0c861aa44f0825d084e07c2050c265005a0284c1a86e52a663de44f096fd04b902863ce87990f2a11340168163012a19fc1c58139323a00342268265005a0094a22922d22e61aac4f0839f2ad602820b1c00d0f321134016802506d650bc73d816324ca646ca229057082a202a0f8c02d03fa00920f5c36b024907861b583e483bb402c08841db805a341c01240c5801a17f491680c502210166006805920863fcc01041c1932635e20cbcbbb176a2d5c0008e04831f52342fe820b1f35061e7118e13062238620b9c0d702a905beb198d4882d72e3c06789f882bb00dc89b415b8016023a00cc2ef1e260092005c02d004a04a40b58225044e05cc32782210c82002c0ad815d1e320b343708f6680170034112822707e6194c3278221003a002c00c864102de3a0c7df8395132d05ce0b58129005a009432982250442089c2258f13295650ba0b5c16b0252058e225802d004a08941108f130442089c0b1416b82d6089411383f3136505be112822704463cca0b5c129005a00941128221044e056c0ae8f19059a3d9c0b1c799285d05760ad8129044a089c1f9822107b63a0a0adc129044a08841138f4506da3c3a094c0e916fd04360548cf316fe01843df8cda8207416401240e980c2336c0548cf30f820f92054c0a901d103e631c94b2815303e4094810319f22bfc016802501523a246664103821a2fc408187bd19f504a65f8810d806a2dfa07cc1bf021a29bc016802516fe000401a860700ce2fc407c8df51999043604a8b7f006a00ac0548bf0820702a4666921116fd02a60548cdb0002019c5bf810327a62bfa081c0a919b6040c537809519f22dfc00080672482255c67d410381d200b4012810319f218145bf80010a6a019c402949301f1040e3de8cfb0002019cad280f995fe03e467c80a919b61ef4b028cfb282e2fc207ccaff01d258141ba8bf081af003411293dc815f123c08696248143096c7e18b1500b6382c789850f02b902560168025015e028409480950eee03e400080130206035a094c099012e295481986ab2a31040e11180a304b5035e0e5802d004a000403987c91e265114448879d0f32559c289898103c201a2050c00d012a1ddc05780f908965efc1fc81ed03d645bc5bf8013039632240344013802601fc05081ca812b02bc07c800101ae176404a833b02063fd412d4103805a0094000812916ee2de44c08413055e040a094c325006a3a8c8eb941b0edd025606b85d9015e03e400080950227025c4a880a2812b1874016802518e25114a4b8f130002) (ReplayFast.packedGroup 6 0x18f410d8eed2b0e07f4b2f80bd17fd086e110802d004a1ddc0be827f1075082e10581410f7a00b445782130086091c31d8cbd057a02fc9a0837e8417485c105802d115e112c109838128d600b401295991759084e63482119aea0122105c02d004a534ca78820b13ba2eb2105c02d0486002400382450c7a18eca6992170eee082c1b284272bd5082e3bb802d2b2d080e719962119aa0b1c73e85851e9107f603c965e83f3109c8789941227107c607080a283c355dc11841dd9db63a4c1698ebe839b1094803945f16810036006935682fb00340be41c7801a530a0d7c00d20cd06ae00684ee830b00342244173801a4ac20b6c00d2531058e00688d282bf00343f34155801a15620a9c00d1bb5053e0068f42828f00348ed4145801a5e5a099c00d251504c600698d2822f00348114113801a2e52077c00d2d29036e0069018818f0034ad740c5801a4bb2057c00d2085028e006923c814300349d04099801a4e4204ac00d0ee9023600691a88117003488b407f801a46e203dc00d1f3901ce00686d280bf003432a4021801a008202dc7c300ab0514005804900be0154039807702ee016c6d58d3f00f5016e02d833b00fe31fc005805500e60f5403b407f8dea01ca03dc7c11b5101de6c18b4880e71f5402ac05b06760514039924500a901ce3e0960900be0514024800b005a01cc03b8c2b169236544848d9e80ef016c3e081450676582402f8049001601ec03b83d5165101ee7fe8ae10f222f4203bc60d0d3e0f544438b4680e7582c9a090451ec1017e02d833b0016103202dc44d07fe1f040a28049001600b4012805b00be22042138073060a01dc6ae8c41185101de6b58b1a80e701cc5a493371abd01ce5a584e71859017e02f800b06c62d2202fc145009211341ff87c10016019c02f8761267a383446b405f87862d1a02dc00b0752113421388811c62002e0058097268a05c419d8951005a01dc226805f011601cc051867f00fe01ec3df87b10092023402d80c9012a00ac0fd8db880b7057c0aa81410ae660d48ab805b1ff10256006802d00160cec04b807700be022c226807312a2028c33f807b00fe1efc3d8808d009253149a280db08fa41540f89443177200b4012871f2cbd023637286210fbe050203fc097088638dc3e1407380be002c19d807280bf017c04a91bb00fe01a4016802500ee1ef43e08dbb1ad6355a045d589274e055203fc00b067601dc3de87c1089a2ed40008015088501de006960500be002c04b833b12a200b403b87c1012a1ef43bb867f2376451434a804907fe01fcc798ff50b7e0234705861f0666022c03480671b1e369c6dd8c232846120408281a731650236006800b31e6017c04a91bb00920cec8a283ff268a060404b89510cfe1f040af81550a964d3c045806902c6019a045d465176a18045d48bb51776120c5d8407f801a002c9a2805f012a060434a867f012e0cec4a894bb208600841c083fb017205ca03bc00d0016025c19d8951005a009403f85dd2a663c8422686b126861b94051808d0356008459c856f0c5a01dc41d407f878e002a039cf212df9017e1b5807300be002a039c00b067611341b58097268a00b403980252802095408b8427178e01fc15c850880ff00b4a21836b18be5ccc01286ef0091017e19d81128017017c00587c118ee01fc02f820a80ff002c0168a212376025407787bd03d60004009c371224e35941bc400b8016004c0a287c28017002c009802d00fe113404585dd2a663fd4372816d0cfe0afc04c408b80d2054a03fc01300be2da403f846116c901fe006801300be2dac5b489190092002c0168025196e54ccc7b8b610dca39245b18b4d084a3e0a005c05f0016051c5b3400b80be2d9c063802d00fe002c050808b0dc90286942800b0bb23fd40c2400b8016062cb0f408b801a186c8cf85d91fea00b482181cd030901fe006805f005a01fc04386e52a66022c34e90bd018e00545b2408b80be07e203fc3ff00be01fc0008c770026017c2ee81451cae3fd4024808b16ce0614062896480ff0284006802d00be1a740d68dcf03b608843e48b150cfe46e40c285b100fe307a050c44b029e03ba009c05f002610c4215842f0f7e1a72009c05f0f7e04c40e387bf089a00b437280250efa5efc0999761002619fc04c81af31e63fd403f8e0b015e16c42d981cb0af215340319369130e4b2c1c083f28027071cbdf844d005a1b943e480130142001c0458c311a1e00f40ee41c783fa10ac0f0813385b2071c099871a83c307f421581e12f7e1df40169761040619fc1088099035e3fd403f85b10b66018c9b4814b02864b2c60e83f8842307f4215877d2ec200b4c1a82111fea01fc05785b31e224da2108c00d005a07f4101867f08561df4bb097bf2a66017c82198c90dc23f94105839b1891082e0348b66840707840fe877d085600b43e4801304061e0c918882f002e07b4a36420388565efc01680a1000e022c0708d0f03bb07749b441fd83c254cc02f844b026304c40fcc00118ed04c602f869d02620efc1c741e1aa66017c0f0844d2dfa10c434e41e1aa665c020c2c09901de053c314814f02a7017c63b414f889a051e1ff805f028a1efc0248c7d018b1c7c2988c7e8133003402f802d004a0cec0508099018a05340e58181004202dc05c81470422395c22587bf2aca)) (q (ReplayFast.packedGroup 6 0x19c5ee802d1f5e0dba036c0711b7201b4094872100e6355c5ee800b153e01c46dc802d004a424c5da406d80e236e45ee802d004a01cc6ab800b153e0144033806d015a2ed46d680cf033d01b66dd80711b722f74016802500e6355c0058a9f00a2019c5da806d019e27cc611407380a2019c5ee800b084e581403991bf06a243c489c85f7233a6234977854901d101ce04f8bdd005a01c409480bb2c0a308c0058a9f01da32e4039972f233e00fc07d8e4b0e7650fa05dc12917ba002c04f803d00e72f74016805100ce109c50080bd0efa01ca04fcbdd005a00940058a9f08822ed2028cbb517ba00b401283c31682002c0288a9f18460cac20f876e80e32f7405d83ff176a027c6dd80711b3600b401280c100ce109c2b08d5681832f740168025176a030461180711b36184406a81d9013e36ec9c48d191021030605d8bb5013e36ec5ee802d004a10a42168d570d9a019a05dc09f1b7601c45ee802d004a02ec06080ed1c16451463b8327021a2204033825b051d043605d8bdd00e200b406080ed0256050ca4640c197ba00b401280711b362ed406a8e3b0182027c6dd841b1aad03065ee80bb021a00b404f8dbb0f021dea05dc09f1b76308c2128bdd005a00945da80711b36035471d8c23021a01c46cd8bb50c222f74016802501aa03b40058b41017603040b8817727e236b205dd647013f1ef45ee4071821a01c48dd8dad176a18345ee802d004a002c54f80cf013e187c3de80370b8a36ec0ec814f03ea05c405d8f1a829f2f74401880722ca428c43c806708de355a05dc14f0396472405c80bb10761e542fe414f8bf602dca7791c9039501c65a0836317ba01c46ab809f192101c65ee80710f7a106c6dd407197ba2ed40168025168201c4611945f10221ef48b5819b1b7501c65da81df17ba1ef46dd876f17ba00b4012869b06560c9c0338a9f00e231da04fc09f0257355c5ee87bd1b762f7419281f2813f2ed45ee87bd1b760434095800b2c0a46ec54f8c230d2a019c024860d03b200b401280cf00161ef43bb861f013e459440181f502e200b42258e192396072a095cbdd0c3e04343bb802d004a2d041e1806707aa0d44ca181f918ee1e641c4833b29de168a086cbdd0a7a2ed2080c701023639a2074ca9f184603ec6dd84251ce6369a06bc7b71cd502f60f58bb4813f07fc0cb842300d236ea039ccb901ce02bc05c83f8806f01cc00d803700a2308c6088001005a009400580671492027c3de8c291e823df41dd8c170bda3f7c054409f80e6006c01b80511822308c034809f015246ec3e1409f803601cc01b80511822308c03fc00124c501460d6803517ba00b4012800b2c0a2a7c6ab80511b76373c20d832b055e5fc47a34051806a2f7401680252c0a355c0058a01035a4f8c3de81e703ca027c6dc806700a201e61dd810c80a300b47e8814f025500de00d807300f201fc01b87bf2472350201bc0bd1b021f146a08745219a019c01b83bb01d100de84283ff0c3206b4afa90cd03d2273445584db15ce38dc4398051006e035c01081c707f602d46b88d65070225847d699471ada1b741a040bd8c4600b4012800b0f8258146ae8a81024a033c32d8873009205c40fd407f80f2188c00d807318223024016802500161f043df81eb149230a461581290d2a007c0338c1709ba210a03cc623003601cc03c8c11005a009400587c10f7e29241f28c291856007c35f8c172bfe1374423806680f301e43df87bb0eb201fc09488730cb605c471f407f8eca0d2c46388371cce452c03340798c4604940d6862300f236043e08dbf0d7e54b203cc76b0bba02f4914840926ca426c0af817f02e200dc4e687c50b8a18343a2807f0c320f1420d87a50c62009446b81631fa60d0c18084bf00f2162a05ec1df07b2177405e89cd087a06ba05ec067005a1a6c012401b80e62e8c5ab9605002a2e6c5da87c10f7e057c5dc8bbb00ce1d84907801b11ae04a4464865b1a3901ce2228061017a2eec5ab8073207a1f32039d3af00c21eec5da8101015246ec5d98771035a46fc21c852709824bf45cd8d89049a1a3c7cb8893113e20a442486eb088a2b9c030892d152a100cca28323004a03cc07f807304322ec490b87310131040603087bb176a1dc40d6844506d60edc91d810108724bf45d986eb021e2b9c7cb8893113e20a44248181167603ccca78a95055a0c8412683b2830301848418b9a821f4bf421c81ad219a520c10b810f13f60d9c84840bd8f4201842228b570f96018405e8a3d2c122ec4a998baf164e18647f78983175102f63d084450f8a1e8422287cb0c3217743188061017a14a45cd40bd835a018449684070792580c09488df10920f44c018b67004a36cc0e981cf0302058a017c02d004a02f4a21867529ea1ccc800957d06d61e640fe820b005e0b5476d402f805a22bc222876f1eaa39fc7ac8df7072a070c017884d10a218cc41a8f2b07ae3a04143402f9ebe62b401793e51eb9082e05e802d0cea561470b41fd817a1e6401686752b0a55f4a7a87332002510c012844b175a22c41d581b58396375473a8ea30736070c13a8ada82fb1aac2ed91f6817b00b445780bd0ce2091c0218212817b0884016921704165614ac386390c7618f405e844b036a1ddc0be827f07f106d601680251dda06d205ec02d004a082cac2863b0c72) (ReplayFast.packedGroup 6 0x1b45d1860d079e04a4293839309be023c6a0800303be30440dc83d517de01ec40682b100d6009406486dd046a350c827811080f71dac0ef860d11be21fc2f792c9159201ea065c6dd004902061b18c3a80df007c03280bb009e01cc036808100de019c5d180370b8a42cc08e86eb08fe3b1457b4081803e2e8c05d807300da04a411b803680df0e4c5d1861709be01b4090836b006e1d140ff81d900061ddc2129897063a20646b888df0ace134c3d4845b0dd60872001c1d903fe1d1430689cf1396350449c876b24d24c6c851954d2d0e06940d1880301ea235c040916b11061f5c001883108a218d4359821f07cd019600f80bb009e01cc036812100de1d640668ba31ada183406880e70e8a171406585dd006e07640768d410ed649a498d927721465534b4385ab1ae2019c42b880301e6235c0fa892702e21334bd18fb100ca35a497f87fd095103b65d180bb1ada032c01b81d901da109479840ed817635b406580fd0b8a1d145d185e903620d443bb803703b235b4068860d02425e9c18e880310c221d46b881f501da3b347c281712f3605f207ecd6d0196136c3bb8ba3006e07640ff80d10c1a1864047812100ce459485981a7084613dc43086eb252617a40b880ed15ee0f047da8bef2c820164bcd40ed9ada4bfc3fe84f081d31a5c14440cb9746034461d80cb1a82027c6758c1081971d140ef876b01965b52073c073003e01dc066c0cd01c70f2409440cd80da0334030874506aa02ec2e280cd03fe01845d7860902420ef4033835101aa06ec43a83d11d9a2d9c11a802501da0d040b58e1481ab01844f540cd80c2006c1e98c3a80df1e1403740c1893206f401240bb819a2eca039c01f15ce01cc037409f8e8a06740ec84252c6e461440185e500d607d493e8d0a80e7013c30c801f1fde10fc03980ad182236045d18d69013e58243a285cf1ae2120457b80bb1a820e741e280bd81c60092056c06100364efa04fc43f0c323fbc6088d81174635a4b0487450b9e35c4240809f1a16183457b80ad0177433445580671876068421088fa815b35041ce81df0ed646841e2857511ae009444186dd0535027eb0486191fde606439998552bc206349c78fad073901ce00f843f025201cc03bc125174501ce030801b1b4501be00f87c480db36040308bba803f013c0368bbb0f82007c0ff801b00de2af2038c3cf025101be3a28bb9005a00941e18067219a439c41c8b9a803f2eec3e08bb90ec2015451e8b57003e01bc0338749219e069c46b88d91fa623240389725157901c65dc885b110a00b401280710092182c38f8f3b0b8a16bc2c38baf0eba125c9228ba880e3177430a98070316096437492452fc6166c032854b17522ec422c8ea080df01545dd87c1003e2ee403795ff245205c469f804880df01545dd87c116ae2ee43b08a3d0cc22af200fcb57177228f401680250252007c5d78da30ec2177492297e317522ec43a280fd029101b60168025009e07ac094806d00de01c406780730f82581434a8dbf1852019c0ec85c280e701bc0948055005a1f045a380770786019c1a88073195602e4973838880ef01c40168441004901c602a87c1154901be037802d004a1f046b58dbe80df1f046ae406d805a00940f58129009e01543c2806d00de01c45408d5f003e352401b861700fa13fa038c5dd005a00943c280550d2a019c038801f006e076429a81a72482200c6cf90072fc64e5c6d540718d2a019cb02802d004a01545538a490ec2433c46b88c909c2228426e8a9280df01540378a25150201c4524802d023d01c602a8aa70ec228940ff819d2482019c2138351227201cc2fb919d311a4bbc2a4899b152d01be01680250c261e1402a807100de01dc0ec853509fe4904401880d00ce401c86b88d1103a61e41ff809f02de2c6495596c925ae03cc4ff8d4c813f1c5c016814706a244e49ff8073238e0e2c33581991162295c1438ffc80ef302401680250f0a007c60b8ad3019e422c02485d523e6385c07380b906c601ce21390f080df01c43b08055005a00943c2801f00de2c645978781298244b492280f30b6a509459497e3166a01dc782406f805a00940678e1701da49142198dd500de351484594c1225a01249b685b523e501c65a48d5f005a009450680cf1a6a0f541e1804918fe04c4033406d805a00943c2804f00aa1d94036807100e6007c04f8b49321230aa04fc02d004a033c30989f315a6305c15894e1100e1c5c42d911d266e174c024910f2f0a578460a817108b201bc0e285ab0eb612aa039c055144a2a9c2278a4880e301b40f58129009e01540388aa7149210743c285310d7e477438b84e480e300b4012878500aa033c00f803713e6538426e8d9e80db013c038806d00ce077c016802500aa1a6c5534071805a009403883ff047901c6016802507b2274c3b1406d87b200b4012951b274e1d8a027cbdd00e2014402d8bdd176a00b4038804f00a236ec6ab80251b72184c54f812f05610146028806700da2ed40278d5703be01c46dc876517ba00b40128613260a0d147138a9f056259f4401406d97ba013c6ab80711b721d945da802d004a01b47a88b40809f2f745da805100ce01cc016824f0f02013a039c09f153e2ed403680711b722f740168025184601cc29a8dbb039a200a04fcbdd00e2016c039c06d00a2)))) (q (q (ReplayFast.packedGroup 6 0x33c14e88b1206e061438093410aca03d423d80c7187e566c0e5817a830b005c003829d08961ebc1fb818503960e045e34185a36601240c881850cee35d20c2c02d053a112c07a80c702f7112c1cd8123238a28720b9c02d089632ac067829d053e22c40b985f50c3e186c81b851b0cee011c0cf847b02f609040af935903070e6c033417b8be605ec26485b731c905ee2d998e482e7066428e86bb206e1e540f2416f9d5605cc0bd826902de3a6a00fc6230f7e007a0bec1b70d8d05ee75582751bb905ce75582771df101964d28bac806700cc1418064816f269463a8515016e3e3c3ca821a82c306640cd80f10199015676387bf00aa033a0a5c213000e62a209ec1e9027305dc2d14137b13e0582059c5c7016501de31d8076821f1dc408741358aaa35ea086c28b0031042e13b8250820f07dc0bd4103841e0932080c00b087d03f63df805481f300b43e540f783320524c6340b3a96e02cc1af942e81bf3afc3ed8e1681ab00a403240c5886e091a055c351004902a65968262814701840558d72813f142c27d408383922a2a03fc1e3080a65144209003113501ce0c180208073067c28f400980fe020c00a87b7013e028c01c994f0f5e037c01a861f00e6065c4fd80d5015205f40048367268a031206ac0150f6e027c06f803501aa085a062d305018903560d681b90189028e0a7815f01ee4a9a04fc0150f6e020c06f8623013e035430f87cc813f00543db8221007208ec0514039810600543db803904423b1c07e809f02823e8c11a818501f103f6095867100f21e6417580e70c3e1dcc02182031a1500e611080390145020e00a808301fa1edc11080a281070054041806f021a02f481681eb0a36052c3db82148107037c04197b6818b5ee455a8b7b07722e1a041c07313f6020c06580150ee2187c05e80c50279020e00a8771086e020c08140f7a34e46947d185b906ca27dc4fd40df802a03dc03f40d58d82073a062c703209e079c2fe40a9aaa6027a041c015254e0e0c868407f802a1edc03f81070106052403c809f821608840f880a32906011c0a0814b0271020e00a82210106011c01c87cd049604346e040838f6e028a03fc0150f6e241c3e6407389a615a4a4480150c3e1dc489e81e700e501e6338824e80ef190c26a80c480e751d4036c2210042054c023851880cb196424f867d109d01460288ad300362d2461d87bf026d014661d801b16921efc55e806d00ce01945a3801b16920144041807880db006c5a480010f7e0142032c01b16921ef461d401b8f420056032801b003e00040338623002a0a945ab40158036007c032801500e62af2032c01b003e0004033806500da505c9e98b4880db019403681290036007c034800100ce46ec0e894171b7d019600d801f026a019400d801f00e700041b1406d803601fc00f4065806e2b4a00dd86b0007006c03b986b00362e8c036804f00e6000c0328c110f8a00dc5918ceb30aa1ccc0b887451a82077c1e18067037246841e288d7100a47e41ea8d6d18ba4c4488781731ad258e404f4065809e006c0018073174601b40ec806510e235fa032c6150baa2e8cc2a91bb0e6605c45918fc91a823eb446692f91ada43cc6f48abb1ae1006e00d986b00e5006e00d8065079202a2032c06d081e006c036806125720ef41e98bb900ce2af48dd8bb30c023e5c8a6889317364c1c0dd401b80361f1403083c916fe46ec9df401b809e01949d7806100da03541e98abd003601841d040d580c23a345dc8bb301aa09642e280e300da1d1486681b100c2006c2ee8121011e0d4426d81bb01f622ec1e88b671b66040408180ed01be1c5c010875d04a60214bba410186a2185c030806d273a0404269856708b610443bb821d0dd60904ca683fb11ba075c884410182022ec212cc061277d0096c30802484af0b0c786424f85864112043c2c3010d037e06f8024841b0b0c106424d8586195a0fbc2c303ed05ee161817a84973a94012400d801a0092107c2c3041d09261678024805b00b401242478586275a122c2c33069090e16191c884830b0c5a2423f8586311a11ec2c304e508e61618cb8846f0b0c66c4235858656120f7c2c303dd08c61618b06845f0b0c3c1422985864b9a113c2c30a7d087eb98802482e705cc012421b8586409210ccfe90049084e161882e84170b0c77541fd85862c0a0fdc2c3324507d616194ee83e70b0c9ef41eb88ce00920f4c2c318bd07961618cfe83a70b0c5e641cf858655820e6c2c313a5071e1619106838b0b0cac441c3858650f20dec2c329f106be16192f0834b3dcc01241a38586489a0d0c2c32649067e1619204833b0b0cc96419b858662fa0ccc2c32759065e161987e831b0b0c959418b858650820c0ccd7004905f616196b282ef0b0c447416f85860a820b1c2c32b31057e16194e6829f0b0c96541498586402a0a3c2c3274d04be161944282570b0c457411f8586407208ec2c31fc50436173802481fb08fc01240f58586092a072c0e50049037606e802481db08d401240e78586091a067c2c3067d033616182b881771b6401240818482009203dc2c30dc101be19b80248007007c3e2801f0176013c032861700e601b40378c3b010249146b4807b1a82000c2b3809f8fea35c203dcba3079e04a43bb93071822434c04f8717019e01ae39f80248007) (q (ReplayFast.packedGroup 6 0x16c655883a80ab004c4d2877d0a2a3e3c0314013802601549ce8a7880ab015481b939d01bd01569ce805480271df400981fb00c707cc02dd39d1eee50640ee401380c2016c0098e1680b7187c9ce8a79046e0152015c02b134a26a47104007819e001a014c6f70465007e02780351745001635586788007188c3dd8002800303d4016805b000a0714000801f2e01001602d8001005a20ec00285130a1e137c75f82c51d263acc76a82eb089a00a46ea8293222900a676b8acf222a12840148265052a3b6432c80d507ea121476e85230e09016e000802d14f200b4000805501be40dc016879d046d015676d8ebf05aa385a026c03f0bb21ac2024c2c10e06514a023c083009d010e3d997ce807f0624039403da4760ec201cc389290a04a2019c0db076900be38b821e80570f840308928804707042508d0c804301d46b84017a66e0142009c78b146e034c5d0400f810a0082005c1ff006d001e0168342800b00b407a89a88003005400080fd0676008c225802d0f7a0014003973705b6071c2d140079db200b400381c50271001e3de833b001600b43be80130b46084ca9d89a9001e001c0618047014a027c0ab40138efa0664112814d02a2050c5478ed70a8a00bcbd285b30b7616dc11880130992018c2a690331e9e054a002c001004600b40028151199500163de80010676008c01680170056001426f81db048a144c788906d1db23b5c7498edd00663b52015c0230071005e011802d199600b4225802300020cec0a181fd0f7a341cb628087048a50d47db80e102a641b40e182090166171c06c4005ad8a341a000c001002e008c225802d134a08e4269803d01722a3c0e282db023a090c8b8863b0c860014b9780f7267614342dc85b7019e17f41f783af2ea21a9c1534005838a00aca46850d000900f600a8001002e00b44d284d3004600f45448515007e150ca1a85b103861ebc11381f528de39ec094403f802e00b44d2851308961ef411c81d3004602d4b978229018a010c02a8210807b00b40118d068003005c011844b005a005401f8d07005a112c0118017003e00543de81af007e00f411782451e2201243dc86b703aa0634a888001009d01264d285bb0f5a415410b81ee807b08e40e989a5047a0fcc104803d1a0e091478893690b6658544f195a2807f00b44d287bd01722a3c16d8fe7045200bc31d80410b66278c02495a1290e35d200bc01f002d00e6665802c802f00e401680cf0046112c01f8017009e000402d8047048a08bc04398f3013a013202dc03f007200b4011861f046e332a026cd0f04c60a9c0d180a12dea1f0a023c02d19961aec109807b031a001c337910f009255a46ba4017805a008c00b8cca8087021c0e1818d033a5b9c3ab808d1295005e01f8039005a1aeca9d80170f3a144430d81c7031a01240238ed91aea05c40248043093e01345d580691b2101363e7871f151a38940938e5e808f00e401f80170a163b5a00bc039005a05dc07a87b500721aec016819901ea06f42bf818d0426030c2258017007e05dc1fb8c13009e01240168039045e008c000806906ca0e440b887cf177100fe01c802d13521e543ce8023005a332c0cc80f1042500e601680230b4500be3dc9369033500ae0cc81cd13be04740c74005833208940a380bf01d603347cd80050b7215040964023804600b401c883a804700bc0158291053a0a7c19d82650072112c01680f500f200fc76c81871baa3a8c26f80471d4e013475a8eb70216141c4128eb90fc612940114047808e34944268823009a042c63540479d5a3af41848ee8807f19c401f80b680871d6c779402f80560cec01c844b005e5b443cc879d0f2a016c02180470ee6084202dc02d134e19c40d092df030d00be015833b00720194016402b805a033c0058051089600e4017802b00020f541e18b5c805f00b406780fd009d00ae017802d00d200aca50810307e50156a0785a08073112c01681990072031c19d812b005e058c11f805503f2039c02d811f07e2041c7cd818f0b6a2752083c02d018e0cec0b1823f03f2002c0178039050a22c40838015067627bc033841f17a1041e0be816e80b7112c063833b01ce00b40b1823f005e0e348bf867504162a443258737005e00b408385b326d2016a073c02d0016058c01780430226039c31d8cad01860fdc3be805a8227010c1c0903e818f00e4b588e1702d600b201cc01f005a0664458844b00720cec095958b05c2058c11f851f187e07e42fa959b04020cec22581b4807300b465580c70c3600e40898160807306640a58038822700b40678221026222c42258182819b3e6c4ef8132818f00b422580cf018e0334089829d0396343c09793690f86187c12b82370f3d0336063802d0896033c14e822105fa066c06680c30226343c03b98e4822700b42258cab019e0a744588149019a04f40a3950d02260eac0bd4113819a005c17e864b0c86066c11083690706083408987c282930124016844b195606640a4814b0326067c28f861f22fe486c6ba4149805a033c110844b047605241c0950d2a1602bc0c54149805a01240b9819901ea05240a7921b07e217f42828d74829f112c1fb877d0029052601685f50bf60fbc0f296dd071903d63de8014818f00b436080c70c3e095c0f240c7805a112c65581490186001c0af814f02e6) (ReplayFast.packedGroup 6 0x2e6c1ff800300560094027860303fe078c03f8019006244a402840318052000c0158025009e180c00891bb1a1617147cb83d1112a016c7e9809700de03b404481a4805300a4012c0150f76004600a8011008a00dc028801d00c60d8a008c01102020142008c1bf0135000e00a80030c2e017c022953300a2004468587bb016e1c7c1e987910119004600880150006185c02f80452a6601443dd80b707a602346a380648023000c30b8575002a023c3be80251a1617540b691df007647cc00880670ea210d41a8803101b632840194045a026021a01dc0032a6601c40284025802a000ca9980510b060094094819302f21eec09487250b061cec743402580920054001808f0022019cbd2843521e2009492f9138804b5e9421a90f10d824d640f685f90efa3d3c1a886170aea522437c8079035604fc0e7815300da5da416e803b008a00940ac807b00b5004600195330021009e013809e80d31eec05b4049800654cc02880150aea023c1e7812906c600c63a897a5086a4d641a890f10bf207b40aa846b006654f492f4003800600a6090801f0176021a001c061006200a45ab80150006002603380370021000e3a884390166002498e81e70092000c00e403180c200a42948b56805300a4047803100d2342a018c06100622e6c0278029002a3e5c4499007014602e403340a380c2069c5c580f31f6e5fa2018c061014600c45d940a38052023c034d2bb013500c6027806100523e5c4499007312203cc7db976e80530054034802900c22d5c01880670136028c68580b10039028e0188067002a01a4014806116ae013c01e85c91f2e224c44f8837109202f45cd80a3079202dc09480bf07a2016a05fd945030102f600a806900c22d5c05cc09b237e038a051c40503c634f43b2832526ea0f8c36482c9055a02f40a04031877a00a6027803d0b920054034808d010e454c4499007096a02fc046804f007a172400a8069010e454c4498867005200c404f80b92c2d00c604680150dee1be40188065002a1df402784df011e007404d80b1022e028c85d812880630e4c02791531126401c0ec84df011e005420c939500a200c405b87710162045c051918d025102fe00a8069010e030c05f4029802a01a43758029010e02fc37580c381e60414add809e80531bac014804f007a172400a806900c22d5c3158893200e030c07981052b762ec2014c04f007a172400a80690a9600a4a1a80f3017e01845ab80c3200e224c7cb97c11a1602dc1de809b0162019a061c061002a2e2c9d580672f4a2e6a05fc04f007a172400a8069011a021c8a992a11126069c803806727565e9403240a5816a156c015cbaf00c20292000c0010055004e0008012817700044ba40a38002028a010c0010041023e000808e8013000400440478002011a05cc001038102de00087588137000404d40b580022b9a059c0011aa902b600097ac814b00046b6409f800235c204ac001164902360008ba2810f000460840858002300a041c00117d102060008acc80f70994817826680f317dc1fb9771015d01de0008ba5006a35f203ac75103724932039d2450079018e927805f9fde005a025c15d2db500be0008803248605c446398cb24d600bc66e4017800201cc00b8ba280871edc3d8821c802f000403180731afe017c021804b002e05fa025c069008605fc025805e808707fc01b800100e6399403485d5037210e4021407380d20ef412c8067087206e42ee804380861d5a035c0d71cdd01a600087cd00c71eec031801e8087010c10b406383fe02b202fc00100be018c6a0406580023502031d0b700bf017c91c825880bf48e4028800124720f3c0948da51cc90176260810e807b343401e404d8d9236c2025ce8b325100f60008d68800b18ec39880bb01020864086847700de0012018c13722a900b600087c4803f000400f4029800207040308ba91762154c027402780c22ec2011c0010f95007600087cc8033000421d401187860142006c36300a1000e00a87bd001a3ddc001400d801a000c76382650242332c683814d02a2050c2898dd51dae3a4c72a8ed50f32009c02586630942449c0f0400da73a000e01680cb00320034001811106d602f426f878506860994749801110421f7476d86cf1d650046115822d006239da006c00306f204a2001c02d000600340ff8011019604440728069006e018a006c02d003a019406581110022017401680bd01ca0064031800d032a0d0c06e804c801b032c08880e50022018c02e800d005a02f400e80dd0c3e1cc4395838531e60f7c01e86b1010a16c40778023200a0a9c347809500be1f2c26a802915f9008e065802d022202f40118bcb267e0a9c7cf867b00e601ac7478dd11d763ac43418e9e80e73bfc74e8ed11d5a377c32f826a80d70c34751402398e61d041fd802280d300b4032d2bf00d50176016808e807b00b40658111017a0d0c00c40118022007601680028023059c0b483fb02ca007400880cb0222037405e801901f21dc403b806b227a13f403295550079008e5fc843b1bae3b8c0118ee0807b00b401e802d06861dc4034805d1dae038c0234069887652c201ec03d17f210ec1854065802204640d94063a776064202ec22304aa0512007c4db001d016e0008bee80ab185c762805d31f900fe2ee803f0c2a4192009c01300aa))) (q (q (ReplayFast.packedGroup 5 0x2c011800b009e00343b880090ea2018400280350c0e491c043400d803a002e00c802d0032002c004800d1cce0144002855101a202dc03083cf0252369403294e1266e1c5cbfd84d8801b002c00284750089002e00a802b009200140158045001601442e88072801701140ec802b0f760044291811b000a03fc05b8613001201842ee800b0dd65e9403287650832271c735881122d6220c1f18525061a39b47318571074d002e00481b1000a01140ec80ff011e00ac3dd80b70ea2148c030800b007a00842e786ed10d25c6c437880510ae20641ab91c12756081402d806507fe45d43be824920fa4084094803f0d0205fa005c5dd001206c43dd80110236011404787510c2e01842b88e6f00d656dc92d974d0832122c7888c7300ca02bc0208c1c8013002c2918061000a000c03380ff0012013c00f804710a60112004c067000a00540058009007a005c09a80448013002c004800d248a00aa006c4750009002e006800b00360054006800f007a018404f87bb016e019c002804521f20f044088813200e016c4028fd3110a14d4047856b21861a8c00a86a5011602742ef87bb016e184c0338747090e0184017803300ca136430a804b015a136c0d4834f0142026402c9460803700a4006400f802a003400d849500c2005c0028067013e011407d841f040e0f044088813102a401c02d88051fa622143f7800f077604a2007c069092a005c02280050a6a03b43c28495002e018403387470b9e000c04785dd005e01943be80270c2e159c269805500fa010c37c875d049202a434b800f054d009e3c28003000a018401580a501a249b409d84d9064a185401380c08037173c02780670c0e006c24a805700c2189c4499007246e021a02bc061002e01da024d245002d00ee030801e8067171438f97f50b0e1d740b880e88063185403e8721025100a60278015006e00a40188129003a02348aa90bb112605fc80380b1096900c6014801d2376136401b804f1f2e001444990070062271c0324031805200748dd84d9009e3e5c4499007000a005401b91bf1d8100a6071804f00c200dc00a800507a20ef402d8067280646fc01e80571735009e2ea86152731003e048800e804b1c7c0bf40198f760052002c0b5000700a40308031173600940278011002a00642e580030056180c3b8808f0c4e224c44f900710ce212401998b50dd600ec022809b217e62441e480b10b5603cc094932f0a4e009c04c8093328a001201dc015002200cc014805d04b100ce9d780288063009401483bd017a019a00cc029002a006421a93ae803300a407180150032011400b84392546003200cc02900c2) (ReplayFast.packedGroup 3 0x2403080050002003c0088085010602040ba81251cea075421a8193211e49441cc88450c2a175408a949702450046002861301f604a42318050801f01840328009036200040ad800b000a02dc00380fb025200540078751086a0754009817f04923fb4848848f06ba00fa003c00d0089000600680450012000400391bf0059001e03080648003002c0308065001a001407d81d9001201841a88011005603440038001015605c48fc8803200e625c9558e450ea20252003c00500b6001c1978e5300a63852008d7e3300a00b2007c1d90d0247b42d3929c801b00ec004800b002a005c2ed80748017002c030809e8017)) (q (ReplayFast.packedGroup 2 0x1400180a700a1000e0278001802a000c000800d00c2021c00280510832271c1ea83cf1022016c094880522d61eec05b8535248663fc0768171068a00e2001c06900020184006800b010e00144e38811119220140ef86130eca000c08492010f1e0324026802a800700c401240018032000c05b8623001a) (ReplayFast.packedGroup 1 0x303fe000401b805080030f4c00040038002000c05b834d0089000e001800180020232001c0150f7600a412c4001800e000c00080288007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok44278 : (runProg 6 (evenMask 217) (s44278,get4 s44278 0) p44278).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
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
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2194 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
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
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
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
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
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
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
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
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6259 := (m.poolC false [15, 29] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  intro h16 h23 h30 h56 h60 h64 h78 h80 h87 h92 h94 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u41 := (R (R (R (R Z6257 u16 16) u30 30) u80 80) u94 94)
  have u105 := (R (R (R (R Z6258 u16 16) u30 30) u80 80) u94 94)
  have u47 := (R (R (R (R Z6259 u16 16) u30 30) u80 80) u94 94)
  have u111 := (R (R (R (R Z6260 u16 16) u30 30) u80 80) u94 94)
  have u28 := (R (R (R (R (R Z7353 u16 16) u30 30) u80 80) u92 92) u94 94)
  have good : Claims4 f s44278 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3439,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z746 u16 16) u47 47),(R (R Z4694 u56 56) u120 120),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1573,Z5256,Z1573,Z1573⟩,⟨(R u45 Z2330 45),(R (R Z6854 u30 30) u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z173,Z3716,Z173,Z173⟩,⟨(R u28 Z1003 28),(R (R Z4855 u56 56) u120 120),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨(R u43 Z1789 43),Z5417,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2579 49),(R (R Z7239 u30 30) u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u23 Z314 23),Z4076,(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R u23 Z1154 23),Z4989,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1976,Z5655,Z1976,Z1976⟩,⟨(R (R Z2837 u87 87) u120 120),(R (R Z7393 u16 16) u80 80),(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨Z488,Z4432,Z488,Z488⟩,⟨Z1341,(R Z5125 u78 78),Z1341,Z1341⟩,⟨(R Z2101 u120 120),(R (R Z5785 u56 56) u120 120),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u109 Z3151 109),(R (R Z7792 u30 30) u94 94),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3496,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4743,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u23 Z1590 23),Z5302,(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R Z2381 u78 78),(R (R Z6928 u16 16) u80 80),(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨Z189,Z3765,Z189,Z189⟩,⟨Z1031,Z4896,Z1031,Z1031⟩,⟨Z1850,Z5473,Z1850,Z1850⟩,⟨(R Z2651 u56 56),(R (R Z7308 u16 16) u80 80),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z353,(R Z4148 u78 78),Z353,Z353⟩,⟨(R u23 Z1171 23),Z5016,(R u23 Z1171 23),(R u23 Z1171 23)⟩,⟨Z1995,(R (R Z5683 u56 56) u120 120),Z1995,Z1995⟩,⟨(R u60 Z2959 60),(R (R Z7457 u30 30) u94 94),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u43 Z522 43),Z4496,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1398,(R Z5149 u78 78),Z1398,Z1398⟩,⟨(R Z2206 u105 105),Z5837,(R Z2206 u105 105),(R Z2206 u105 105)⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3614,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z927,(R Z4767 u78 78),Z927,Z927⟩,⟨(R Z1623 u87 87),Z5353,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u113 Z2510 113),(R (R Z7004 u30 30) u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3861,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1094 u87 87),(R Z4920 u78 78),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1884,Z5596,Z1884,Z1884⟩,⟨(R u113 Z2720 113),(R (R Z7335 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z380,(R (R Z4237 u56 56) u120 120),Z380,Z380⟩,⟨(R (R Z1251 u87 87) u120 120),(R (R Z5047 u56 56) u120 120),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨(R Z2043 u111 111),(R (R Z5713 u56 56) u120 120),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R Z2998 u124 124),Z7570,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u28 Z573 28),Z4560,(R u28 Z573 28),(R u28 Z573 28)⟩,⟨(R u60 (R u28 Z1422 28) 60),Z5196,(R u60 (R u28 Z1422 28) 60),(R u60 (R u28 Z1422 28) 60)⟩,⟨(R u43 Z2243 43),(R (R Z6715 u16 16) u80 80),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u128 Z3306 128)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3671,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z986,Z4805,Z986,Z986⟩,⟨Z1748,(R (R Z5386 u56 56) u120 120),Z1748,Z1748⟩,⟨(R u49 Z2530 49),(R (R Z7073 u30 30) u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z286,Z3976,Z286,Z286⟩,⟨Z1128,(R (R Z4948 u56 56) u120 120),Z1128,Z1128⟩,⟨Z1949,Z5619,Z1949,Z1949⟩,⟨(R Z2782 u120 120),(R (R Z7370 u16 16) u80 80),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4299 u56 56) u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1301,(R Z5079 u78 78),Z1301,Z1301⟩,⟨(R Z2072 u56 56),Z5752,(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R u45 Z3108 45),(R (R Z7657 u30 30) u94 94),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u45 Z631 45),Z4620,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R Z1489 u30 30),(R (R Z5218 u56 56) u120 120),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R Z2294 u124 124),Z6779,(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3455,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z750 u47 47),(R (R Z4714 u56 56) u120 120),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u23 Z1577 23),(R (R Z5264 u56 56) u120 120),(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u45 Z2334 45),(R (R Z6892 u30 30) u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z177,Z3733,Z177,Z177⟩,⟨(R u28 Z1007 28),Z4860,(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨(R u107 Z1818 107),Z5437,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2604 113),Z7276,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z330,Z4100,Z330,Z330⟩,⟨(R u23 Z1159 23),Z4996,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1982,Z5661,Z1982,Z1982⟩,⟨(R u49 Z2911 49),Z7405,(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨Z500,Z4452,Z500,Z500⟩,⟨(R (R Z1354 u92 92) u94 94),(R Z5131 u78 78),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R Z2177 u41 41),(R (R Z5803 u56 56) u120 120),(R Z2177 u41 41),(R Z2177 u41 41)⟩,(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3536,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z894,Z4750,Z894,Z894⟩,⟨Z1601,(R (R Z5308 u56 56) u120 120),Z1601,Z1601⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z6934,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩⟩,⟨⟨Z193,Z3794,Z193,Z193⟩,⟨(R Z1040 u92 92),Z4903,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1859,(R (R Z5490 u56 56) u120 120),Z1859,Z1859⟩,⟨(R (R Z2676 u120 120) u124 124),(R (R Z7315 u16 16) u80 80),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z359,(R Z4168 u78 78),Z359,Z359⟩,⟨(R u23 Z1203 23),(R (R Z5025 u56 56) u120 120),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨(R Z2018 u47 47),Z5693,(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨Z2978,Z7493,Z2978,Z2978⟩⟩,⟨⟨(R u43 Z532 43),(R (R Z4500 u56 56) u120 120),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1404,(R (R (R Z5161 u56 56) u78 78) u120 120),Z1404,Z1404⟩,⟨(R u43 Z2222 43),(R (R Z5848 u56 56) u120 120),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R (R Z3236 u47 47) u64 64)⟩⟩,⟨⟨⟨Z87,Z3619,Z87,Z87⟩,⟨Z933,(R (R Z4780 u56 56) u120 120),Z933,Z933⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5358,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2514 113),Z7025,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z247,Z3874,Z247,Z247⟩,⟨Z1099,Z4925,Z1099,Z1099⟩,⟨Z1888,Z5602,Z1888,Z1888⟩,⟨Z2734,(R (R Z7341 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z386,Z4246,Z386,Z386⟩,⟨Z1267,(R (R Z5053 u56 56) u120 120),Z1267,Z1267⟩,⟨(R Z2048 u111 111),(R (R Z5728 u56 56) u120 120),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u43 Z3018 43),(R (R Z7598 u30 30) u94 94),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z606,Z4572,Z606,Z606⟩,⟨(R u60 (R u28 Z1426 28) 60),Z5200,(R u60 (R u28 Z1426 28) 60),(R u60 (R u28 Z1426 28) 60)⟩,⟨(R u43 Z2247 43),(R (R Z6732 u16 16) u80 80),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u128 (R Z3314 u120 120) 128)⟩⟩,⟨⟨⟨Z148,Z3682,Z148,Z148⟩,⟨(R u28 Z991 28),Z4827,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z1768,Z5396,Z1768,Z1768⟩,⟨(R u113 Z2551 113),Z7115,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z295 u78 78),Z4004,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1137,Z4954,Z1137,Z1137⟩,⟨Z1956,(R (R Z5628 u56 56) u120 120),Z1956,Z1956⟩,⟨(R Z2786 u120 120),(R (R Z7374 u16 16) u80 80),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u65 Z440 65),Z4320,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1306,(R Z5086 u78 78),Z1306,Z1306⟩,⟨Z2079,(R (R Z5757 u56 56) u120 120),Z2079,Z2079⟩,⟨(R u45 Z3119 45),(R (R Z7702 u30 30) u94 94),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4636 u56 56) u120 120),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1503,Z5237,Z1503,Z1503⟩,⟨(R u45 Z2309 45),Z6791,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3462,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z772 u80 80) u111 111),Z4732,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1582,(R (R Z5273 u56 56) u120 120),Z1582,Z1582⟩,⟨(R u45 Z2338 45),(R (R Z6918 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z181,Z3756,Z181,Z181⟩,⟨Z1016,Z4878,Z1016,Z1016⟩,⟨(R u107 Z1830 107),Z5443,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2616 113),(R (R Z7295 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z341,(R (R Z4107 u56 56) u120 120),Z341,Z341⟩,⟨(R u23 Z1163 23),Z5001,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z1986,Z5666,Z1986,Z1986⟩,⟨(R u113 Z2930 113),Z7419,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4456 u56 56) u120 120),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R Z1359 u92 92) u94 94),(R Z5136 u78 78),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨Z2195,Z5809,Z2195,Z2195⟩,(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3560,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z907,(R Z4755 u78 78),Z907,Z907⟩,⟨Z1608,Z5340,Z1608,Z1608⟩,⟨(R (R Z2483 u80 80) u111 111),Z6959,(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩⟩,⟨⟨(R u1 Z207 1),Z3816,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u23 Z1057 23),(R Z4908 u78 78),(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨Z1867,Z5502,Z1867,Z1867⟩,⟨(R u49 Z2692 49),(R (R Z7321 u16 16) u80 80),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z366,(R Z4184 u78 78),Z366,Z366⟩,⟨(R u23 Z1209 23),Z5034,(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z2026,(R (R Z5698 u56 56) u120 120),Z2026,Z2026⟩,⟨Z2990,Z7507,Z2990,Z2990⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4537 u56 56) u120 120),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1410 u92 92),(R (R (R Z5174 u56 56) u78 78) u120 120),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2228 107),Z5856,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u128 Z3241 128)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3637,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z960,Z4794,Z960,Z960⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5363,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2518 113),(R (R Z7055 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z262,Z3879,Z262,Z262⟩,⟨Z1107,Z4932,Z1107,Z1107⟩,⟨Z1913,Z5607,Z1913,Z1913⟩,⟨Z2768,(R (R Z7350 u16 16) u80 80),Z2768,Z2768⟩⟩,⟨⟨Z395,Z4262,Z395,Z395⟩,⟨Z1281,(R Z5060 u78 78),Z1281,Z1281⟩,⟨Z2053,(R (R Z5739 u56 56) u120 120),Z2053,Z2053⟩,⟨(R u107 Z3044 107),(R (R Z7602 u30 30) u94 94),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z4576 u56 56) u120 120),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u60 (R u28 Z1431 28) 60),(R (R Z5204 u56 56) u120 120),(R u60 (R u28 Z1431 28) 60),(R u60 (R u28 Z1431 28) 60)⟩,⟨(R u43 Z2251 43),(R (R Z6766 u16 16) u80 80),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3321⟩⟩,⟨⟨⟨Z160,Z3690,Z160,Z160⟩,⟨Z995,Z4836,Z995,Z995⟩,⟨Z1774,Z5403,Z1774,Z1774⟩,⟨(R u113 Z2555 113),(R (R Z7143 u30 30) u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z299 u78 78),(R (R Z4036 u56 56) u120 120),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1144,(R (R Z4962 u56 56) u120 120),Z1144,Z1144⟩,⟨Z1965,(R (R Z5639 u56 56) u120 120),Z1965,Z1965⟩,⟨(R u23 Z2805 23),(R (R Z7379 u16 16) u80 80),(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨Z459,(R (R Z4353 u56 56) u120 120),Z459,Z459⟩,⟨(R u28 Z1311 28),(R Z5096 u78 78),(R u28 Z1311 28),(R u28 Z1311 28)⟩,⟨Z2086,(R (R Z5770 u56 56) u120 120),Z2086,Z2086⟩,⟨(R u109 Z3134 109),(R (R Z7771 u30 30) u94 94),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z676,Z4674,Z676,Z676⟩,⟨Z1510,(R (R Z5243 u56 56) u120 120),Z1510,Z1510⟩,⟨(R u109 Z2315 109),Z6798,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3399⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3467,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z776 u111 111),Z4736,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u23 Z1586 23),(R (R Z5294 u56 56) u120 120),(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u109 Z2358 109),(R (R Z6924 u16 16) u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z185,Z3761,Z185,Z185⟩,⟨Z1022,Z4887,Z1022,Z1022⟩,⟨Z1841,Z5459,Z1841,Z1841⟩,⟨(R u60 Z2636 60),(R (R Z7302 u16 16) u80 80),(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨(R Z349 u87 87),(R Z4126 u78 78),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u23 Z1167 23),(R (R Z5008 u56 56) u120 120),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z1991,Z5671,Z1991,Z1991⟩,⟨(R u60 Z2947 60),(R (R Z7435 u30 30) u94 94),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z512,Z4476,Z512,Z512⟩,⟨(R u28 Z1363 28),(R Z5143 u78 78),(R u28 Z1363 28),(R u28 Z1363 28)⟩,⟨(R Z2202 u105 105),(R (R Z5824 u56 56) u120 120),(R Z2202 u105 105),(R Z2202 u105 105)⟩,(R u128 Z3195 128)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3591,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z922,(R Z4759 u78 78),Z922,Z922⟩,⟨Z1617,(R (R Z5348 u56 56) u120 120),Z1617,Z1617⟩,⟨(R u113 Z2506 113),Z6978,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3854,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1089 u87 87),(R Z4915 u78 78),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1875,Z5587,Z1875,Z1875⟩,⟨(R u113 Z2713 113),(R (R Z7326 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z375 u16 16),Z4206,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1241,Z5042,Z1241,Z1241⟩,⟨Z2034,(R (R Z5704 u56 56) u120 120),Z2034,Z2034⟩,⟨(R Z2994 u124 124),Z7543,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u107 Z557 107),Z4548,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u28 Z1416 28),(R (R (R Z5188 u56 56) u78 78) u120 120),(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨(R u107 Z2239 107),(R (R Z5864 u56 56) u120 120),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z3263 u111 111)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3653,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z982,Z4800,Z982,Z982⟩,⟨Z1731,Z5371,Z1731,Z1731⟩,⟨(R u49 Z2525 49),(R (R Z7062 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z276,Z3883,Z276,Z276⟩,⟨Z1122,Z4939,Z1122,Z1122⟩,⟨(R u109 Z1930 109),Z5612,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2778,(R (R (R (R Z7365 u16 16) u30 30) u80 80) u94 94),Z2778,Z2778⟩⟩,⟨⟨Z402,Z4295,Z402,Z402⟩,⟨Z1287,(R Z5071 u78 78),Z1287,Z1287⟩,⟨Z2060,Z5745,Z2060,Z2060⟩,⟨(R u60 (R u28 Z3061 28) 60),(R (R Z7653 u30 30) u94 94),(R u60 (R u28 Z3061 28) 60),(R u60 (R u28 Z3061 28) 60)⟩⟩,⟨⟨(R u45 Z622 45),Z4596,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1466,Z5210,Z1466,Z1466⟩,⟨(R u107 Z2272 107),(R (R Z6773 u16 16) u80 80),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3326⟩⟩,⟨⟨⟨Z165,Z3710,Z165,Z165⟩,⟨Z999,(R (R Z4845 u56 56) u120 120),Z999,Z999⟩,⟨Z1780,Z5410,Z1780,Z1780⟩,⟨Z2574,(R (R Z7186 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z304,Z4056,Z304,Z304⟩,⟨(R u23 Z1149 23),Z4981,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1970,(R (R Z5648 u56 56) u120 120),Z1970,Z1970⟩,⟨Z2830,(R (R Z7388 u16 16) u80 80),Z2830,Z2830⟩⟩,⟨⟨Z475,Z4366,Z475,Z475⟩,⟨(R u28 Z1321 28),(R Z5116 u78 78),(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R Z2096 u120 120),(R (R Z5779 u56 56) u120 120),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u109 Z3143 109),(R (R Z7783 u30 30) u94 94),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z4679 u56 56) u120 120),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R Z1516 u94 94),Z5248,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2326 109),Z6824,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3451,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z747 u16 16) u47 47),(R (R Z4696 u56 56) u120 120),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R u23 Z1574 23),Z5258,(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u45 Z2331 45),Z6863,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z174,Z3718,Z174,Z174⟩,⟨(R u28 Z1004 28),Z4857,(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨(R u43 Z1801 43),Z5431,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2588 49),(R (R Z7257 u30 30) u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u23 Z317 23),Z4084,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R u23 Z1155 23),Z4990,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z1979,Z5657,Z1979,Z1979⟩,⟨(R (R Z2838 u87 87) u120 120),(R (R Z7395 u16 16) u80 80),(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨Z489,Z4440,Z489,Z489⟩,⟨Z1342,(R Z5126 u78 78),Z1342,Z1342⟩,⟨Z2155,(R (R Z5792 u56 56) u120 120),Z2155,Z2155⟩,⟨Z3153,Z7799,Z3153,Z3153⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3498,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4746,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1591,(R (R Z5303 u56 56) u120 120),Z1591,Z1591⟩,⟨Z2435,(R (R Z6929 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨Z190,Z3767,Z190,Z190⟩,⟨(R Z1036 u92 92),Z4897,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1853,(R (R Z5477 u56 56) u120 120),Z1853,Z1853⟩,⟨Z2664,(R (R (R (R Z7311 u16 16) u30 30) u80 80) u94 94),Z2664,Z2664⟩⟩,⟨⟨Z354,(R Z4152 u78 78),Z354,Z354⟩,⟨(R u23 Z1173 23),(R (R Z5017 u56 56) u120 120),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨Z1996,Z5685,Z1996,Z1996⟩,⟨(R u60 Z2960 60),(R (R Z7458 u30 30) u94 94),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4497 u56 56) u120 120),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1399,(R (R (R Z5153 u56 56) u78 78) u120 120),Z1399,Z1399⟩,⟨(R u43 Z2212 43),(R (R Z5839 u56 56) u120 120),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3615,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z930,Z4768,Z930,Z930⟩,⟨(R Z1624 u87 87),Z5355,(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u113 Z2511 113),(R (R Z7005 u30 30) u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3866,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1095,Z4921,Z1095,Z1095⟩,⟨Z1885,Z5597,Z1885,Z1885⟩,⟨(R u113 Z2725 113),(R (R Z7337 u16 16) u80 80),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z382,(R (R Z4238 u56 56) u120 120),Z382,Z382⟩,⟨(R (R Z1252 u87 87) u120 120),Z5049,(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨(R Z2044 u111 111),Z5715,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2999,Z7574,Z2999,Z2999⟩⟩,⟨⟨(R u28 Z579 28),Z4566,(R u28 Z579 28),(R u28 Z579 28)⟩,⟨(R u60 (R u28 Z1423 28) 60),Z5197,(R u60 (R u28 Z1423 28) 60),(R u60 (R u28 Z1423 28) 60)⟩,⟨(R u43 Z2244 43),Z6719,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩⟩,⟨⟨⟨Z139,Z3672,Z139,Z139⟩,⟨(R Z988 u87 87),Z4808,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1754,Z5388,Z1754,Z1754⟩,⟨(R u49 Z2532 49),(R (R Z7086 u30 30) u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z289,(R Z3980 u78 78),Z289,Z289⟩,⟨Z1131,Z4950,Z1131,Z1131⟩,⟨Z1950,(R (R Z5621 u56 56) u120 120),Z1950,Z1950⟩,⟨(R Z2783 u120 120),(R (R Z7371 u16 16) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4300 u56 56) u120 120),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1302,(R Z5080 u78 78),Z1302,Z1302⟩,⟨(R Z2073 u56 56),Z5753,(R Z2073 u56 56),(R Z2073 u56 56)⟩,⟨(R u45 Z3113 45),(R (R Z7658 u30 30) u94 94),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u45 Z634 45),Z4624,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1490 u30 30),Z5221,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 Z2299 45),Z6781,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3456,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z761,(R (R Z4716 u56 56) u120 120),Z761,Z761⟩,⟨Z1578,Z5266,Z1578,Z1578⟩,⟨(R u45 Z2335 45),Z6905,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z178,Z3735,Z178,Z178⟩,⟨Z1008,(R (R Z4864 u56 56) u120 120),Z1008,Z1008⟩,⟨(R u107 Z1819 107),Z5438,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2605 113),Z7285,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z331,Z4104,Z331,Z331⟩,⟨(R u23 Z1160 23),Z4997,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1983,Z5662,Z1983,Z1983⟩,⟨(R u113 Z2921 113),Z7406,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z501,(R (R Z4453 u56 56) u120 120),Z501,Z501⟩,⟨(R (R Z1355 u92 92) u94 94),(R Z5132 u78 78),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R Z2178 u41 41),Z5805,(R Z2178 u41 41),(R Z2178 u41 41)⟩,(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3540,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z904,(R Z4751 u78 78),Z904,Z904⟩,⟨Z1602,(R (R Z5309 u56 56) u120 120),Z1602,Z1602⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R Z6937 u30 30) u94 94),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩⟩,⟨⟨(R u1 Z195 1),Z3799,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1041 u92 92),(R Z4904 u78 78),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1861,(R (R Z5495 u56 56) u120 120),Z1861,Z1861⟩,⟨(R (R Z2679 u120 120) u124 124),(R (R Z7316 u16 16) u80 80),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z360,(R Z4172 u78 78),Z360,Z360⟩,⟨(R u23 Z1204 23),Z5028,(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨(R Z2020 u47 47),(R (R Z5694 u56 56) u120 120),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨Z2979,(R (R Z7503 u30 30) u94 94),Z2979,Z2979⟩⟩,⟨⟨(R u107 Z542 107),Z4508,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1407 u92 92),(R Z5163 u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2223 43),(R (R Z5849 u56 56) u120 120),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R Z3237 u47 47)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3620,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z934,Z4783,Z934,Z934⟩,⟨(R u128 Z1660 128),(R (R Z5359 u56 56) u120 120),(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u113 Z2515 113),(R (R Z7044 u30 30) u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z249,Z3875,Z249,Z249⟩,⟨Z1101,Z4926,Z1101,Z1101⟩,⟨Z1889,Z5603,Z1889,Z1889⟩,⟨Z2754,(R (R (R (R Z7344 u16 16) u30 30) u80 80) u94 94),Z2754,Z2754⟩⟩,⟨⟨Z389,Z4248,Z389,Z389⟩,⟨Z1275,Z5056,Z1275,Z1275⟩,⟨Z2049,Z5730,Z2049,Z2049⟩,⟨(R u107 Z3037 107),(R (R Z7599 u30 30) u94 94),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R Z4573 u56 56) u120 120),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u28 Z1427 28),Z5201,(R u28 Z1427 28),(R u28 Z1427 28)⟩,⟨(R u60 (R u43 Z2248 43) 60),(R (R Z6755 u30 30) u94 94),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,(R u128 (R (R Z3315 u120 120) u124 124) 128)⟩⟩,⟨⟨⟨Z152,Z3683,Z152,Z152⟩,⟨Z992,Z4828,Z992,Z992⟩,⟨Z1770,Z5398,Z1770,Z1770⟩,⟨(R u113 Z2552 113),(R (R Z7137 u30 30) u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z296,Z4008,Z296,Z296⟩,⟨Z1140,Z4955,Z1140,Z1140⟩,⟨Z1959,Z5630,Z1959,Z1959⟩,⟨Z2787,(R (R Z7375 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z446 65),Z4328,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1307,(R Z5087 u78 78),Z1307,Z1307⟩,⟨Z2080,Z5763,Z2080,Z2080⟩,⟨(R u45 Z3121 45),(R (R Z7703 u30 30) u94 94),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u109 Z663 109),Z4644,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1506,Z5238,Z1506,Z1506⟩,⟨(R u45 Z2310 45),Z6794,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3392⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3463,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z773 u80 80) u111 111),(R Z4733 u78 78),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u23 Z1583 23),Z5275,(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u45 Z2339 45),(R (R Z6919 u16 16) u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z182,Z3758,Z182,Z182⟩,⟨Z1018,(R (R Z4879 u56 56) u120 120),Z1018,Z1018⟩,⟨Z1833,Z5449,Z1833,Z1833⟩,⟨(R u113 Z2617 113),(R (R (R (R Z7298 u16 16) u30 30) u80 80) u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z344,(R (R Z4108 u56 56) u120 120),Z344,Z344⟩,⟨(R u23 Z1164 23),Z5004,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z1988,Z5667,Z1988,Z1988⟩,⟨(R u113 Z2937 113),(R (R Z7425 u30 30) u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z508 u78 78),Z4464,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1360,(R Z5137 u78 78),Z1360,Z1360⟩,⟨Z2197,(R (R Z5812 u56 56) u120 120),Z2197,Z2197⟩,(R u128 Z3185 128)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3572,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z908,(R Z4756 u78 78),Z908,Z908⟩,⟨Z1610,Z5341,Z1610,Z1610⟩,⟨(R u49 Z2496 49),(R (R Z6962 u30 30) u94 94),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3817,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1076,(R Z4910 u78 78),Z1076,Z1076⟩,⟨Z1869,(R (R Z5504 u56 56) u120 120),Z1869,Z1869⟩,⟨(R u49 Z2700 49),(R (R (R (R Z7323 u16 16) u30 30) u80 80) u94 94),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z369,(R Z4188 u78 78),Z369,Z369⟩,⟨Z1215,Z5035,Z1215,Z1215⟩,⟨Z2028,Z5700,Z2028,Z2028⟩,⟨Z2991,(R (R Z7513 u30 30) u94 94),Z2991,Z2991⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4538 u56 56) u120 120),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1411 u92 92),(R (R (R Z5179 u56 56) u78 78) u120 120),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2229 107),(R (R Z5858 u56 56) u120 120),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u128 Z3242 128)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3639,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z970,(R (R Z4795 u56 56) u120 120),Z970,Z970⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5364,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2519 113),(R (R Z7056 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z263,Z3880,Z263,Z263⟩,⟨Z1108,(R (R Z4933 u56 56) u120 120),Z1108,Z1108⟩,⟨(R u109 Z1918 109),Z5608,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2769,(R (R (R (R Z7362 u16 16) u30 30) u80 80) u94 94),Z2769,Z2769⟩⟩,⟨⟨Z398,Z4280,Z398,Z398⟩,⟨Z1283,(R Z5062 u78 78),Z1283,Z1283⟩,⟨Z2054,Z5741,Z2054,Z2054⟩,⟨(R u107 Z3045 107),(R (R Z7603 u30 30) u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z4584,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R u60 (R u28 Z1432 28) 60),Z5206,(R u60 (R u28 Z1432 28) 60),(R u60 (R u28 Z1432 28) 60)⟩,⟨(R u60 (R u43 Z2252 43) 60),(R (R Z6767 u16 16) u80 80),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,Z3323⟩⟩,⟨⟨⟨Z162,Z3694,Z162,Z162⟩,⟨Z996,Z4837,Z996,Z996⟩,⟨Z1775,(R (R Z5404 u56 56) u120 120),Z1775,Z1775⟩,⟨(R u113 Z2556 113),Z7149,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z300,Z4044,Z300,Z300⟩,⟨(R Z1145 u94 94),Z4965,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1967,(R (R Z5643 u56 56) u120 120),Z1967,Z1967⟩,⟨(R u23 Z2806 23),(R (R Z7381 u16 16) u80 80),(R u23 Z2806 23),(R u23 Z2806 23)⟩⟩,⟨⟨Z466,(R (R Z4354 u56 56) u120 120),Z466,Z466⟩,⟨Z1315,(R (R (R Z5098 u56 56) u78 78) u120 120),Z1315,Z1315⟩,⟨Z2088,Z5774,Z2088,Z2088⟩,⟨(R u109 Z3137 109),(R (R Z7772 u30 30) u94 94),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4676,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R Z1513 u94 94),Z5245,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2316 109),Z6801,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3488,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4738,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u23 Z1587 23),Z5298,(R u23 Z1587 23),(R u23 Z1587 23)⟩,⟨(R u109 Z2360 109),(R (R Z6925 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z186,Z3762,Z186,Z186⟩,⟨Z1025,(R (R Z4890 u56 56) u120 120),Z1025,Z1025⟩,⟨Z1843,(R (R Z5460 u56 56) u120 120),Z1843,Z1843⟩,⟨(R u60 Z2637 60),(R (R Z7303 u16 16) u80 80),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨(R Z350 u87 87),(R Z4140 u78 78),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u23 Z1168 23),Z5010,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z1992,Z5674,Z1992,Z1992⟩,⟨(R u60 Z2949 60),(R (R Z7453 u30 30) u94 94),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u43 Z516 43),Z4480,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u28 Z1365 28),(R (R (R Z5144 u56 56) u78 78) u120 120),(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨(R Z2203 u105 105),(R (R Z5828 u56 56) u120 120),(R Z2203 u105 105),(R Z2203 u105 105)⟩,(R u128 Z3196 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3595,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z923,(R Z4763 u78 78),Z923,Z923⟩,⟨(R Z1619 u87 87),Z5350,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u113 Z2507 113),(R (R Z7001 u30 30) u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3858,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1090 u87 87),(R Z4916 u78 78),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1876,Z5588,Z1876,Z1876⟩,⟨(R u113 Z2714 113),(R (R Z7328 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z377 u16 16),Z4208,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1244,(R (R Z5043 u56 56) u120 120),Z1244,Z1244⟩,⟨Z2035,Z5707,Z2035,Z2035⟩,⟨(R Z2995 u124 124),Z7544,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u107 Z558 107),Z4550,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u60 (R u28 Z1417 28) 60),(R (R (R Z5189 u56 56) u78 78) u120 120),(R u60 (R u28 Z1417 28) 60),(R u60 (R u28 Z1417 28) 60)⟩,⟨(R u107 Z2240 107),(R (R Z5865 u56 56) u120 120),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u128 Z3293 128)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3654,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z983 u87 87),Z4801,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1742,Z5372,Z1742,Z1742⟩,⟨(R u49 Z2527 49),(R (R Z7063 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z277,Z3884,Z277,Z277⟩,⟨Z1124,Z4940,Z1124,Z1124⟩,⟨(R u109 Z1931 109),(R (R Z5613 u56 56) u120 120),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2779,(R (R (R (R Z7366 u16 16) u30 30) u80 80) u94 94),Z2779,Z2779⟩⟩,⟨⟨(R Z403 u80 80),Z4296,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1292,(R Z5075 u78 78),Z1292,Z1292⟩,⟨Z2062,Z5746,Z2062,Z2062⟩,⟨(R u60 (R u28 Z3067 28) 60),(R (R Z7654 u30 30) u94 94),(R u60 (R u28 Z3067 28) 60),(R u60 (R u28 Z3067 28) 60)⟩⟩,⟨⟨(R u45 Z625 45),Z4600,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1477,Z5211,Z1477,Z1477⟩,⟨(R u107 Z2273 107),(R (R Z6774 u16 16) u80 80),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3327⟩⟩,⟨⟨⟨Z166,Z3712,Z166,Z166⟩,⟨(R u28 Z1000 28),Z4847,(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨Z1781,Z5411,Z1781,Z1781⟩,⟨Z2575,(R (R Z7193 u30 30) u94 94),Z2575,Z2575⟩⟩,⟨⟨(R u23 Z308 23),Z4060,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u23 Z1150 23),Z4983,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1972,(R (R Z5649 u56 56) u120 120),Z1972,Z1972⟩,⟨(R Z2834 u120 120),(R (R Z7389 u16 16) u80 80),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z477,Z4368,Z477,Z477⟩,⟨(R u28 Z1322 28),(R Z5117 u78 78),(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R Z2098 u120 120),Z5781,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R u109 Z3145 109),(R (R Z7785 u30 30) u94 94),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z696 u30 30),(R (R Z4680 u56 56) u120 120),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R Z1517 u94 94),Z5252,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2327 109),(R (R Z6848 u30 30) u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3452,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z748 u16 16) u47 47),Z4704,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1575,Z5262,Z1575,Z1575⟩,⟨(R u45 Z2332 45),Z6872,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z175,Z3719,Z175,Z175⟩,⟨Z1005,Z4858,Z1005,Z1005⟩,⟨(R u43 Z1802 43),Z5432,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2602 113),(R (R Z7259 u30 30) u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u23 Z320 23),Z4088,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u23 Z1157 23),Z4991,(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z1980,Z5658,Z1980,Z1980⟩,⟨(R Z2839 u87 87),Z7399,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z495,Z4448,Z495,Z495⟩,⟨Z1343,(R Z5127 u78 78),Z1343,Z1343⟩,⟨Z2175,(R (R Z5798 u56 56) u120 120),Z2175,Z2175⟩,⟨Z3158,Z7818,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3505,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4747 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u23 Z1592 23),Z5305,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R (R Z2457 u16 16) u47 47),(R (R Z6930 u16 16) u80 80),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩⟩,⟨⟨Z191,Z3773,Z191,Z191⟩,⟨(R Z1037 u92 92),(R (R Z4899 u56 56) u120 120),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1856,(R (R Z5484 u56 56) u120 120),Z1856,Z1856⟩,⟨Z2670,(R (R Z7312 u16 16) u80 80),Z2670,Z2670⟩⟩,⟨⟨Z356,(R Z4160 u78 78),Z356,Z356⟩,⟨Z1201,Z5020,Z1201,Z1201⟩,⟨Z1999,(R (R Z5689 u56 56) u120 120),Z1999,Z1999⟩,⟨(R u60 Z2962 60),(R (R Z7459 u30 30) u94 94),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4498 u56 56) u120 120),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1400,(R Z5156 u78 78),Z1400,Z1400⟩,⟨(R u43 Z2213 43),Z5842,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3617,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z931,Z4771,Z931,Z931⟩,⟨Z1625,Z5356,Z1625,Z1625⟩,⟨(R u113 Z2512 113),(R (R Z7006 u30 30) u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3868,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1096,Z4922,Z1096,Z1096⟩,⟨Z1886,Z5599,Z1886,Z1886⟩,⟨(R u113 Z2726 113),(R (R Z7338 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z383,(R (R Z4239 u56 56) u120 120),Z383,Z383⟩,⟨Z1254,Z5050,Z1254,Z1254⟩,⟨(R Z2046 u111 111),(R (R Z5721 u56 56) u120 120),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u60 (R u43 Z3005 43) 60),(R (R Z7579 u30 30) u94 94),(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨(R Z587 u16 16),Z4568,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u28 Z1424 28),Z5198,(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨(R u60 (R u43 Z2245 43) 60),(R (R Z6722 u30 30) u94 94),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,(R u128 (R (R Z3312 u120 120) u124 124) 128)⟩⟩,⟨⟨⟨Z141,Z3675,Z141,Z141⟩,⟨Z989,(R (R Z4809 u56 56) u120 120),Z989,Z989⟩,⟨Z1755,(R (R Z5393 u56 56) u120 120),Z1755,Z1755⟩,⟨(R u113 Z2549 113),(R (R Z7098 u30 30) u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z292,Z3988,Z292,Z292⟩,⟨Z1133,Z4951,Z1133,Z1133⟩,⟨Z1953,Z5623,Z1953,Z1953⟩,⟨(R Z2784 u120 120),(R (R Z7372 u16 16) u80 80),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4306,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1304,(R Z5083 u78 78),Z1304,Z1304⟩,⟨Z2076,Z5755,Z2076,Z2076⟩,⟨(R u45 Z3115 45),(R (R Z7697 u30 30) u94 94),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u109 Z657 109),Z4628,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1491 u30 30),Z5235,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u45 Z2300 45),(R (R Z6784 u30 30) u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3458,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z764,(R (R Z4718 u56 56) u120 120),Z764,Z764⟩,⟨(R u23 Z1580 23),Z5267,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u45 Z2336 45),(R (R Z6908 u30 30) u94 94),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z179,Z3739,Z179,Z179⟩,⟨(R u28 Z1009 28),Z4871,(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨(R u107 Z1827 107),(R (R Z5439 u56 56) u120 120),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2613 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z333,(R (R Z4105 u56 56) u120 120),Z333,Z333⟩,⟨(R u23 Z1161 23),(R (R Z4998 u56 56) u120 120),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z1984,Z5663,Z1984,Z1984⟩,⟨(R u113 Z2924 113),Z7411,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z505,(R (R Z4454 u56 56) u120 120),Z505,Z505⟩,⟨(R (R Z1356 u92 92) u94 94),(R Z5133 u78 78),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨Z2193,Z5806,Z2193,Z2193⟩,(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3553,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z905,(R Z4752 u78 78),Z905,Z905⟩,⟨Z1604,Z5312,Z1604,Z1604⟩,⟨(R u128 Z2475 128),Z6942,(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨(R u1 Z200 1),Z3810,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1042,(R Z4905 u78 78),Z1042,Z1042⟩,⟨Z1862,Z5498,Z1862,Z1862⟩,⟨(R (R Z2680 u120 120) u124 124),(R (R Z7317 u16 16) u80 80),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z363,(R (R (R Z4174 u56 56) u78 78) u120 120),Z363,Z363⟩,⟨(R u23 Z1206 23),Z5031,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R Z2021 u47 47),Z5696,(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨Z2982,Z7504,Z2982,Z2982⟩⟩,⟨⟨(R u107 Z545 107),Z4512,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1408 u92 92),(R Z5166 u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2224 43),(R (R Z5853 u56 56) u120 120),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u128 Z3238 128)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3632,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z936,Z4787,Z936,Z936⟩,⟨(R (R (R Z1672 u80 80) u92 92) u94 94),Z5361,(R (R (R Z1672 u80 80) u92 92) u94 94),(R (R (R Z1672 u80 80) u92 92) u94 94)⟩,⟨(R u113 Z2516 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z258,Z3876,Z258,Z258⟩,⟨Z1102,Z4927,Z1102,Z1102⟩,⟨Z1890,(R (R Z5604 u56 56) u120 120),Z1890,Z1890⟩,⟨(R Z2757 u56 56),(R (R Z7345 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z391,Z4250,Z391,Z391⟩,⟨Z1276,(R Z5057 u78 78),Z1276,Z1276⟩,⟨Z2050,(R (R Z5734 u56 56) u120 120),Z2050,Z2050⟩,⟨(R u107 Z3041 107),(R (R Z7600 u30 30) u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4574 u56 56) u120 120),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u60 (R u28 Z1428 28) 60),Z5202,(R u60 (R u28 Z1428 28) 60),(R u60 (R u28 Z1428 28) 60)⟩,⟨(R u43 Z2249 43),(R (R Z6764 u16 16) u80 80),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u128 (R (R Z3316 u120 120) u124 124) 128)⟩⟩,⟨⟨⟨Z158,Z3684,Z158,Z158⟩,⟨Z993,Z4833,Z993,Z993⟩,⟨Z1771,(R (R Z5399 u56 56) u120 120),Z1771,Z1771⟩,⟨(R u113 Z2553 113),(R (R Z7139 u30 30) u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z297 u78 78),Z4012,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1142 u94 94),Z4958,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1962,(R (R Z5634 u56 56) u120 120),Z1962,Z1962⟩,⟨Z2801,(R (R Z7377 u16 16) u80 80),Z2801,Z2801⟩⟩,⟨⟨(R u65 Z449 65),Z4340,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u28 Z1309 28),(R Z5089 u78 78),(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨Z2082,(R (R Z5764 u56 56) u120 120),Z2082,Z2082⟩,⟨(R u45 Z3124 45),Z7710,(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨(R u109 Z664 109),Z4648,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1507,Z5241,Z1507,Z1507⟩,⟨(R u45 Z2311 45),Z6795,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3393⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3464,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z774 u80 80) u111 111),Z4734,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1584,(R (R Z5281 u56 56) u120 120),Z1584,Z1584⟩,⟨(R u109 Z2356 109),(R (R Z6920 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z183,Z3759,Z183,Z183⟩,⟨Z1019,Z4881,Z1019,Z1019⟩,⟨Z1837,(R (R Z5450 u56 56) u120 120),Z1837,Z1837⟩,⟨Z2626,(R (R Z7299 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨(R Z347 u87 87),Z4116,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u23 Z1165 23),Z5006,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z1989,(R (R Z5668 u56 56) u120 120),Z1989,Z1989⟩,⟨(R Z2942 u105 105),Z7429,(R Z2942 u105 105),(R Z2942 u105 105)⟩⟩,⟨⟨(R Z510 u78 78),Z4468,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u28 Z1361 28),(R Z5140 u78 78),(R u28 Z1361 28),(R u28 Z1361 28)⟩,⟨Z2200,(R (R Z5813 u56 56) u120 120),Z2200,Z2200⟩,(R u128 Z3186 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3585,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z920,(R Z4757 u78 78),Z920,Z920⟩,⟨Z1611,Z5342,Z1611,Z1611⟩,⟨(R u49 Z2499 49),Z6967,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3823,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1077,(R Z4911 u78 78),Z1077,Z1077⟩,⟨Z1870,(R (R Z5505 u56 56) u120 120),Z1870,Z1870⟩,⟨(R u113 Z2708 113),(R (R Z7324 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z372,Z4202,Z372,Z372⟩,⟨Z1238,(R (R Z5038 u56 56) u120 120),Z1238,Z1238⟩,⟨Z2029,Z5701,Z2029,Z2029⟩,⟨Z2992,(R (R Z7531 u30 30) u94 94),Z2992,Z2992⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4539 u56 56) u120 120),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1412,(R (R (R Z5183 u56 56) u78 78) u120 120),Z1412,Z1412⟩,⟨(R u107 Z2230 107),(R (R Z5859 u56 56) u120 120),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u128 Z3244 128)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3641,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z971,Z4797,Z971,Z971⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5368,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2521 113),(R (R (R (R Z7059 u16 16) u30 30) u80 80) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z267,Z3881,Z267,Z267⟩,⟨Z1111,Z4935,Z1111,Z1111⟩,⟨(R u109 Z1924 109),Z5609,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2770,(R (R (R (R Z7363 u16 16) u30 30) u80 80) u94 94),Z2770,Z2770⟩⟩,⟨⟨(R Z400 u80 80),Z4292,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1284,(R Z5068 u78 78),Z1284,Z1284⟩,⟨Z2056,Z5742,Z2056,Z2056⟩,⟨(R Z3047 u124 124),(R (R Z7634 u30 30) u94 94),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z4588,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R u60 (R u28 Z1433 28) 60),Z5207,(R u60 (R u28 Z1433 28) 60),(R u60 (R u28 Z1433 28) 60)⟩,⟨(R u107 Z2269 107),(R (R (R (R Z6770 u16 16) u30 30) u80 80) u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3324⟩⟩,⟨⟨⟨Z163,Z3707,Z163,Z163⟩,⟨(R u28 Z997 28),Z4839,(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1778,Z5406,Z1778,Z1778⟩,⟨(R u113 Z2557 113),(R (R (R (R Z7179 u16 16) u30 30) u80 80) u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z302,Z4048,Z302,Z302⟩,⟨(R Z1146 u94 94),Z4979,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1968,Z5645,Z1968,Z1968⟩,⟨(R u23 Z2807 23),(R (R Z7383 u16 16) u80 80),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨Z471,(R (R Z4355 u56 56) u120 120),Z471,Z471⟩,⟨Z1316,(R Z5101 u78 78),Z1316,Z1316⟩,⟨Z2090,(R (R Z5775 u56 56) u120 120),Z2090,Z2090⟩,⟨(R u109 Z3139 109),(R (R Z7773 u30 30) u94 94),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4677 u56 56) u120 120),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1514 u94 94),Z5246,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2317 109),Z6812,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3491,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4739,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1588,(R (R Z5299 u56 56) u120 120),Z1588,Z1588⟩,⟨(R u109 Z2361 109),(R (R Z6926 u16 16) u80 80),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z187,Z3763,Z187,Z187⟩,⟨Z1027,Z4892,Z1027,Z1027⟩,⟨Z1847,Z5463,Z1847,Z1847⟩,⟨(R u60 Z2643 60),(R (R Z7304 u16 16) u80 80),(R u60 Z2643 60),(R u60 Z2643 60)⟩⟩,⟨⟨(R Z351 u87 87),(R Z4142 u78 78),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u23 Z1169 23),Z5011,(R u23 Z1169 23),(R u23 Z1169 23)⟩,⟨Z1993,(R (R Z5676 u56 56) u120 120),Z1993,Z1993⟩,⟨(R u60 Z2957 60),(R (R Z7455 u30 30) u94 94),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u43 Z519 43),Z4484,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1386,(R Z5146 u78 78),Z1386,Z1386⟩,⟨(R Z2204 u105 105),(R (R Z5833 u56 56) u120 120),(R Z2204 u105 105),(R Z2204 u105 105)⟩,(R u128 Z3198 128)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3596,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z924,(R (R (R Z4764 u56 56) u78 78) u120 120),Z924,Z924⟩,⟨(R Z1620 u87 87),Z5351,(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u113 Z2508 113),(R (R Z7002 u30 30) u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3859,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1091 u87 87),(R (R (R Z4917 u56 56) u78 78) u120 120),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1879,Z5593,Z1879,Z1879⟩,⟨(R u113 Z2718 113),(R (R Z7329 u16 16) u80 80),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z378 u16 16),Z4224,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R (R Z1249 u87 87) u120 120),Z5045,(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨Z2038,Z5711,Z2038,Z2038⟩,⟨(R Z2996 u124 124),Z7553,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z559,Z4552,Z559,Z559⟩,⟨(R u60 (R u28 Z1420 28) 60),(R Z5192 u78 78),(R u60 (R u28 Z1420 28) 60),(R u60 (R u28 Z1420 28) 60)⟩,⟨(R (R u107 (R Z2241 u105 105) 107) u111 111),Z5868,(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R u107 (R Z2241 u105 105) 107) u111 111)⟩,(R u128 Z3294 128)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3656,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z984 u87 87),Z4802,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1745,(R (R Z5378 u56 56) u120 120),Z1745,Z1745⟩,⟨(R u49 Z2528 49),(R (R Z7065 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z283,Z3885,Z283,Z283⟩,⟨Z1125,Z4941,Z1125,Z1125⟩,⟨Z1939,Z5615,Z1939,Z1939⟩,⟨Z2780,(R (R (R (R Z7367 u16 16) u30 30) u80 80) u94 94),Z2780,Z2780⟩⟩,⟨⟨(R Z404 u80 80),(R (R Z4297 u56 56) u120 120),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1293,(R Z5076 u78 78),Z1293,Z1293⟩,⟨Z2064,(R (R Z5748 u56 56) u120 120),Z2064,Z2064⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z7655 u30 30) u94 94),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u45 Z627 45),(R (R Z4608 u56 56) u120 120),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R Z1487 u30 30),Z5216,(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u107 Z2275 107),(R (R Z6775 u16 16) u80 80),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3328⟩⟩,⟨⟨⟨Z167,Z3713,Z167,Z167⟩,⟨Z1001,Z4848,Z1001,Z1001⟩,⟨Z1782,(R (R Z5413 u56 56) u120 120),Z1782,Z1782⟩,⟨(R u49 Z2576 49),(R (R Z7218 u30 30) u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z309,Z4073,Z309,Z309⟩,⟨(R u23 Z1151 23),Z4986,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1973,Z5652,Z1973,Z1973⟩,⟨(R (R Z2835 u87 87) u120 120),(R (R Z7390 u16 16) u80 80),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨Z478,Z4424,Z478,Z478⟩,⟨(R u28 Z1323 28),(R Z5122 u78 78),(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R Z2099 u120 120),Z5782,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u109 Z3147 109),(R (R Z7787 u30 30) u94 94),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4688,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1518,Z5253,Z1518,Z1518⟩,⟨(R (R u109 (R Z2328 u105 105) 109) u111 111),(R (R Z6850 u30 30) u94 94),(R (R u109 (R Z2328 u105 105) 109) u111 111),(R (R u109 (R Z2328 u105 105) 109) u111 111)⟩,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3454,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z749 u16 16) u47 47),Z4708,(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨Z1576,Z5263,Z1576,Z1576⟩,⟨(R u45 Z2333 45),(R (R Z6885 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z176,Z3722,Z176,Z176⟩,⟨(R u28 Z1006 28),Z4859,(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨(R u107 Z1815 107),Z5435,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2603 113),(R (R Z7263 u30 30) u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z328,Z4092,Z328,Z328⟩,⟨(R u23 Z1158 23),Z4992,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z1981,(R (R Z5659 u56 56) u120 120),Z1981,Z1981⟩,⟨(R u49 Z2902 49),(R (R Z7402 u30 30) u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z499,Z4450,Z499,Z499⟩,⟨Z1353,(R Z5128 u78 78),Z1353,Z1353⟩,⟨(R Z2176 u41 41),Z5802,(R Z2176 u41 41),(R Z2176 u41 41)⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3510,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4749,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1599,Z5306,Z1599,Z1599⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),Z6933,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩⟩,⟨⟨Z192,Z3793,Z192,Z192⟩,⟨(R Z1039 u92 92),(R (R Z4900 u56 56) u120 120),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1858,Z5487,Z1858,Z1858⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z7314 u16 16) u80 80),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z357,(R Z4166 u78 78),Z357,Z357⟩,⟨(R u23 Z1202 23),Z5023,(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨(R Z2017 u47 47),Z5691,(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨Z2965,(R (R Z7492 u30 30) u94 94),Z2965,Z2965⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4499 u56 56) u120 120),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1403,(R Z5160 u78 78),Z1403,Z1403⟩,⟨(R u43 Z2214 43),(R (R Z5843 u56 56) u120 120),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3618,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z932,Z4772,Z932,Z932⟩,⟨(R u28 Z1630 28),Z5357,(R u28 Z1630 28),(R u28 Z1630 28)⟩,⟨(R u113 Z2513 113),(R (R Z7007 u30 30) u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z244,Z3873,Z244,Z244⟩,⟨Z1098,Z4924,Z1098,Z1098⟩,⟨Z1887,Z5600,Z1887,Z1887⟩,⟨Z2731,(R (R Z7340 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z385,(R (R Z4240 u56 56) u120 120),Z385,Z385⟩,⟨Z1255,(R (R Z5052 u56 56) u120 120),Z1255,Z1255⟩,⟨(R Z2047 u111 111),Z5727,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u60 (R u43 Z3009 43) 60),(R (R Z7597 u30 30) u94 94),(R u60 (R u43 Z3009 43) 60),(R u60 (R u43 Z3009 43) 60)⟩⟩,⟨⟨Z593,Z4570,Z593,Z593⟩,⟨(R u28 Z1425 28),Z5199,(R u28 Z1425 28),(R u28 Z1425 28)⟩,⟨(R u43 Z2246 43),Z6725,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u128 (R Z3313 u124 124) 128)⟩⟩,⟨⟨⟨Z146,Z3680,Z146,Z146⟩,⟨Z990,Z4812,Z990,Z990⟩,⟨Z1756,Z5395,Z1756,Z1756⟩,⟨(R u113 Z2550 113),(R (R Z7109 u30 30) u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z294 u78 78),Z4000,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1134,Z4953,Z1134,Z1134⟩,⟨Z1955,Z5626,Z1955,Z1955⟩,⟨Z2785,(R (R Z7373 u16 16) u80 80),Z2785,Z2785⟩⟩,⟨⟨(R u65 Z437 65),Z4308,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1305,(R (R (R Z5084 u56 56) u78 78) u120 120),Z1305,Z1305⟩,⟨Z2077,Z5756,Z2077,Z2077⟩,⟨(R u45 Z3117 45),(R (R Z7701 u30 30) u94 94),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u109 Z659 109),Z4632,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1492,Z5236,Z1492,Z1492⟩,⟨(R u45 Z2301 45),Z6788,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3460,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z767,(R (R Z4720 u56 56) u120 120),Z767,Z767⟩,⟨(R u23 Z1581 23),Z5271,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u45 Z2337 45),Z6911,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z180,Z3741,Z180,Z180⟩,⟨Z1012,(R (R Z4872 u56 56) u120 120),Z1012,Z1012⟩,⟨(R u107 Z1828 107),Z5442,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2614 113),(R (R Z7294 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z335,(R (R Z4106 u56 56) u120 120),Z335,Z335⟩,⟨(R u23 Z1162 23),Z5000,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z1985,Z5664,Z1985,Z1985⟩,⟨(R u113 Z2928 113),(R (R Z7414 u30 30) u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4455 u56 56) u120 120),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1357 u92 92),(R (R (R Z5134 u56 56) u78 78) u120 120),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2194,(R (R Z5807 u56 56) u120 120),Z2194,Z2194⟩,(R Z3183 u30 30)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3559,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z906,(R Z4753 u78 78),Z906,Z906⟩,⟨Z1605,(R (R Z5323 u56 56) u120 120),Z1605,Z1605⟩,⟨(R u128 Z2478 128),Z6953,(R u128 Z2478 128),(R u128 Z2478 128)⟩⟩,⟨⟨(R u1 Z205 1),Z3813,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u23 Z1044 23),(R Z4906 u78 78),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1863,(R (R Z5499 u56 56) u120 120),Z1863,Z1863⟩,⟨(R u49 Z2688 49),(R (R Z7320 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z365,(R (R (R Z4176 u56 56) u78 78) u120 120),Z365,Z365⟩,⟨(R u23 Z1207 23),(R (R Z5032 u56 56) u120 120),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨(R Z2022 u47 47),Z5697,(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨Z2989,Z7506,Z2989,Z2989⟩⟩,⟨⟨(R u107 Z547 107),Z4536,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1409 u92 92),(R (R (R Z5168 u56 56) u78 78) u120 120),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R (R u43 (R Z2225 u41 41) 43) u47 47),Z5855,(R (R u43 (R Z2225 u41 41) 43) u47 47),(R (R u43 (R Z2225 u41 41) 43) u47 47)⟩,(R u128 Z3239 128)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3633,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u23 Z941 23),Z4788,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5362,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2517 113),(R (R Z7054 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z261,Z3878,Z261,Z261⟩,⟨Z1105,Z4928,Z1105,Z1105⟩,⟨(R u45 Z1892 45),Z5606,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2759,(R (R Z7347 u16 16) u80 80),Z2759,Z2759⟩⟩,⟨⟨Z392,Z4252,Z392,Z392⟩,⟨Z1278,(R Z5058 u78 78),Z1278,Z1278⟩,⟨Z2051,Z5736,Z2051,Z2051⟩,⟨(R u107 Z3042 107),(R (R Z7601 u30 30) u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (R Z4575 u56 56) u120 120),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R u60 (R u28 Z1429 28) 60),Z5203,(R u60 (R u28 Z1429 28) 60),(R u60 (R u28 Z1429 28) 60)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R (R Z6765 u16 16) u80 80),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3317⟩⟩,⟨⟨⟨Z159,Z3688,Z159,Z159⟩,⟨(R u28 Z994 28),(R (R Z4834 u56 56) u120 120),(R u28 Z994 28),(R u28 Z994 28)⟩,⟨Z1772,Z5401,Z1772,Z1772⟩,⟨(R u113 Z2554 113),(R (R Z7142 u30 30) u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4034 u56 56) u120 120),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1143 u94 94),Z4961,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1964,Z5638,Z1964,Z1964⟩,⟨(R u23 Z2803 23),(R (R Z7378 u16 16) u80 80),(R u23 Z2803 23),(R u23 Z2803 23)⟩⟩,⟨⟨(R Z455 u105 105),Z4352,(R Z455 u105 105),(R Z455 u105 105)⟩,⟨(R u28 Z1310 28),(R Z5091 u78 78),(R u28 Z1310 28),(R u28 Z1310 28)⟩,⟨Z2084,Z5768,Z2084,Z2084⟩,⟨(R u45 Z3125 45),(R (R Z7770 u30 30) u94 94),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨(R Z665 u78 78),(R (R Z4660 u56 56) u120 120),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1509,Z5242,Z1509,Z1509⟩,⟨(R (R u45 (R Z2312 u41 41) 45) u47 47),(R (R Z6797 u30 30) u94 94),(R (R u45 (R Z2312 u41 41) 45) u47 47),(R (R u45 (R Z2312 u41 41) 45) u47 47)⟩,Z3395⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3465,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z775 u80 80) u111 111),Z4735,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1585,(R (R Z5288 u56 56) u120 120),Z1585,Z1585⟩,⟨(R u109 Z2357 109),(R (R (R (R Z6923 u16 16) u30 30) u80 80) u94 94),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z184,Z3760,Z184,Z184⟩,⟨Z1021,(R (R Z4885 u56 56) u120 120),Z1021,Z1021⟩,⟨Z1840,Z5453,Z1840,Z1840⟩,⟨Z2628,(R (R Z7301 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z348,(R Z4124 u78 78),Z348,Z348⟩,⟨(R u23 Z1166 23),Z5007,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z1990,Z5670,Z1990,Z1990⟩,⟨Z2946,Z7430,Z2946,Z2946⟩⟩,⟨⟨(R Z511 u78 78),Z4470,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u28 Z1362 28),(R Z5142 u78 78),(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨Z2201,(R (R Z5819 u56 56) u120 120),Z2201,Z2201⟩,Z3189⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3589,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z921,(R Z4758 u78 78),Z921,Z921⟩,⟨Z1614,Z5347,Z1614,Z1614⟩,⟨(R u49 Z2505 49),(R (R Z6973 u30 30) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3830,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1088,(R Z4913 u78 78),Z1088,Z1088⟩,⟨Z1873,Z5508,Z1873,Z1873⟩,⟨(R u113 Z2712 113),(R (R Z7325 u16 16) u80 80),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z374 u16 16),Z4204,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1239,Z5041,Z1239,Z1239⟩,⟨Z2032,(R (R Z5703 u56 56) u120 120),Z2032,Z2032⟩,⟨(R Z2993 u124 124),(R (R Z7534 u30 30) u94 94),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4540 u56 56) u120 120),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u28 Z1414 28),(R Z5186 u78 78),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u107 Z2238 107),Z5862,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3652,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z972,Z4798,Z972,Z972⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5369 u56 56) u120 120),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2523 49),(R (R Z7060 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z270,Z3882,Z270,Z270⟩,⟨Z1114,Z4936,Z1114,Z1114⟩,⟨(R u109 Z1925 109),Z5611,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2777,(R (R (R (R Z7364 u16 16) u30 30) u80 80) u94 94),Z2777,Z2777⟩⟩,⟨⟨(R Z401 u80 80),Z4293,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1286,(R (R (R Z5069 u56 56) u78 78) u120 120),Z1286,Z1286⟩,⟨Z2058,(R (R Z5743 u56 56) u120 120),Z2058,Z2058⟩,⟨(R u60 (R u28 Z3056 28) 60),(R (R Z7652 u30 30) u94 94),(R u60 (R u28 Z3056 28) 60),(R u60 (R u28 Z3056 28) 60)⟩⟩,⟨⟨Z618,Z4592,Z618,Z618⟩,⟨(R u28 Z1434 28),Z5209,(R u28 Z1434 28),(R u28 Z1434 28)⟩,⟨(R u107 Z2270 107),(R (R Z6771 u16 16) u80 80),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3325⟩⟩,⟨⟨⟨Z164,Z3708,Z164,Z164⟩,⟨(R u28 Z998 28),Z4844,(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1779,(R (R Z5408 u56 56) u120 120),Z1779,Z1779⟩,⟨(R u113 Z2558 113),(R (R Z7184 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u23 Z303 23),(R Z4052 u78 78),(R u23 Z303 23),(R u23 Z303 23)⟩,⟨(R Z1147 u94 94),Z4980,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1969,Z5646,Z1969,Z1969⟩,⟨Z2827,(R (R Z7384 u16 16) u80 80),Z2827,Z2827⟩⟩,⟨⟨Z472,(R (R Z4356 u56 56) u120 120),Z472,Z472⟩,⟨Z1317,(R Z5115 u78 78),Z1317,Z1317⟩,⟨Z2093,Z5777,Z2093,Z2093⟩,⟨(R u109 Z3141 109),(R (R Z7774 u30 30) u94 94),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z4678 u56 56) u120 120),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R Z1515 u94 94),Z5247,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2325 109),(R (R Z6820 u30 30) u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3495,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4740,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u23 Z1589 23),Z5301,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u109 Z2363 109),(R (R Z6927 u16 16) u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z188,Z3764,Z188,Z188⟩,⟨Z1028,(R (R Z4894 u56 56) u120 120),Z1028,Z1028⟩,⟨Z1849,(R (R Z5469 u56 56) u120 120),Z1849,Z1849⟩,⟨(R u60 Z2648 60),(R (R Z7307 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R Z352 u87 87),(R Z4144 u78 78),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u23 Z1170 23),Z5015,(R u23 Z1170 23),(R u23 Z1170 23)⟩,⟨Z1994,Z5678,Z1994,Z1994⟩,⟨(R u60 Z2958 60),(R (R Z7456 u30 30) u94 94),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u43 Z521 43),Z4492,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1397,(R Z5147 u78 78),Z1397,Z1397⟩,⟨(R Z2205 u105 105),(R (R Z5834 u56 56) u120 120),(R Z2205 u105 105),(R Z2205 u105 105)⟩,(R Z3209 u94 94)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3613,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z926,(R Z4766 u78 78),Z926,Z926⟩,⟨(R Z1622 u87 87),Z5352,(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u113 Z2509 113),(R (R Z7003 u30 30) u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3860,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1093,(R Z4919 u78 78),Z1093,Z1093⟩,⟨Z1882,(R (R Z5594 u56 56) u120 120),Z1882,Z1882⟩,⟨(R u113 Z2719 113),(R (R (R (R Z7334 u16 16) u30 30) u80 80) u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z379 u16 16),Z4236,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R (R Z1250 u87 87) u120 120),Z5046,(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨Z2041,Z5712,Z2041,Z2041⟩,⟨Z2997,(R (R Z7569 u30 30) u94 94),Z2997,Z2997⟩⟩,⟨⟨Z565,Z4556,Z565,Z565⟩,⟨(R u28 Z1421 28),Z5195,(R u28 Z1421 28),(R u28 Z1421 28)⟩,⟨Z2242,(R (R Z5871 u56 56) u120 120),Z2242,Z2242⟩,(R u128 Z3300 128)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3670,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z985 u87 87),Z4804,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1746,Z5385,Z1746,Z1746⟩,⟨(R u49 Z2529 49),(R (R Z7066 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z285,Z3886,Z285,Z285⟩,⟨Z1127,Z4947,Z1127,Z1127⟩,⟨Z1943,Z5616,Z1943,Z1943⟩,⟨(R Z2781 u120 120),(R (R (R (R Z7368 u16 16) u30 30) u80 80) u94 94),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R Z405 u80 80),(R (R Z4298 u56 56) u120 120),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1296,(R Z5077 u78 78),Z1296,Z1296⟩,⟨Z2067,(R (R Z5749 u56 56) u120 120),Z2067,Z2067⟩,⟨Z3105,(R (R Z7656 u30 30) u94 94),Z3105,Z3105⟩⟩,⟨⟨(R u45 Z628 45),Z4616,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R Z1488 u30 30),Z5217,(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u107 Z2277 107),(R (R Z6776 u16 16) u80 80),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3339⟩⟩,⟨⟨⟨Z172,Z3715,Z172,Z172⟩,⟨Z1002,Z4854,Z1002,Z1002⟩,⟨Z1784,(R (R Z5414 u56 56) u120 120),Z1784,Z1784⟩,⟨(R u49 Z2578 49),(R (R Z7229 u30 30) u94 94),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u23 Z310 23),Z4075,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u23 Z1152 23),(R (R Z4987 u56 56) u120 120),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1975,Z5653,Z1975,Z1975⟩,⟨(R (R Z2836 u87 87) u120 120),(R (R Z7392 u16 16) u80 80),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨Z483,Z4426,Z483,Z483⟩,⟨Z1327,(R (R (R Z5123 u56 56) u78 78) u120 120),Z1327,Z1327⟩,⟨(R Z2100 u120 120),(R (R Z5784 u56 56) u120 120),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u109 Z3150 109),(R (R Z7789 u30 30) u94 94),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z724,Z4692,Z724,Z724⟩,⟨Z1572,(R (R Z5254 u56 56) u120 120),Z1572,Z1572⟩,⟨Z2329,(R (R Z6851 u30 30) u94 94),Z2329,Z2329⟩,Z3434⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p44278 ok44278)
