import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s34389 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506485) (lf 8781496937186935144468) (lf 57349)) (node (lf 106113677861009) (lf 7527136352371890192400) (lf 8781713126461723738162) (lf 106113677861009)) (node (lf 140200686117023) (lf 954873077803057196) (lf 140200686117023) (lf 140200686117023)) (node (lf 15101305037) (lf 5460866824533992112136) (lf 15101305037) (lf 15101305037))) (node (node (lf 110512261111943) (lf 3178857) (lf 1098981673909780540) (lf 110512261111943)) (node (lf 128104447402121) (lf 8264961083723387158552) (lf 128104447402121) (lf 128104447402121)) (node (lf 99135754527527676485861384) (lf 9371846814931498893376) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16577798375) (lf 8560136001704948105224) (lf 16577798375) (lf 16577798375))) (node (node (lf 26939175854093) (lf 107212987891742) (lf 8781496945983028166692) (lf 26939175854093)) (node (lf 1071961176328683662) (lf 105557411708956) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 8781650092566125265038) (lf 122604942196748) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 893009) (lf 7010528436916257636364) (lf 893009) (lf 893009))) (node (node (lf 2080563207) (lf 123156242038880) (lf 7674692304856976687146) (lf 2080563207)) (node (lf 1107989974220161190) (lf 8265096195010743402526) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1777875) (lf 950352991003951142) (lf 1777875) (lf 1777875)) (node (lf 1040481) (lf 7231970431693979353102) (lf 1040481) (lf 1040481)))) (node (node (node (lf 7158066364012550996100) (lf 3408193) (lf 882795697656070180) (lf 7158066364012550996100)) (node (lf 1466531) (lf 954842293893496848) (lf 1062977062656868408) (lf 1466531)) (node (lf 106115624304800) (lf 900819985864540214) (lf 106115624304800) (lf 106115624304800)) (node (lf 123709622460577) (lf 6936642379230459625480) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 5033271307) (lf 3187075) (lf 6494001601647080685604) (lf 5033271307)) (node (lf 26941055131685) (lf 9371846792941266337816) (lf 26941055131685) (lf 26941055131685)) (node (lf 99740291179273090748661770) (lf 7600977402648716738632) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 128108541542568) (lf 9002650696090946486284) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 114908697059469) (lf 10939727916) (lf 6567806593440074252326) (lf 114908697059469)) (node (lf 105564995911824) (lf 1144024264971190300) (lf 105564995911824) (lf 105564995911824)) (node (lf 6510223433) (lf 1004392886789505044) (lf 6510223433) (lf 6510223433)) (node (lf 134706416615636) (lf 9002803818478277361676) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 10330573028832560988180) (lf 684626316250775568) (lf 801737494453698608) (lf 10330573028832560988180)) (node (lf 8120705081) (lf 8264961092519480180776) (lf 8120705081) (lf 8120705081)) (node (lf 6510288981) (lf 1098994318964588586) (lf 6510288981) (lf 6510288981)) (node (lf 3227913) (lf 1062937482922655764) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074117765) (lf 3375437) (lf 846770199171924010) (lf 11074117765)) (node (lf 15503532199) (lf 83570937004056) (lf 8781695117560772362300) (lf 15503532199)) (node (lf 112713432342661) (lf 8265096208204882935862) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990891) (lf 6936714436824497684488) (lf 1990891) (lf 1990891))) (node (node (lf 15944059559941) (lf 89619862323216) (lf 9002776810074652622884) (lf 15944059559941)) (node (lf 33538124849165) (lf 864777994168942620) (lf 33538124849165) (lf 33538124849165)) (node (lf 100344827939109294114947084) (lf 8265096221399022469198) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15772246187) (lf 792721504743063564) (lf 15772246187) (lf 15772246187))) (node (node (lf 114910844690577) (lf 113262784528442) (lf 7231970444888118886438) (lf 114910844690577)) (node (lf 7852236851) (lf 756691601769955358) (lf 7852236851) (lf 7852236851)) (node (lf 1008921229322190992) (lf 116010289201200) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2056315) (lf 7674692288364302270476) (lf 2056315) (lf 2056315))) (node (node (lf 2080612379) (lf 711647909854298128) (lf 8707709976285125509168) (lf 2080612379)) (node (lf 94905178124558541550665770) (lf 8265060171711282511912) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 778333) (lf 950362887414054962) (lf 778333) (lf 778333)) (node (lf 3424537) (lf 765693304271880212) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13356032135) (lf 3539285) (lf 936846589766008882) (lf 13356032135)) (node (lf 57727112241161) (lf 9371702677753190219800) (lf 57727112241161) (lf 57727112241161)) (node (lf 15503843527) (lf 1008918473160097850) (lf 15503843527) (lf 15503843527)) (node (lf 15906709733) (lf 8560054936911655288840) (lf 15906709733) (lf 15906709733))) (node (node (lf 17043571204103) (lf 105564055535644) (lf 8707664933691781955620) (lf 17043571204103)) (node (lf 16040468623) (lf 100059182366748) (lf 16040468623) (lf 16040468623)) (node (lf 8117504253868195217548) (lf 1004406080123928584) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 140203773452495) (lf 7010501415318493364236) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 46731190542357) (lf 1008913531800387648) (lf 8707655929791062081578) (lf 46731190542357)) (node (lf 11363716799950966112276) (lf 8264961087021922041886) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 134704470204565) (lf 1004399484933111844) (lf 134704470204565) (lf 134704470204565)) (node (lf 137455329837244) (lf 8781713105571002810380) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 10551960982613777399822) (lf 79172890624016) (lf 855781789896474674) (lf 10551960982613777399822)) (node (lf 1564735) (lf 1008906378532012076) (lf 1564735) (lf 1564735)) (node (lf 2056415) (lf 1004417078730031164) (lf 2056415) (lf 2056415)) (node (lf 3227941) (lf 8560090972305744085012) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204357) (lf 3424567) (lf 8560172037099036901396) (lf 1204357)) (node (lf 864779649745617040) (lf 9371810759746200797200) (lf 936852081955274808) (lf 864779649745617040)) (node (lf 17114325151) (lf 112158239719468) (lf 17114325151) (lf 17114325151)) (node (lf 1810637) (lf 6493884492663606050824) (lf 1810637) (lf 1810637))) (node (node (lf 92919001391241) (lf 3342701) (lf 1062957274937262148) (lf 92919001391241)) (node (lf 128104984289417) (lf 918817891968040984) (lf 128104984289417) (lf 128104984289417)) (node (lf 114912455598217) (lf 918839885153534016) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577781927) (lf 8707745983091911983112) (lf 16577781927) (lf 16577781927))) (node (node (lf 44533509398543) (lf 1008898686447255592) (lf 7674728330355460833316) (lf 44533509398543)) (node (lf 35737416605713) (lf 8053538844) (lf 35737416605713) (lf 35737416605713)) (node (lf 5436465229) (lf 1004407179904008204) (lf 5436465229) (lf 5436465229)) (node (lf 663601) (lf 8707628891700623392780) (lf 663601) (lf 663601))) (node (node (lf 10268893319) (lf 139646433427523) (lf 9002857878166480322602) (lf 10268893319)) (node (lf 9076653868811560468630) (lf 9371954882630858309662) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777815) (lf 1004399485335765034) (lf 1777815) (lf 1777815)) (node (lf 8120967233) (lf 8781496933888400261134) (lf 8120967233) (lf 8120967233)))) (node (node (node (lf 2483101701) (lf 3178821) (lf 1071946882005975076) (lf 2483101701)) (node (lf 88255274378863047984037892) (lf 1143993478646005776) (lf 8560145037491505184828) (lf 88255274378863047984037892)) (node (lf 565315) (lf 100063611666486) (lf 565315) (lf 565315)) (node (lf 1013431976714698912) (lf 765699906710355976) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 11476770955) (lf 3383707) (lf 7674593222366639472676) (lf 11476770955)) (node (lf 33538124898341) (lf 7822347312344609701912) (lf 33538124898341) (lf 33538124898341)) (node (lf 15772278987) (lf 8265069196502723313736) (lf 15772278987) (lf 15772278987)) (node (lf 1925227) (lf 6493920523659648335884) (lf 1925227) (lf 1925227))) (node (node (lf 97317584773263) (lf 864791194952532022) (lf 792724797640802342) (lf 97317584773263)) (node (lf 63225878470707) (lf 112158239719452) (lf 63225878470707) (lf 63225878470707)) (node (lf 114912858317001) (lf 1004399483859370004) (lf 114912858317001) (lf 114912858317001)) (node (lf 8523800631) (lf 7674647252368028483596) (lf 8523800631) (lf 8523800631))) (node (node (lf 88520954929301) (lf 79167790219280) (lf 8707664940288851722288) (lf 88520954929301)) (node (lf 35737953443865) (lf 92367030272040) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510288969) (lf 116010288349232) (lf 6510288969) (lf 6510288969)) (node (lf 3195149) (lf 6493992585651732906004) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221798021) (lf 3490125) (lf 1062942981286101034) (lf 13221798021)) (node (lf 127005875298439) (lf 6715326495137909162008) (lf 9003056047545201262654) (lf 127005875298439)) (node (lf 125908377247941) (lf 9371954895824997842998) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990819) (lf 8560027915313891016712) (lf 1990819) (lf 1990819))) (node (node (lf 42334217805837) (lf 819744752580083736) (lf 7010555471708161441828) (lf 42334217805837)) (node (lf 90671650296583557193433100) (lf 1008893184392282140) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 112713566560397) (lf 1144027563506466894) (lf 112713566560397) (lf 112713566560397)) (node (lf 13429720636300764741676) (lf 855771899526365196) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 7674638256168252850312) (lf 10939727930) (lf 8781496947082539794470) (lf 7674638256168252850312)) (node (lf 4094107685) (lf 7379454321087469649950) (lf 4094107685) (lf 4094107685)) (node (lf 1745107) (lf 116011631378500) (lf 1745107) (lf 1745107)) (node (lf 2056427) (lf 9002857861673805905932) (lf 2056427) (lf 2056427))) (node (node (lf 10671579275) (lf 711647914015047696) (lf 9002866888664269963312) (lf 10671579275)) (node (lf 1548349) (lf 927833890268758056) (lf 1548349) (lf 1548349)) (node (lf 680011) (lf 1062972119552196658) (lf 680011) (lf 680011)) (node (lf 3375389) (lf 9002776801278559600660) (lf 3375389) (lf 3375389)))) (node (node (node (lf 22541666230281) (lf 3359067) (lf 103364830920760) (lf 22541666230281)) (node (lf 31338833158153) (lf 918817891967926296) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729259987013) (lf 113257751363642) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443613413) (lf 7231916385199915925512) (lf 16443613413) (lf 16443613413))) (node (node (lf 113809185431691) (lf 10939727900) (lf 855774093315080228) (lf 113809185431691)) (node (lf 12819193999) (lf 112155286667292) (lf 12819193999) (lf 12819193999)) (node (lf 1695823) (lf 1004380791624548364) (lf 1695823) (lf 1695823)) (node (lf 7449976937) (lf 8707601870102859120652) (lf 7449976937) (lf 7449976937))) (node (node (lf 117108257235091) (lf 1144021520621748288) (lf 7010564482205951082538) (lf 117108257235091)) (node (lf 31339772796967) (lf 1008893184392511518) (lf 31339772796967) (lf 31339772796967)) (node (lf 9002984002601856041108) (lf 122606552809508) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2089087) (lf 792721504877281294) (lf 2089087) (lf 2089087))) (node (node (lf 105014166282395) (lf 7527091316375616405520) (lf 1098976173398360114) (lf 105014166282395)) (node (lf 35738356211743) (lf 116553870164012) (lf 35738356211743) (lf 35738356211743)) (node (lf 2056395) (lf 1062965523287736382) (lf 2056395) (lf 2056395)) (node (lf 3309863) (lf 846758097833099284) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204359) (lf 3391803) (lf 9003083046053221351444) (lf 1204359)) (node (lf 1008911880453030032) (lf 900799098364952592) (lf 1098981670956531768) (lf 1008911880453030032)) (node (lf 4362575929) (lf 1144027563506122796) (lf 4362575929) (lf 4362575929)) (node (lf 778271) (lf 8559919828922833928200) (lf 778271) (lf 778271))) (node (node (lf 6198790635083801870468) (lf 3252619) (lf 1062963872007028816) (lf 6198790635083801870468)) (node (lf 1044928033423917192) (lf 1143997876692008984) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128107668906121) (lf 927847084408291392) (lf 128107668906121) (lf 128107668906121)) (node (lf 8121032777) (lf 8707908112678497615880) (lf 8121032777) (lf 8121032777))) (node (node (lf 44533509398537) (lf 10939220012) (lf 8707800041680603316260) (lf 44533509398537)) (node (lf 4362477609) (lf 1008911876090232860) (lf 4362477609) (lf 4362477609)) (node (lf 6510223439) (lf 1062965519932293132) (lf 6510223439) (lf 6510223439)) (node (lf 16577880243) (lf 792710503989641228) (lf 16577880243) (lf 16577880243))) (node (node (lf 10671546503) (lf 6198790635077291409424) (lf 8560172049193664806954) (lf 10671546503)) (node (lf 8120639543) (lf 864783491727196200) (lf 8120639543) (lf 8120639543)) (node (lf 1827015) (lf 122606955462698) (lf 1827015) (lf 1827015)) (node (lf 3293443) (lf 738678309751390228) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630618117) (lf 3227975) (lf 91270202982438) (lf 4630618117)) (node (lf 1026913085091496068) (lf 819738698689249304) (lf 8560172059089269456956) (lf 1026913085091496068)) (node (lf 1630403) (lf 8265006136212335362102) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 1044923083607834632) (lf 1925349) (lf 1925349))) (node (node (lf 13624270987) (lf 3539327) (lf 765702100364902436) (lf 13624270987)) (node (lf 59927477723179) (lf 9371900836136794882072) (lf 59927477723179) (lf 59927477723179)) (node (lf 42336231399437) (lf 1008916275747618888) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040960235) (lf 7010429357724455305228) (lf 16040960235) (lf 16040960235))) (node (node (lf 97316510998665) (lf 1008906383028650038) (lf 6936777503711955402790) (lf 97316510998665)) (node (lf 1089971177395601554) (lf 113257751363612) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 114912858284177) (lf 1044951121959649300) (lf 114912858284177) (lf 114912858284177)) (node (lf 17114783927) (lf 846753699786588172) (lf 17114783927) (lf 17114783927))) (node (node (lf 119307817394313) (lf 900799095143366672) (lf 855780690384846896) (lf 119307817394313)) (node (lf 94300641436780481776779288) (lf 7600923341861002149928) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 5973286937) (lf 950363986791481392) (lf 5973286937) (lf 5973286937)) (node (lf 3293455) (lf 7010501419716539875348) (lf 3293455) (lf 3293455)))) (node (node (node (lf 4764803079) (lf 3440975) (lf 855780696961564720) (lf 4764803079)) (node (lf 31338833174565) (lf 711652312061558808) (lf 8707800059272789360708) (lf 31338833174565)) (node (lf 8412670170696942895236) (lf 927847081589604410) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315726437) (lf 747672308692598792) (lf 7315726437) (lf 7315726437))) (node (node (lf 79174300680324) (lf 878307490654584856) (lf 8707655926492527198244) (lf 79174300680324)) (node (lf 12819243179) (lf 819747494782369820) (lf 12819243179) (lf 12819243179)) (node (lf 130306960662733) (lf 1144037459111116896) (lf 130306960662733) (lf 130306960662733)) (node (lf 1957999) (lf 1071944681640542220) (lf 1957999) (lf 1957999))) (node (node (lf 10134659219) (lf 900825489529700416) (lf 9003056034351061729318) (lf 10134659219)) (node (lf 7852204069) (lf 86865311268894) (lf 7852204069) (lf 7852204069)) (node (lf 1744981) (lf 129756533358700) (lf 1744981) (lf 1744981)) (node (lf 16846332093) (lf 8560172032700990390284) (lf 16846332093) (lf 16846332093))) (node (node (lf 10478164980977407000588) (lf 756683906128085008) (lf 8560226095687728234544) (lf 10478164980977407000588)) (node (lf 4094124077) (lf 9371954888128416448552) (lf 4094124077) (lf 4094124077)) (node (lf 104576584825608356753915930) (lf 116011630624824) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3490077) (lf 7010555462912068419604) (lf 3490077) (lf 3490077)))) (node (node (node (lf 79791760533807327459983364) (lf 3375457) (lf 127554087092280) (lf 79791760533807327459983364)) (node (lf 57728186064937) (lf 83570937135128) (lf 57728186064937) (lf 57728186064937)) (node (lf 44535120437257) (lf 123153356161082) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547813) (lf 7010564463514253410312) (lf 16443547813) (lf 16443547813))) (node (node (lf 13892722831) (lf 86864371671070) (lf 1062939679261130788) (lf 13892722831)) (node (lf 16040583335) (lf 8053424156) (lf 16040583335) (lf 16040583335)) (node (lf 100948774286038799349235726) (lf 950349690724188172) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 909417) (lf 747674507715854348) (lf 909417) (lf 909417))) (node (node (lf 116558434312338) (lf 112163273244748) (lf 9002812842170206535722) (lf 116558434312338)) (node (lf 93694038668630720082395158) (lf 7822284265248361283614) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 974937) (lf 1004407181514620964) (lf 974937) (lf 974937)) (node (lf 1148555360443678942) (lf 6936741461720796839950) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 8191210140627843072142) (lf 9371765723749927010320) (lf 9002857882564526833714) (lf 8191210140627843072142)) (node (lf 69823216705567) (lf 900825483422728236) (lf 69823216705567) (lf 69823216705567)) (node (lf 1810525) (lf 1062965523690389572) (lf 1810525) (lf 1810525)) (node (lf 3260715) (lf 1062930883168108564) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1335435) (lf 3211583) (lf 801730904363253796) (lf 1335435)) (node (lf 417827) (lf 9371864802941729341456) (lf 1098982770468175928) (lf 417827)) (node (lf 106115691421857) (lf 123153356161068) (lf 106115691421857) (lf 106115691421857)) (node (lf 1826975) (lf 6936615357632695353352) (lf 1826975) (lf 1826975))) (node (node (lf 7379454317793767399556) (lf 3449251) (lf 1099005863165591656) (lf 7379454317793767399556)) (node (lf 10994736873683535806474) (lf 9371810764144247308312) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8560262138234951729288) (lf 9371900858127027437632) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 108807751456828358694338600) (lf 6272532573176966791180) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 10035389090457605734408) (lf 109962102112300) (lf 9003056033251550101540) (lf 10035389090457605734408)) (node (lf 12953460905) (lf 927851479636181020) (lf 12953460905) (lf 12953460905)) (node (lf 44535388905489) (lf 950362884998135822) (lf 44535388905489) (lf 44535388905489)) (node (lf 66528306159701) (lf 7674638245168773726220) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1253401) (lf 7084234350616960499728) (lf 8707908131370195288106) (lf 1253401)) (node (lf 66524279136297) (lf 92367030157352) (lf 66524279136297) (lf 66524279136297)) (node (lf 1630359) (lf 1004417077522071594) (lf 1630359) (lf 1630359)) (node (lf 3514795) (lf 87970862792724) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10000343173) (lf 3457353) (lf 1062940782262845478) (lf 10000343173)) (node (lf 10847144904496058220550) (lf 918817891967795224) (lf 8707800054874742849596) (lf 10847144904496058220550)) (node (lf 97926681079912863791333380) (lf 8265060179407863906358) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925351) (lf 6272631650169745866760) (lf 1925351) (lf 1925351))) (node (node (lf 1155085) (lf 878301992559493136) (lf 7674611236765148987428) (lf 1155085)) (node (lf 59926672416805) (lf 756691601501437980) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928551661581) (lf 9371900864724097204300) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846282987) (lf 9002677717688710758412) (lf 16846282987) (lf 16846282987))) (node (node (lf 114910844559501) (lf 1144014371850010678) (lf 1044926379994841126) (lf 114910844559501)) (node (lf 3825623061) (lf 1144030862041055260) (lf 3825623061) (lf 3825623061)) (node (lf 123709085556881) (lf 122606553661476) (lf 123709085556881) (lf 123709085556881)) (node (lf 8121131065) (lf 1071933684510556172) (lf 8121131065) (lf 8121131065))) (node (node (lf 972861642219094152) (lf 1143993478645252112) (lf 1098975073886732336) (lf 972861642219094152)) (node (lf 34638576115755) (lf 9371810772940340330536) (lf 34638576115755) (lf 34638576115755)) (node (lf 14564368537) (lf 1098994319367241776) (lf 14564368537) (lf 14564368537)) (node (lf 3457297) (lf 9002749779680795328532) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208302727) (lf 3391829) (lf 1098975076840013872) (lf 11208302727)) (node (lf 26940786663433) (lf 7084306412609045069848) (lf 9003074085033454960744) (lf 26940786663433)) (node (lf 98531217785703672605851654) (lf 954873077803057210) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693637) (lf 6494019600652427411464) (lf 7315693637) (lf 7315693637))) (node (node (lf 112159649513604) (lf 10939105308) (lf 6936777502612443775012) (lf 112159649513604)) (node (lf 11879637135) (lf 918826688060915740) (lf 11879637135) (lf 11879637135)) (node (lf 121509793800333) (lf 950352988990685192) (lf 121509793800333) (lf 121509793800333)) (node (lf 13503584176538450182222) (lf 6493992581253686394892) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 12013756563) (lf 927848738507571264) (lf 7010555475006696325162) (lf 12013756563)) (node (lf 7852236821) (lf 86869472018462) (lf 7852236821) (lf 7852236821)) (node (lf 102762974726248130400632852) (lf 1004393987374891044) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443482301) (lf 8781587004781436207116) (lf 16443482301) (lf 16443482301))) (node (node (lf 10478164998020038557708) (lf 9371702673355143708688) (lf 9003056039848619868208) (lf 10478164998020038557708)) (node (lf 4362575901) (lf 900819985864507436) (lf 4362575901) (lf 4362575901)) (node (lf 2056413) (lf 129757338239032) (lf 2056413) (lf 2056413)) (node (lf 3440927) (lf 801722101290909716) (lf 3440927) (lf 3440927)))) (node (node (node (lf 79791760605869320014209028) (lf 3514795) (lf 936852087324147772) (lf 79791760605869320014209028)) (node (lf 92919941079177) (lf 7379517368183718068248) (lf 92919941079177) (lf 92919941079177)) (node (lf 99135164195684672269221896) (lf 7600959383852160712768) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7047274535) (lf 1044909887320424456) (lf 7047274535) (lf 7047274535))) (node (node (lf 13892837519) (lf 89620801339422) (lf 7231970443788607258660) (lf 13892837519)) (node (lf 1071961176731369638) (lf 954863182198259740) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 131405532717199) (lf 1004399483322499084) (lf 131405532717199) (lf 131405532717199)) (node (lf 7449747505) (lf 6494019602851450667020) (lf 7449747505) (lf 7449747505))) (node (node (lf 1237015) (lf 113262784872526) (lf 1062942977796014122) (lf 1237015)) (node (lf 105015642841255) (lf 7822338308443889827870) (lf 105015642841255) (lf 105015642841255)) (node (lf 974919) (lf 1071972720797663268) (lf 974919) (lf 974919)) (node (lf 9408965512754617893054) (lf 846754799298215950) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 123705863954585) (lf 1008885487811117072) (lf 8560226096787239862322) (lf 123705863954585)) (node (lf 106115691372703) (lf 1008911876090232876) (lf 106115691372703) (lf 106115691372703)) (node (lf 6241820749) (lf 1062977069569114216) (lf 6241820749) (lf 6241820749)) (node (lf 3522861) (lf 7231970434992514236436) (lf 3522861) (lf 3522861)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3522869) (lf 9002857866071852417044) (lf 77978150488493595035746308)) (node (lf 123705863905425) (lf 7822284257551779889168) (lf 9003074055346641010738) (lf 123705863905425)) (node (lf 12819292319) (lf 109959216431148) (lf 12819292319) (lf 12819292319)) (node (lf 1843421) (lf 720652915320127496) (lf 1843421) (lf 1843421))) (node (node (lf 84122371432581) (lf 3211625) (lf 1062953976402378814) (lf 84122371432581)) (node (lf 97318121808009) (lf 819738703118647320) (lf 97318121808009) (lf 97318121808009)) (node (lf 128107132035271) (lf 7600977398250670227520) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257863) (lf 8707709954294892953608) (lf 15638257863) (lf 15638257863))) (node (node (lf 44531361898509) (lf 1144021518340046878) (lf 9002857874867945439268) (lf 44531361898509)) (node (lf 1450033) (lf 112155286781980) (lf 1450033) (lf 1450033)) (node (lf 8781650092016033906830) (lf 950362884863918092) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 892977) (lf 7231889365801174908940) (lf 892977) (lf 892977))) (node (node (lf 3691241495) (lf 123158389522528) (lf 8560136020396645777450) (lf 3691241495)) (node (lf 1107989974220161174) (lf 954849990474891294) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1827033) (lf 1004399485067329574) (lf 1827033) (lf 1827033)) (node (lf 1040449) (lf 7674692289463813898254) (lf 1040449) (lf 1040449)))) (node (node (node (lf 1089541) (lf 3440961) (lf 936838893184614436) (lf 1089541)) (node (lf 1351717) (lf 9371900831738748370960) (lf 1071986461069115448) (lf 1351717)) (node (lf 869299194305052832) (lf 918834384642457654) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1013431976714764496) (lf 7674512142180183867400) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 2885804043) (lf 3219847) (lf 6567788577942053109796) (lf 2885804043)) (node (lf 33538393350187) (lf 8265060162915189489688) (lf 33538393350187) (lf 33538393350187)) (node (lf 13893214411) (lf 8265060189303468556360) (lf 13893214411) (lf 13893214411)) (node (lf 1049465172316979368) (lf 720657313635139596) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 88520417992841) (lf 13087211564) (lf 765703199876530214) (lf 88520417992841)) (node (lf 1466419) (lf 927853678659469340) (lf 1466419) (lf 1466419)) (node (lf 53331750363153) (lf 950350790772703252) (lf 53331750363153) (lf 53331750363153)) (node (lf 2023543) (lf 801717703244398604) (lf 2023543) (lf 2023543))) (node (node (lf 84628054252196339615170568) (lf 9371630615761105649680) (lf 6936777509209513541680) (lf 84628054252196339615170568)) (node (lf 3825541145) (lf 819747499211669544) (lf 3825541145) (lf 3825541145)) (node (lf 5973385289) (lf 1099000916034355242) (lf 5973385289) (lf 5973385289)) (node (lf 3293449) (lf 1071944682177413140) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221601413) (lf 3391821) (lf 882798996190953514) (lf 13221601413)) (node (lf 100616656707719) (lf 1143997876691763224) (lf 9003056046445689634876) (lf 100616656707719)) (node (lf 125908377215173) (lf 954863184614424630) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925315) (lf 7010501413119470108680) (lf 1925315) (lf 1925315))) (node (node (lf 24740957921293) (lf 107212048367632) (lf 6567833613938326896676) (lf 24740957921293)) (node (lf 59927477723173) (lf 900806791724777500) (lf 59927477723173) (lf 59927477723173)) (node (lf 100344827939109294114897932) (lf 954876378753957966) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9224444023324234301610) (lf 801728703997820940) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 6493974569610265067656) (lf 116561319460922) (lf 7674692302657953431590) (lf 6493974569610265067656)) (node (lf 3422855189) (lf 6715371534432717832222) (lf 3422855189) (lf 3422855189)) (node (lf 1008921229322158224) (lf 122607358967856) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8523833403) (lf 8560136003903971360780) (lf 8523833403) (lf 8523833403))) (node (node (lf 3959660571) (lf 7084261372214724771856) (lf 8781496952580097933360) (lf 3959660571)) (node (lf 94905178124558541550665754) (lf 918826691014000680) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 761931) (lf 950367285460631602) (lf 761931) (lf 761931)) (node (lf 3473689) (lf 6936741465019331723284) (lf 3473689) (lf 3473689)))) (node (node (node (lf 7305658333200028598407) (lf 3359063) (lf 1044932980823097394) (lf 7305658333200028598407)) (node (lf 31339370061861) (lf 819738698689380376) (lf 31339370061861) (lf 31339370061861)) (node (lf 13893165191) (lf 112158239719482) (lf 13893165191) (lf 13893165191)) (node (lf 16443580645) (lf 8707628889501600137224) (lf 16443580645) (lf 16443580645))) (node (node (lf 43432789811215) (lf 107215269134364) (lf 8781451909986754379812) (lf 43432789811215)) (node (lf 12819194023) (lf 3892674588) (lf 12819194023) (lf 12819194023)) (node (lf 8707854109071898132620) (lf 1044909887320645640) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17114718439) (lf 7231862344203410636812) (lf 17114718439) (lf 17114718439))) (node (node (lf 5704458261) (lf 105564055994432) (lf 9002803834970951778346) (lf 5704458261)) (node (lf 11363716799950965997588) (lf 819742001653530654) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 9003002018649834406084) (lf 950357388916310052) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 137454792966332) (lf 9003074034455920082956) (lf 137454792966332) (lf 137454792966332))) (node (node (lf 10551960982613777367054) (lf 1143993478645383184) (lf 936846584397103154) (lf 10551960982613777367054)) (node (lf 35738356244535) (lf 100063611633708) (lf 35738356244535) (lf 35738356244535)) (node (lf 1728715) (lf 1044951124644003900) (lf 1728715) (lf 1728715)) (node (lf 3162407) (lf 8707664924895688933396) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335429) (lf 3506487) (lf 9003056024455457079316) (lf 1335429)) (node (lf 1008894837821472912) (lf 7527172381168909221904) (lf 1044938474622779448) (lf 1008894837821472912)) (node (lf 1581121) (lf 1144026463994478636) (lf 1581121) (lf 1581121)) (node (lf 794719) (lf 6936606350433440595976) (lf 794719) (lf 794719))) (node (node (lf 110511187435657) (lf 3285391) (lf 1071964474192019524) (lf 110511187435657)) (node (lf 792726454291169416) (lf 954846689523875864) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 128106595131529) (lf 9371864829330008408128) (lf 128106595131529) (lf 128106595131529)) (node (lf 15503777959) (lf 8560226073697495678984) (lf 15503777959) (lf 15503777959))) (node (node (lf 26939175837705) (lf 1144006675268616232) (lf 8560172045895129923620) (lf 26939175837705)) (node (lf 4362477613) (lf 139646432919580) (lf 4362477613) (lf 4362477613)) (node (lf 44535523155985) (lf 950367282910494732) (lf 44535523155985) (lf 44535523155985)) (node (lf 1990771) (lf 8781415867995595816972) (lf 1990771) (lf 1990771))) (node (node (lf 12282175639) (lf 139651063988344) (lf 8560145027595900534826) (lf 12282175639)) (node (lf 4362543159) (lf 1144001175227400222) (lf 4362543159) (lf 4362543159)) (node (lf 1728711) (lf 950357389318963242) (lf 1728711) (lf 1728711)) (node (lf 794689) (lf 9002857862773317533710) (lf 794689) (lf 794689)))) (node (node (node (lf 4630585349) (lf 3195205) (lf 1098968479770247204) (lf 4630585349)) (node (lf 125905424130181) (lf 711652306021744664) (lf 8707718990081450033212) (lf 125905424130181)) (node (lf 581699) (lf 1144014369366425654) (lf 581699) (lf 581699)) (node (lf 1013431976446263456) (lf 792721504474628104) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 13624254603) (lf 3408255) (lf 8560036937906308562980) (lf 13624254603)) (node (lf 24741897609229) (lf 927825094175735832) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893197963) (lf 927851482454802504) (lf 13893197963) (lf 13893197963)) (node (lf 7315742763) (lf 6567707499954620760076) (lf 7315742763) (lf 7315742763))) (node (node (lf 114909770817679) (lf 878307492667850806) (lf 6936768496512700645414) (lf 114909770817679)) (node (lf 133602945163411) (lf 1144026463994478620) (lf 133602945163411) (lf 133602945163411)) (node (lf 123709085573325) (lf 116008409301012) (lf 123709085573325) (lf 123709085573325)) (node (lf 17114783987) (lf 8560090967907697573900) (lf 17114783987) (lf 17114783987))) (node (node (lf 88520954929289) (lf 819734300642738192) (lf 8781451916583824146480) (lf 88520954929289)) (node (lf 66524816023593) (lf 1144006672785031208) (lf 66524816023593) (lf 66524816023593)) (node (lf 8120967257) (lf 122607358115888) (lf 8120967257) (lf 8120967257)) (node (lf 3244301) (lf 6567779561946705330196) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7231862348606289805445) (lf 3539277) (lf 1098971778305130538) (lf 7231862348606289805445)) (node (lf 8486322021408760414342) (lf 711652307900809240) (lf 8781713133058793504830) (lf 8486322021408760414342)) (node (lf 8412670172896167502018) (lf 1144014369366933558) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1597603) (lf 8707601867903835865096) (lf 1597603) (lf 1597603))) (node (node (lf 81000834017446539126980612) (lf 878301993096364056) (lf 7231916400593078714404) (lf 81000834017446539126980612)) (node (lf 90673421238059478307651620) (lf 86869471903772) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130305886871693) (lf 1008922872817385556) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906726093) (lf 882793497290637324) (lf 15906726093) (lf 15906726093))) (node (node (lf 7674638256168252833928) (lf 13087211578) (lf 9002857875967457067046) (lf 7674638256168252833928)) (node (lf 4094107669) (lf 756691606870229022) (lf 4094107669) (lf 4094107669)) (node (lf 1728707) (lf 116012436684880) (lf 1728707) (lf 1728707)) (node (lf 17114816755) (lf 8707718963693170966540) (lf 17114816755) (lf 17114816755))) (node (node (lf 86871821664394) (lf 9371657637358869921808) (lf 7674728336952530599984) (lf 86871821664394)) (node (lf 4362575931) (lf 954855488033030184) (lf 4362575931) (lf 4362575931)) (node (lf 1007691) (lf 1098994319501459506) (lf 1007691) (lf 1007691)) (node (lf 3391773) (lf 6567833605142233874452) (lf 3391773) (lf 3391773)))) (node (node (node (lf 40133852274697) (lf 3440987) (lf 104464342564920) (lf 40133852274697)) (node (lf 57728185999397) (lf 927825091356885016) (lf 57728185999397) (lf 57728185999397)) (node (lf 40136939708425) (lf 1008922871206674490) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676933) (lf 8560081958509419560968) (lf 15906676933) (lf 15906676933))) (node (node (lf 113809185431687) (lf 13087211548) (lf 882795691481956388) (lf 113809185431687)) (node (lf 16040583339) (lf 113254932512796) (lf 16040583339) (lf 16040583339)) (node (lf 61028331806735) (lf 950340894631034892) (lf 61028331806735) (lf 61028331806735)) (node (lf 909421) (lf 8781388846397831544844) (lf 909421) (lf 909421))) (node (node (lf 117108257235077) (lf 918844286085726280) (lf 7231925411090868355114) (lf 117108257235077)) (node (lf 34638441930791) (lf 86869472133150) (lf 34638441930791) (lf 34638441930791)) (node (lf 9003002017000365523092) (lf 950362886474530852) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523735103) (lf 6493992582353198022670) (lf 8523735103) (lf 8523735103))) (node (node (lf 8191075032088930599054) (lf 7822239221555506102288) (lf 7010609522600271380530) (lf 8191075032088930599054)) (node (lf 69823350956087) (lf 123151745237036) (lf 69823350956087) (lf 69823350956087)) (node (lf 1663131) (lf 1062972120357503038) (lf 1663131) (lf 1663131)) (node (lf 3326247) (lf 855765297222058004) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1335431) (lf 3473723) (lf 747687708834709540) (lf 1335431)) (node (lf 303139) (lf 7600977371862391160848) (lf 882809985133166648) (lf 303139)) (node (lf 4362543153) (lf 1008922871206674476) (lf 4362543153) (lf 4362543153)) (node (lf 1843423) (lf 8707493781512778776584) (lf 1843423) (lf 1843423))) (node (node (lf 7379382255801213173892) (lf 3375481) (lf 1071971071261786192) (lf 7379382255801213173892)) (node (lf 1044931881915957384) (lf 7379562404179991855128) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 8560262142083443769540) (lf 9371873836529263165504) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8121032745) (lf 9003056017858387312648) (lf 8121032745) (lf 8121032745))) (node (node (lf 10035389073414974177288) (lf 13086703660) (lf 8781587017975575740452) (lf 10035389073414974177288)) (node (lf 3288670225) (lf 105561169854492) (lf 3288670225) (lf 3288670225)) (node (lf 53331750412305) (lf 1062972117002059788) (lf 53331750412305) (lf 53331750412305)) (node (lf 16846315699) (lf 6936768482219049484300) (lf 16846315699) (lf 16846315699))) (node (node (lf 12282224791) (lf 684626311150501904) (lf 8707746001783609655338) (lf 12282224791)) (node (lf 35737953558569) (lf 927833887449907240) (lf 35737953558569) (lf 35737953558569)) (node (lf 2023647) (lf 950362886877184042) (lf 2023647) (lf 2023647)) (node (lf 3326211) (lf 765699907515662356) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630683653) (lf 3375433) (lf 846768000148668454) (lf 4630683653)) (node (lf 125355399856260) (lf 83566776254488) (lf 8707746011679214305340) (lf 125355399856260)) (node (lf 1663171) (lf 864791192066850870) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 1062937482117349384) (lf 1990885) (lf 1990885))) (node (node (lf 11476885643) (lf 107212047613968) (lf 6936741473815424745508) (lf 11476885643)) (node (lf 59926403964941) (lf 1008889887468552216) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928820162629) (lf 1144024264971583560) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846266603) (lf 7231790286609372577804) (lf 16846266603) (lf 16846266603))) (node (node (lf 114908697043081) (lf 1008913531129298998) (lf 7674647266661679644710) (lf 114908697043081)) (node (lf 133052920774802) (lf 1144027563506122780) (lf 133052920774802) (lf 133052920774802)) (node (lf 123709085573265) (lf 1062965520469164052) (lf 123709085573265) (lf 123709085573265)) (node (lf 16577781943) (lf 855760899175546892) (lf 16577781943) (lf 16577781943))) (node (node (lf 720660063086346376) (lf 954842291477118992) (lf 1044931877552980016) (lf 720660063086346376)) (node (lf 34638710399027) (lf 7822284270745919422504) (lf 34638710399027) (lf 34638710399027)) (node (lf 8120901657) (lf 950367285326413872) (lf 8120901657) (lf 8120901657)) (node (lf 3375377) (lf 7674584206371291693076) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2617368583) (lf 3457359) (lf 882802294725836848) (lf 2617368583)) (node (lf 22542605918217) (lf 9371657641756916432920) (lf 8707908145663846449220) (lf 22542605918217)) (node (lf 8412670172895966150788) (lf 954868679756480570) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852597349) (lf 6936723444023752441864) (lf 7852597349) (lf 7852597349))) (node (node (lf 918813498284261508) (lf 1008895936929988632) (lf 8781442902787499622436) (lf 918813498284261508)) (node (lf 11879669903) (lf 92362869375004) (lf 11879669903) (lf 11879669903)) (node (lf 121510062301325) (lf 1004379691844468744) (lf 121510062301325) (lf 121510062301325)) (node (lf 8523735147) (lf 1098966279404814348) (lf 8523735147) (lf 8523735147))) (node (node (lf 10403094675) (lf 900827140743299136) (lf 6567833617236861780010) (lf 10403094675)) (node (lf 7852204053) (lf 864777994169057310) (lf 7852204053) (lf 7852204053)) (node (lf 64327135043605) (lf 129757338665068) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846266557) (lf 8707745985290935238668) (lf 16846266557) (lf 16846266557))) (node (node (lf 10478164998020038606868) (lf 7084306408210998558736) (lf 8707800048277673082928) (lf 10478164998020038606868)) (node (lf 4094124061) (lf 1144006672785539112) (lf 4094124061) (lf 4094124061)) (node (lf 1827037) (lf 127557509644344) (lf 1827037) (lf 1827037)) (node (lf 3522845) (lf 8707655917696434176020) (lf 3522845) (lf 3522845)))) (node (node (node (lf 79791760605864921497911300) (lf 3408225) (lf 129753110380600) (lf 79791760605864921497911300)) (node (lf 57727649128457) (lf 1143997876691894296) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729259970569) (lf 1144037459110920250) (lf 57729259970569) (lf 57729259970569)) (node (lf 15369543845) (lf 7674647250169005228040) (lf 15369543845) (lf 15369543845))) (node (node (lf 10671480971) (lf 86865915248670) (lf 1071946878650089508) (lf 10671480971)) (node (lf 16040386703) (lf 139646432804892) (lf 16040386703) (lf 16040386703)) (node (lf 100949364644900102929465358) (lf 1004392886252634124) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449944145) (lf 6936723446222775697420) (lf 7449944145) (lf 7449944145))) (node (node (lf 954846693886673028) (lf 1144026468625399884) (lf 846770192461004842) (lf 954846693886673028)) (node (lf 93696104730989123407855654) (lf 864777997927317534) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 729111) (lf 1044957720103157796) (lf 729111) (lf 729111)) (node (lf 1148555360443547838) (lf 792711603501269006) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 8191210140077751713934) (lf 864770297587777552) (lf 8560145031993947045938) (lf 8191210140077751713934)) (node (lf 69823216672799) (lf 918839882200645676) (lf 69823216672799) (lf 69823216672799)) (node (lf 6510321749) (lf 1044951125986181200) (lf 6510321749) (lf 6510321749)) (node (lf 3309867) (lf 1071938082557067284) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1597579) (lf 3277119) (lf 90170691354660) (lf 1597579)) (node (lf 1351843) (lf 8265069165716397735952) (lf 1044949469739221048) (lf 1351843)) (node (lf 106115691323553) (lf 1144037459110920236) (lf 106115691323553) (lf 106115691323553)) (node (lf 1843297) (lf 720657313366704136) (lf 1843297) (lf 1843297))) (node (node (lf 1138699) (lf 3473785) (lf 1071986464424575084) (lf 1138699)) (node (lf 10994736881380117200906) (lf 7527172385566955733016) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8560262142083443769480) (lf 1008911877701107776) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 128108608430249) (lf 6493893502061884063756) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 79724190736521) (lf 112161125400620) (lf 8781713118765142343716) (lf 79724190736521)) (node (lf 11879653521) (lf 954873077803057180) (lf 11879653521) (lf 11879653521)) (node (lf 6510223437) (lf 1004406080526581774) (lf 6510223437) (lf 6510223437)) (node (lf 8121131093) (lf 8560081960708442816524) (lf 8121131093) (lf 8121131093))) (node (node (lf 31337759285257) (lf 7526956208386795044880) (lf 9003056036550084984874) (lf 31337759285257)) (node (lf 66524279136281) (lf 1144006672784916520) (lf 66524279136281) (lf 66524279136281)) (node (lf 2023575) (lf 1044951123436044330) (lf 2023575) (lf 2023575)) (node (lf 3547567) (lf 846764700808478740) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074084997) (lf 3539273) (lf 792727003643379754) (lf 11074084997)) (node (lf 88859811120682653817520134) (lf 927825091356753944) (lf 8781587031169715273788) (lf 88859811120682653817520134)) (node (lf 97926681115941660810297348) (lf 918834387595395126) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990887) (lf 6493992579054663139336) (lf 1990887) (lf 1990887))) (node (node (lf 15944059559947) (lf 89619861815312) (lf 8560054952304818077732) (lf 15944059559947)) (node (lf 33538393350157) (lf 86864371630108) (lf 33538393350157) (lf 33538393350157)) (node (lf 100344827939109294114947140) (lf 1008918474770874444) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943819) (lf 738678309214519308) (lf 16040943819) (lf 16040943819))) (node (node (lf 97317584773257) (lf 1144021519950659638) (lf 1062940778772758566) (lf 97317584773257)) (node (lf 7852204083) (lf 123153356161052) (lf 7852204083) (lf 7852204083)) (node (lf 123709085524113) (lf 116009618112550) (lf 123709085524113) (lf 123709085524113)) (node (lf 66528306077753) (lf 1098955282677432332) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 972865490711134344) (lf 6198817656675055681552) (lf 7231970450385677025328) (lf 972865490711134344)) (node (lf 67624193450035) (lf 7527172394363048755240) (lf 67624193450035) (lf 67624193450035)) (node (lf 15101272265) (lf 1099000916437008432) (lf 15101272265) (lf 15101272265)) (node (lf 3522833) (lf 747678905762365460) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13355786375) (lf 3424597) (lf 97867272749106) (lf 13355786375)) (node (lf 57727649128487) (lf 7822176175558769311768) (lf 9003083092232709718120) (lf 57727649128487)) (node (lf 13893181639) (lf 1008916274136809530) (lf 13893181639) (lf 13893181639)) (node (lf 7315693605) (lf 6567806576947399835656) (lf 7315693605) (lf 7315693605))) (node (node (lf 112159850864772) (lf 100066497314844) (lf 7010564478907416199204) (lf 112159850864772)) (node (lf 16040468647) (lf 1008898681950502940) (lf 16040468647) (lf 16040468647)) (node (lf 130305886822541) (lf 950357387037261832) (lf 130305886822541) (lf 130305886822541)) (node (lf 140203773485263) (lf 6567779557548658819084) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1220629) (lf 954868685058244672) (lf 7231916403891613597738) (lf 1220629)) (node (lf 7852040213) (lf 1144001175226777630) (lf 7852040213) (lf 7852040213)) (node (lf 102762974708232082422267924) (lf 950352990869733412) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 15906611389) (lf 8707908114877520871436) (lf 15906611389) (lf 15906611389))) (node (node (lf 1302559) (lf 819734300642869264) (lf 8781713125362212110384) (lf 1302559)) (node (lf 35738221912093) (lf 918834384642424876) (lf 35738221912093) (lf 35738221912093)) (node (lf 1810587) (lf 134154579509304) (lf 1810587) (lf 1810587)) (node (lf 3473695) (lf 6936777493816350752788) (lf 3473695) (lf 3473695)))) (node (node (node (lf 84122371432583) (lf 3539297) (lf 1044938478381236284) (lf 84122371432583)) (node (lf 128104447402149) (lf 7527091320773662916632) (lf 128104447402149) (lf 128104447402149)) (node (lf 99135754491495030974873608) (lf 7822320312737077985344) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 7449927719) (lf 7010609499510527197192) (lf 7449927719) (lf 7449927719))) (node (node (lf 7600770206283894702214) (lf 107212987383838) (lf 7674692301558441803812) (lf 7600770206283894702214)) (node (lf 1071953479747289230) (lf 1008906378532012060) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 8781650092566125297862) (lf 950357387305697292) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 893033) (lf 6567806579146423091212) (lf 893033) (lf 893033))) (node (node (lf 2080579607) (lf 1144027568137027662) (lf 1098971775351849002) (lf 2080579607)) (node (lf 135801968418983) (lf 918821193455861790) (lf 135801968418983) (lf 135801968418983)) (node (lf 581655) (lf 1071979317867429924) (lf 581655) (lf 581655)) (node (lf 1040505) (lf 1044913185855307790) (lf 1040505) (lf 1040505))) (node (node (lf 106113677910161) (lf 79172890738704) (lf 8707800049377184710706) (lf 106113677910161)) (node (lf 140200686117047) (lf 105561169854508) (lf 140200686117047) (lf 140200686117047)) (node (lf 6241820701) (lf 1099008065611399276) (lf 6241820701) (lf 6241820701)) (node (lf 3211569) (lf 7674692292762348781588) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 1106053) (lf 3359031) (lf 8707718968091217477652) (lf 1106053)) (node (lf 123708011454617) (lf 8265006115321614434320) (lf 855787287454646328) (lf 123708011454617)) (node (lf 17114325175) (lf 1144024264971190316) (lf 17114325175) (lf 17114325175)) (node (lf 14832804045) (lf 6051162634893771505672) (lf 14832804045) (lf 14832804045))) (node (node (lf 92919001325701) (lf 3309929) (lf 1098982773421408318) (lf 92919001325701)) (node (lf 128104984289445) (lf 9371765728147973521432) (lf 128104984289445) (lf 128104984289445)) (node (lf 128106595147913) (lf 7822338327135587500096) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257831) (lf 8781496930589865377800) (lf 15638257831) (lf 15638257831))) (node (node (lf 26939175854089) (lf 92369915953192) (lf 8707718976887310499876) (lf 26939175854089)) (node (lf 26941055115281) (lf 116553870163996) (lf 26941055115281) (lf 26941055115281)) (node (lf 1712209) (lf 1004406080392364044) (lf 1712209) (lf 1712209)) (node (lf 860241) (lf 7674611223571009454092) (lf 860241) (lf 860241))) (node (node (lf 10268893331) (lf 1144037463741677664) (lf 8707709972986590625834) (lf 10268893331)) (node (lf 1107986125593821334) (lf 9371900839435329765406) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1777863) (lf 122606687027238) (lf 1777863) (lf 1777863)) (node (lf 991329) (lf 8560136005003482988558) (lf 991329) (lf 991329)))) (node (node (node (lf 872488965) (lf 3506497) (lf 1044925284241702948) (lf 872488965)) (node (lf 3020234789) (lf 1008885489422041104) (lf 1099008059235991608) (lf 3020234789)) (node (lf 106115624206496) (lf 927841584031416374) (lf 106115624206496) (lf 106115624206496)) (node (lf 8302034753247350751392) (lf 8559955857719852957704) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 9597722763) (lf 3416479) (lf 747687701855387684) (lf 9597722763)) (node (lf 26941055131661) (lf 918817894920978456) (lf 26941055131661) (lf 26941055131661)) (node (lf 15772262603) (lf 918844283200045128) (lf 15772262603) (lf 15772262603)) (node (lf 128108541313192) (lf 6051198665889813790732) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 97316511015049) (lf 100066497347638) (lf 6936741474914936373286) (lf 97316511015049)) (node (lf 3959873587) (lf 954875276826345500) (lf 3959873587) (lf 3959873587)) (node (lf 5436416017) (lf 950352989795991572) (lf 5436416017) (lf 5436416017)) (node (lf 8523817079) (lf 6936777489418304241676) (lf 8523817079) (lf 8523817079))) (node (node (lf 10330573028832560988168) (lf 711647907975233552) (lf 7010564485504485965872) (lf 10330573028832560988168)) (node (lf 8120639529) (lf 864783491727310888) (lf 8120639529) (lf 8120639529)) (node (lf 8120901717) (lf 950357389721616432) (lf 8120901717) (lf 8120901717)) (node (lf 3326217) (lf 1098966279941685268) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074183301) (lf 3440973) (lf 936842191719497770) (lf 11074183301)) (node (lf 127005875314855) (lf 6198817661073102192664) (lf 8781713131959281877052) (lf 127005875314855)) (node (lf 117111478853765) (lf 9371900852629469298742) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925283) (lf 7231862342004387381256) (lf 1925283) (lf 1925283))) (node (node (lf 42333143965709) (lf 1144021517400522768) (lf 792723698129174564) (lf 42333143965709)) (node (lf 59926403915789) (lf 918821190502694940) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323595) (lf 9371900865823608832078) (lf 130306155323595) (lf 130306155323595)) (node (lf 1941613) (lf 87970325921804) (lf 1941613) (lf 1941613))) (node (node (lf 7674638247921714299016) (lf 123156241842234) (lf 8560136018197622521894) (lf 7674638247921714299016)) (node (lf 7852154917) (lf 756691602709479454) (lf 7852154917) (lf 7852154917)) (node (lf 1008921229187940496) (lf 14161281080) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2089211) (lf 8707709956493916209164) (lf 2089211) (lf 2089211))) (node (node (lf 3959676955) (lf 7526983229984559317008) (lf 9002857881465015205936) (lf 3959676955)) (node (lf 94905178124558541550600218) (lf 9371864816135868874792) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1007709) (lf 1044951123972915250) (lf 1007709) (lf 1007709)) (node (lf 3490073) (lf 7010528441314304147476) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1122313) (lf 3424599) (lf 1062947379332612146) (lf 1122313)) (node (lf 26940786647049) (lf 864774695634173976) (lf 26940786647049) (lf 26940786647049)) (node (lf 8486430125394151096454) (lf 1144026463994478650) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638241477) (lf 792708304966385672) (lf 15638241477) (lf 15638241477))) (node (node (lf 9961376916589078724614) (lf 112161125400604) (lf 9002812838871671652388) (lf 9961376916589078724614)) (node (lf 11476983951) (lf 105557411594268) (lf 11476983951) (lf 11476983951)) (node (lf 8707854107422429315212) (lf 1062965519663857672) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114718415) (lf 7674584201973245181964) (lf 17114718415) (lf 17114718415))) (node (node (lf 1946329093) (lf 107215269593152) (lf 801734195918815274) (lf 1946329093)) (node (lf 1499191) (lf 864777994169171998) (lf 1499191) (lf 1499191)) (node (lf 8117540287063797563540) (lf 1004400584444756004) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1126034063100707004) (lf 738678309348737038) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 86441664369572064459407374) (lf 819734300911386640) (lf 1044932977064607794) (lf 86441664369572064459407374)) (node (lf 35738356244511) (lf 1144014369366392876) (lf 35738356244511) (lf 35738356244511)) (node (lf 2056403) (lf 1062972120223285308) (lf 2056403) (lf 2056403)) (node (lf 3211559) (lf 8781451901190661357588) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1597573) (lf 3277113) (lf 8781713109969049321492) (lf 1597573)) (node (lf 1008911880453079192) (lf 7600959357463881646096) (lf 1062952873400696888) (lf 1008911880453079192)) (node (lf 4362592313) (lf 954876376337989676) (lf 4362592313) (lf 4362592313)) (node (lf 778319) (lf 7231754255613330292744) (lf 778319) (lf 778319))) (node (node (lf 110512261177481) (lf 3342703) (lf 1098986071956291652) (lf 110512261177481)) (node (lf 1044931881915957412) (lf 1008889885857628184) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 128107668971721) (lf 7822347334334842257472) (lf 128107668971721) (lf 128107668971721)) (node (lf 9076870068535266164902) (lf 8707800026287440527368) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 44531361882121) (lf 100066497314860) (lf 8707745998485074772004) (lf 44531361882121)) (node (lf 3288702993) (lf 918839882200645660) (lf 3288702993) (lf 3288702993)) (node (lf 5436465225) (lf 950373879980359692) (lf 5436465225) (lf 5436465225)) (node (lf 16577896691) (lf 9002776796880513089548) (lf 16577896691) (lf 16577896691))) (node (node (lf 10671546515) (lf 684626310076760080) (lf 8707718980185845383210) (lf 10671546515)) (node (lf 3825655849) (lf 819747494782402600) (lf 3825655849) (lf 3825655849)) (node (lf 2023635) (lf 1004400584847409194) (lf 2023635) (lf 2023635)) (node (lf 3162371) (lf 8707908115977032499214) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409392645) (lf 3293509) (lf 765703206855852070) (lf 1409392645)) (node (lf 92370051022980) (lf 756688302966538264) (lf 9002866895261339729980) (lf 92370051022980)) (node (lf 614467) (lf 7379562420672666271798) (lf 614467) (lf 614467)) (node (lf 106994141370981130044981282) (lf 87970057486344) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10403045515) (lf 3441023) (lf 6494019616045590200356) (lf 10403045515)) (node (lf 59926403964965) (lf 8265096191712208519192) (lf 59926403964965) (lf 59926403964965)) (node (lf 8634004080183119200394) (lf 954873080219074632) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449960523) (lf 666609714423037964) (lf 7449960523) (lf 7449960523))) (node (node (lf 114910844559503) (lf 927841589735833654) (lf 8560081975002093977638) (lf 114910844559503)) (node (lf 100067571941522) (lf 954876376337989660) (lf 100067571941522) (lf 100067571941522)) (node (lf 114912858316945) (lf 950362885400789012) (lf 114912858316945) (lf 114912858316945)) (node (lf 16577880247) (lf 8707664920497642422284) (lf 16577880247) (lf 16577880247))) (node (node (lf 88520954912905) (lf 79168729743376) (lf 9002812845468741419056) (lf 88520954912905)) (node (lf 66524816023577) (lf 7379562412976084877352) (lf 66524816023577) (lf 66524816023577)) (node (lf 6510288921) (lf 950362887279837232) (lf 6510288921) (lf 6510288921)) (node (lf 3326221) (lf 738671706507608084) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1006706695) (lf 3359055) (lf 96767761121328) (lf 1006706695)) (node (lf 1384489) (lf 7822131139562495524888) (lf 9003074061943710777406) (lf 1384489)) (node (lf 7822338331541218279556) (lf 900825483422728250) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8929278100447367282850) (lf 9002749773083725561864) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 112709673787531) (lf 107212584730648) (lf 7674638258362913259556) (lf 112709673787531)) (node (lf 90673421238059478307602444) (lf 1144001175226662940) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130306155323589) (lf 9371954912317672259668) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906676941) (lf 1044923083876270092) (lf 15906676941) (lf 15906676941))) (node (node (lf 1204243) (lf 139648916504634) (lf 8560226090190170095654) (lf 1204243)) (node (lf 7852236857) (lf 9371702681051725103134) (lf 7852236857) (lf 7852236857)) (node (lf 1990867) (lf 122609506451536) (lf 1990867) (lf 1990867)) (node (lf 17114816747) (lf 9002866868873060663308) (lf 17114816747) (lf 17114816747))) (node (node (lf 33537050976269) (lf 756683905188560912) (lf 8560172052492199690288) (lf 33537050976269)) (node (lf 35738222026797) (lf 9371900844932887904296) (lf 35738222026797) (lf 35738222026797)) (node (lf 614427) (lf 1099000916571226162) (lf 614427) (lf 614427)) (node (lf 3440925) (lf 792714902036152340) (lf 3440925) (lf 3440925)))) (node (node (node (lf 40134926016521) (lf 3539291) (lf 107762877497400) (lf 40134926016521)) (node (lf 57727112224777) (lf 954846689523761176) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259986953) (lf 116556286296122) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906676901) (lf 8707655911099364409352) (lf 15906676901) (lf 15906676901))) (node (node (lf 10671497359) (lf 139648916504604) (lf 936838887815708708) (lf 10671497359)) (node (lf 16040419471) (lf 116553870049308) (lf 16040419471) (lf 16040419471)) (node (lf 61028197556239) (lf 1004384090159480844) (lf 61028197556239) (lf 61028197556239)) (node (lf 7449976913) (lf 9002749775282748817420) (lf 7449976913) (lf 7449976913))) (node (node (lf 83572884127876) (lf 109964249989192) (lf 8560090984400371990570) (lf 83572884127876)) (node (lf 34638307680295) (lf 1144001175226892318) (lf 34638307680295) (lf 34638307680295)) (node (lf 778329) (lf 1004406082002976804) (lf 778329) (lf 778329)) (node (lf 115457101795695841518534718) (lf 6936714440123032567822) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 8191210140627843104918) (lf 8264961079325340647440) (lf 8560136024794692288562) (lf 8191210140627843104918)) (node (lf 34638576148511) (lf 8053538860) (lf 34638576148511) (lf 34638576148511)) (node (lf 2056347) (lf 1099000917376532542) (lf 2056347) (lf 2056347)) (node (lf 3162411) (lf 936830091722686484) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1597575) (lf 3506491) (lf 765702107344224292) (lf 1597575)) (node (lf 319523) (lf 8265060158517142978576) (lf 1044939574134423608) (lf 319523)) (node (lf 11806208975238779568176) (lf 116556286296108) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1827023) (lf 720654014831771656) (lf 1827023) (lf 1827023))) (node (node (lf 7379454313395251101828) (lf 3408249) (lf 1062977066146562152) (lf 7379454313395251101828)) (node (lf 1044931881915941000) (lf 7822284261949826400280) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 7969930299079227113608) (lf 8265096213702441074752) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7047028777) (lf 720654015100207116) (lf 7047028777) (lf 7047028777))) (node (node (lf 10035389090457605750796) (lf 105564055535660) (lf 8707908128071660404772) (lf 10035389090457605750796)) (node (lf 4362477585) (lf 1144019866924613660) (lf 4362477585) (lf 4362477585)) (node (lf 5436465169) (lf 1098994316951322636) (lf 5436465169) (lf 5436465169)) (node (lf 9224480056519836713138) (lf 7010555458514021908492) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12282159239) (lf 6715299469142098378768) (lf 8560226092389193351210) (lf 12282159239)) (node (lf 35737953558553) (lf 954855485616783400) (lf 35737953558553) (lf 35737953558553)) (node (lf 1826967) (lf 1004406082405629994) (lf 1826967) (lf 1826967)) (node (lf 3350935) (lf 792721505279934484) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630814725) (lf 3408201) (lf 855775199403425830) (lf 4630814725)) (node (lf 10846928731713944436742) (lf 864774695634042904) (lf 8781532987974186729532) (lf 10846928731713944436742)) (node (lf 1613893) (lf 7527172402059630149686) (lf 1613893) (lf 1613893)) (node (lf 1876163) (lf 1071944681372106760) (lf 1876163) (lf 1876163))) (node (node (lf 13624500363) (lf 89619861700624) (lf 7010528450110397169700) (lf 13624500363)) (node (lf 33538393350181) (lf 9371954879332323426328) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535388872717) (lf 8265069198701746569292) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726091) (lf 8559955859918876213260) (lf 15906726091) (lf 15906726091))) (node (node (lf 97317584773261) (lf 100066497855542) (lf 8560090982201348735014) (lf 97317584773261)) (node (lf 4094107699) (lf 1008922871206674460) (lf 4094107699) (lf 4094107699)) (node (lf 123709085556937) (lf 1098994317488193556) (lf 123709085556937) (lf 123709085556937)) (node (lf 1144050111280365750) (lf 1044912086343680012) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 7969714099905612644488) (lf 1008885487810871312) (lf 1062946276330897456) (lf 7969714099905612644488)) (node (lf 34638710399019) (lf 8265006128515753967656) (lf 34638710399019) (lf 34638710399019)) (node (lf 15101272277) (lf 1044951123838697520) (lf 15101272277) (lf 15101272277)) (node (lf 3408145) (lf 8707601874500905631764) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4765048839) (lf 3539279) (lf 1044931881311469616) (lf 4765048839)) (node (lf 57727112241189) (lf 756688303235072024) (lf 8707908152260916215888) (lf 57727112241189)) (node (lf 1630279) (lf 105561169854522) (lf 1630279) (lf 1630279)) (node (lf 7047258181) (lf 7674593206973476683784) (lf 7047258181) (lf 7047258181))) (node (node (lf 918813498284261508) (lf 107212585238552) (lf 9002803831672416895012) (lf 918813498284261508)) (node (lf 16040468651) (lf 864783491727163420) (lf 16040468651) (lf 16040468651)) (node (lf 130306155323533) (lf 950340894362599432) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523735143) (lf 6125057699778824273932) (lf 8523735143) (lf 8523735143))) (node (node (lf 12013707411) (lf 918839888039215168) (lf 792726996664057898) (lf 12013707411)) (node (lf 4093943829) (lf 954849988058644510) (lf 4093943829) (lf 4093943829)) (node (lf 102762974726248130400632900) (lf 130856044986478) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443613405) (lf 8560226075896518934540) (lf 16443613405) (lf 16443613405))) (node (node (lf 10478164998020038606860) (lf 8264898028930557345808) (lf 8707908134668730171440) (lf 10478164998020038606860)) (node (lf 33539064438813) (lf 100059450884140) (lf 33539064438813) (lf 33539064438813)) (node (lf 1810643) (lf 127558314950712) (lf 1810643) (lf 1810643)) (node (lf 3359007) (lf 8781442893991406600212) (lf 3359007) (lf 3359007)))) (node (node (node (lf 79791760605869319544422404) (lf 3440993) (lf 134151156957240) (lf 79791760605869319544422404)) (node (lf 57728185999369) (lf 819738698957897752) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729796874249) (lf 139646433427514) (lf 57729796874249) (lf 57729796874249)) (node (lf 9003074085041038983332) (lf 846751500763332616) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 13892706443) (lf 819744752982736926) (lf 1098968476816965668) (lf 13892706443)) (node (lf 16040583311) (lf 100059450884124) (lf 16040583311) (lf 16040583311)) (node (lf 100949364644900102929432590) (lf 950352989259120652) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 909393) (lf 7010510422517748121612) (lf 909393) (lf 909393))) (node (node (lf 116558232961156) (lf 954876383787122766) (lf 855777391849963562) (lf 116558232961156)) (node (lf 93696104730989123407855638) (lf 9371810767442782191646) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 680007) (lf 1062965521542905892) (lf 680007) (lf 680007)) (node (lf 1148555359906676926) (lf 6936768483318561112078) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 88521357598865) (lf 918813493921529872) (lf 8707718984583891894322) (lf 88521357598865)) (node (lf 11732696719620923932726) (lf 927847081589604396) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 6510321741) (lf 1062965524495695952) (lf 6510321741) (lf 6510321741)) (node (lf 3457325) (lf 1098959680723943444) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1335443) (lf 3350935) (lf 846766900637040676) (lf 1335443)) (node (lf 1368227) (lf 927820696129224720) (lf 1062963868517138488) (lf 1368227)) (node (lf 106115557105825) (lf 139646433427500) (lf 106115557105825) (lf 106115557105825)) (node (lf 12986944728738600517712) (lf 6051198663690790535176) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1006739467) (lf 3506553) (lf 1099008062188847212) (lf 1006739467)) (node (lf 15771984011) (lf 7822320290746845429784) (lf 15771984011) (lf 15771984011)) (node (lf 8560262142083443753096) (lf 9371954901322555981888) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 128108474212521) (lf 6936615359831718608908) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 88520417992845) (lf 123156241842220) (lf 9003074047650059616292) (lf 88520417992845)) (node (lf 12953460881) (lf 1008916274136809500) (lf 12953460881) (lf 12953460881)) (node (lf 53331750395921) (lf 116009215361044) (lf 53331750395921) (lf 53331750395921)) (node (lf 16443662549) (lf 8707655913298387664908) (lf 16443662549) (lf 16443662549))) (node (node (lf 10330428896601853558792) (lf 7822104113566684741648) (lf 8781713122063677227050) (lf 10330428896601853558792)) (node (lf 4362543145) (lf 819747495050919976) (lf 4362543145) (lf 4362543145)) (node (lf 9076798002143725928598) (lf 1062965521945559082) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3178761) (lf 882793497827508244) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221568645) (lf 3244363) (lf 801734202898137130) (lf 13221568645)) (node (lf 12282306727) (lf 954846689523630104) (lf 9002947960054632546364) (lf 12282306727)) (node (lf 97926681115943859833552900) (lf 9371864823832450269238) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892547) (lf 6567779555349635563528) (lf 1892547) (lf 1892547))) (node (node (lf 24740152582155) (lf 864780748316999696) (lf 8707628904894762926116) (lf 24740152582155)) (node (lf 59927477755949) (lf 819741997224149020) (lf 59927477755949) (lf 59927477755949)) (node (lf 100344237589254090412032012) (lf 9371954907919625748556) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943787) (lf 747685508469276684) (lf 16040943787) (lf 16040943787))) (node (node (lf 114909770817673) (lf 105564055535674) (lf 1098969576328593446) (lf 114909770817673)) (node (lf 4094058533) (lf 1144037459110920220) (lf 4094058533) (lf 4094058533)) (node (lf 1008921229322191048) (lf 116009886548010) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 8121032761) (lf 7010609501709550452748) (lf 8121032761) (lf 8121032761))) (node (node (lf 972865490711117960) (lf 711647908914774032) (lf 7674692308155511570480) (lf 972865490711117960)) (node (lf 67624193450027) (lf 8265042157312772997160) (lf 67624193450027) (lf 67624193450027)) (node (lf 15101272217) (lf 116010422566962) (lf 15101272217) (lf 15101272217)) (node (lf 3375385) (lf 6494019607249497178132) (lf 3375385) (lf 3375385)))) (node (node (node (lf 10134610055) (lf 3473749) (lf 846774597218435122) (lf 10134610055)) (node (lf 31338833174537) (lf 8264898033328603856920) (lf 9003083094431732973676) (lf 31338833174537)) (node (lf 15503794375) (lf 109959216431162) (lf 15503794375) (lf 15503794375)) (node (lf 7852564549) (lf 6936741458422261956616) (lf 7852564549) (lf 7852564549))) (node (node (lf 1171471) (lf 10939219996) (lf 7674647265562168016932) (lf 1171471)) (node (lf 12819243151) (lf 92367030124572) (lf 12819243151) (lf 12819243151)) (node (lf 130306960629901) (lf 116007603994632) (lf 130306960629901) (lf 130306960629901)) (node (lf 17114718443) (lf 738667308461096972) (lf 17114718443) (lf 17114718443))) (node (node (lf 5704425491) (lf 954870336271843392) (lf 7674638261661448142890) (lf 5704425491)) (node (lf 11363464596172407341076) (lf 819741997492781086) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 134704738771093) (lf 1004396186398179364) (lf 134704738771093) (lf 134704738771093)) (node (lf 137455329968348) (lf 8781695091172493295628) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 10551960965571011592206) (lf 864770297587662864) (lf 9003074054247129382960) (lf 10551960965571011592206)) (node (lf 4094009373) (lf 927841584031383596) (lf 4094009373) (lf 4094009373)) (node (lf 1827027) (lf 134155384815672) (lf 1827027) (lf 1827027)) (node (lf 3490079) (lf 7010564470111323176980) (lf 3490079) (lf 3490079)))) (node (node (node (lf 92919001325703) (lf 3195235) (lf 1062952876890751036) (lf 92919001325703)) (node (lf 97318121824393) (lf 7600878297068635340824) (lf 97318121824393) (lf 97318121824393)) (node (lf 99135754527523827993837576) (lf 8265042170506912530496) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 6912794663) (lf 7231970428395444469768) (lf 6912794663) (lf 6912794663))) (node (node (lf 1187857) (lf 864780749256523806) (lf 8560136017098110894116) (lf 1187857)) (node (lf 1071961176731369614) (lf 100063611633692) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 8191291231262545068174) (lf 76971384438796) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7315726417) (lf 765688906225369100) (lf 7315726417) (lf 7315726417))) (node (node (lf 3691192343) (lf 116561319755860) (lf 7010609518202224869418) (lf 3691192343)) (node (lf 135802505322663) (lf 9371864810638310735902) (lf 135802505322663) (lf 135802505322663)) (node (lf 974871) (lf 1098994318561935396) (lf 974871) (lf 974871)) (node (lf 8523817057) (lf 1098956382189060110) (lf 8523817057) (lf 8523817057))) (node (node (lf 123705863954577) (lf 1143993478645497872) (lf 8707908135768241799218) (lf 123705863954577)) (node (lf 12953575583) (lf 1144019866924613676) (lf 12953575583) (lf 12953575583)) (node (lf 6241755165) (lf 1099009165928333422) (lf 6241755165) (lf 6241755165)) (node (lf 3391797) (lf 8560136008302017871892) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 1138821) (lf 3408183) (lf 9002866873271107174420) (lf 1138821)) (node (lf 123708011454609) (lf 864770301345923088) (lf 882808885621522488) (lf 123708011454609)) (node (lf 140200551833759) (lf 954875276826345516) (lf 140200551833759) (lf 140200551833759)) (node (lf 1810645) (lf 6272523563778688778248) (lf 1810645) (lf 1810645))) (node (node (lf 110512261111941) (lf 3342697) (lf 1044942876427747396) (lf 110512261111941)) (node (lf 128104447385737) (lf 900803493190123544) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107132035269) (lf 8265060184905422045248) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911015) (lf 9002857859474782650376) (lf 16040911015) (lf 16040911015))) (node (node (lf 44531361898505) (lf 107213658472488) (lf 9002866882067200196644) (lf 44531361898505)) (node (lf 3288703017) (lf 123151745237020) (lf 3288703017) (lf 3288703017)) (node (lf 44535523156041) (lf 950363984375562252) (lf 44535523156041) (lf 44535523156041)) (node (lf 860209) (lf 8560054939110678544396) (lf 860209) (lf 860209))) (node (node (lf 10671562903) (lf 139646433427491) (lf 8781496949281563050026) (lf 10671562903)) (node (lf 1107989974220062870) (lf 1008893186003435550) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 2023641) (lf 950362886608748582) (lf 2023641) (lf 2023641)) (node (lf 991297) (lf 8707709957593427836942) (lf 991297) (lf 991297)))) (node (node (node (lf 1409359877) (lf 3547567) (lf 1062939682751217700) (lf 1409359877)) (node (lf 55528357437477) (lf 9371954874934276915216) (lf 7674701321951836094524) (lf 55528357437477)) (node (lf 106115489988768) (lf 1008906378532044854) (lf 106115489988768) (lf 106115489988768)) (node (lf 1013431976714764448) (lf 738678308946083848) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 10403029131) (lf 3359103) (lf 6936723459416915230756) (lf 10403029131)) (node (lf 59926672416811) (lf 9371864807339775852568) (lf 59926672416811) (lf 59926672416811)) (node (lf 13758980235) (lf 7822347338732888768584) (lf 13758980235) (lf 13758980235)) (node (lf 128108407095464) (lf 6272559594774731063308) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 114908697059465) (lf 107214597996598) (lf 6567833615037838524454) (lf 114908697059465)) (node (lf 32439284424723) (lf 1008918473160097820) (lf 32439284424723) (lf 32439284424723)) (node (lf 6510223377) (lf 950356288330924052) (lf 6510223377) (lf 6510223377)) (node (lf 8121147447) (lf 7010564465713276665868) (lf 8121147447) (lf 8121147447))) (node (node (lf 10330573028832560971784) (lf 756683904920027152) (lf 8560090987698906873904) (lf 10330573028832560971784)) (node (lf 8120639513) (lf 1008898681950650408) (lf 8120639513) (lf 8120639513)) (node (lf 5973385241) (lf 1004400585250062384) (lf 5973385241) (lf 5973385241)) (node (lf 3178765) (lf 6272631656766815633428) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221666949) (lf 3457357) (lf 1044928582776586282) (lf 13221666949)) (node (lf 15503646887) (lf 711652306961285144) (lf 9003083068043453907004) (lf 15503646887)) (node (lf 125907571875973) (lf 1008906380142968886) (lf 125907571875973) (lf 125907571875973)) (node (lf 1990851) (lf 7674584199774221926408) (lf 1990851) (lf 1990851))) (node (node (lf 42334217707533) (lf 107212584484888) (lf 6936768495413189017636) (lf 42334217707533)) (node (lf 59927477723149) (lf 954849988058529820) (lf 59927477723149) (lf 59927477723149)) (node (lf 114912724082829) (lf 1008919574282502222) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315497005) (lf 846764700271607820) (lf 7315497005) (lf 7315497005))) (node (node (lf 7674638256168252850316) (lf 123158389325882) (lf 8707709970787567370278) (lf 7674638256168252850316)) (node (lf 7852154901) (lf 7084306415907579953182) (lf 7852154901) (lf 7852154901)) (node (lf 696403) (lf 116011094507580) (lf 696403) (lf 696403)) (node (lf 2056435) (lf 8781496932788888633356) (lf 2056435) (lf 2056435))) (node (node (lf 10671579283) (lf 7822131135164449013776) (lf 8707718983484380266544) (lf 10671579283)) (node (lf 94905178115550791936065562) (lf 8265069178910537269288) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 761883) (lf 1062965522482430002) (lf 761883) (lf 761883)) (node (lf 3522841) (lf 8707628896098669903892) (lf 3522841) (lf 3522841)))) (node (node (node (lf 40133315338245) (lf 3473751) (lf 1098976176351641650) (lf 40133315338245)) (node (lf 57727649128485) (lf 900803493190008856) (lf 57727649128485) (lf 57727649128485)) (node (lf 1646665) (lf 1008919572671742010) (lf 1646665) (lf 1646665)) (node (lf 15638241445) (lf 6936768480020026228744) (lf 15638241445) (lf 15638241445))) (node (node (lf 9961593089371192508422) (lf 113262784528412) (lf 846766893926121508) (lf 9961593089371192508422)) (node (lf 16040419495) (lf 109955994976284) (lf 16040419495) (lf 16040419495)) (node (lf 8707854109071898083468) (lf 1071972718918615048) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1144045712696983758) (lf 8560027917512914272268) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 5704491029) (lf 1144019869408149568) (lf 6936777505910978658346) (lf 5704491029)) (node (lf 34638441930803) (lf 954849988058759198) (lf 34638441930803) (lf 34638441930803)) (node (lf 9003002018649834406036) (lf 116009483042852) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 134156258083004) (lf 765699907113009166) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 88521357615247) (lf 7084369458605781860368) (lf 1062947375842525234) (lf 88521357615247)) (node (lf 69823350956091) (lf 105557411708972) (lf 69823350956091) (lf 69823350956091)) (node (lf 1728667) (lf 1098994320172548156) (lf 1728667) (lf 1728667)) (node (lf 3260711) (lf 9002812830075578630164) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1138823) (lf 3359035) (lf 9003074038853966594068) (lf 1138823)) (node (lf 1008911880453079184) (lf 8265042144118633463824) (lf 1071960072789655608) (lf 1008911880453079184)) (node (lf 4362592305) (lf 113257751363628) (lf 4362592305) (lf 4362592305)) (node (lf 1040479) (lf 7674476113383164837896) (lf 1040479) (lf 1040479))) (node (node (lf 110512261243017) (lf 3482023) (lf 1044949473497514064) (lf 110512261243017)) (node (lf 8560081976655523119240) (lf 83570937249816) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128107132035209) (lf 8265069192104676802624) (lf 128107132035209) (lf 128107132035209)) (node (lf 1908841) (lf 9002947931467330224136) (lf 1908841) (lf 1908841))) (node (node (lf 44533509398541) (lf 107214597963820) (lf 8560226089090658467876) (lf 44533509398541)) (node (lf 35737416572945) (lf 954868679756480540) (lf 35737416572945) (lf 35737416572945)) (node (lf 44535523123217) (lf 1044951121422778380) (lf 44535523123217) (lf 44535523123217)) (node (lf 16443662515) (lf 6567833600744187363340) (lf 16443662515) (lf 16443662515))) (node (node (lf 12282159251) (lf 5829855753602429288464) (lf 9002866885365735079978) (lf 12282159251)) (node (lf 3825655833) (lf 92362869407784) (lf 3825655833) (lf 3825655833)) (node (lf 1728663) (lf 116009885696042) (lf 1728663) (lf 1728663)) (node (lf 3195139) (lf 9003056021156922195982) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483134469) (lf 3342661) (lf 792724804620124198) (lf 2483134469)) (node (lf 125355601207458) (lf 83565836730392) (lf 7674728343549600366652) (lf 125355601207458)) (node (lf 1614019) (lf 7822284278442500816950) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 846764700003172360) (lf 1892581) (lf 1892581))) (node (node (lf 11476787339) (lf 3506559) (lf 6567806592340562624548) (lf 11476787339)) (node (lf 33538124898317) (lf 954846691940007960) (lf 33538124898317) (lf 33538124898317)) (node (lf 1679437) (lf 9371900862525073948744) (lf 1679437) (lf 1679437)) (node (lf 7449960491) (lf 6936642381429482881036) (lf 7449960491) (lf 7449960491))) (node (node (lf 88520417976457) (lf 927848737836482614) (lf 801731996895559718) (lf 88520417976457)) (node (lf 133053122240674) (lf 1008919572671741980) (lf 133053122240674) (lf 133053122240674)) (node (lf 123709085573321) (lf 950367283447365652) (lf 123709085573321) (lf 123709085573321)) (node (lf 17114783975) (lf 9002812825677532119052) (lf 17114783975) (lf 17114783975))) (node (node (lf 119307280490633) (lf 864770297587531792) (lf 846773490995888176) (lf 119307280490633)) (node (lf 66524279021593) (lf 7527136365566029725736) (lf 66524279021593) (lf 66524279021593)) (node (lf 8120901705) (lf 1004406082808283184) (lf 8120901705) (lf 8120901705)) (node (lf 3211535) (lf 6936714443421567451156) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2617319431) (lf 3408207) (lf 846773497706807344) (lf 2617319431)) (node (lf 26940786663461) (lf 8264852997332330070040) (lf 8560226106682844512324) (lf 26940786663461)) (node (lf 8412634141899923931268) (lf 918839882200645690) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876069) (lf 6494001586253917896712) (lf 1876069) (lf 1876069))) (node (node (lf 112709673787525) (lf 864780748853870616) (lf 8560081973902582349860) (lf 112709673787525)) (node (lf 11879669927) (lf 92361929850908) (lf 11879669927) (lf 11879669927)) (node (lf 114912724033677) (lf 1144030862041350228) (lf 114912724033677) (lf 114912724033677)) (node (lf 130307833233612) (lf 1062937482385784844) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 3422724115) (lf 139651063988282) (lf 8707908129171172032550) (lf 3422724115)) (node (lf 3825508373) (lf 819741997224263710) (lf 3825508373) (lf 3825508373)) (node (lf 1728659) (lf 127557510103144) (lf 1728659) (lf 1728659)) (node (lf 16846332141) (lf 7674728317161321299980) (lf 16846332141) (lf 16846332141))) (node (node (lf 10478020865789331144716) (lf 6715371526736136437776) (lf 8707746005082144538672) (lf 10478020865789331144716)) (node (lf 35738222026781) (lf 1008898683561574440) (lf 35738222026781) (lf 35738222026781)) (node (lf 1007643) (lf 116011093688376) (lf 1007643) (lf 1007643)) (node (lf 3473693) (lf 6936768486617095995412) (lf 3473693) (lf 3473693)))) (node (node (node (lf 40134926082057) (lf 3318163) (lf 114359947362360) (lf 40134926082057)) (node (lf 31339370061833) (lf 1008889885857513496) (lf 31339370061833) (lf 31339370061833)) (node (lf 57729796874309) (lf 1144030862041055290) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547845) (lf 6936777487219280986120) (lf 16443547845) (lf 16443547845))) (node (node (lf 113810124972175) (lf 139651063988252) (lf 1044925280483213348) (lf 113810124972175)) (node (lf 12819161231) (lf 123151745122332) (lf 12819161231) (lf 12819161231)) (node (lf 100949364644900102929465414) (lf 116009215295500) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449976881) (lf 6567788564747913576460) (lf 7449976881) (lf 7449976881))) (node (node (lf 954846693886673028) (lf 1144024269602144328) (lf 8707664936990316838954) (lf 954846693886673028)) (node (lf 34638307680279) (lf 7379562407478526738462) (lf 34638307680279) (lf 34638307680279)) (node (lf 729159) (lf 950363985986175012) (lf 729159) (lf 729159)) (node (lf 140204310388927) (lf 6936723447322287325198) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 8191210140627843104910) (lf 819734305072136208) (lf 8707709977384637136946) (lf 8191210140627843104910)) (node (lf 69823216705591) (lf 139646432919596) (lf 69823216705591) (lf 69823216705591)) (node (lf 9224371956932425629850) (lf 950373883738456132) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3195179) (lf 1044916484390191124) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1204363) (lf 3522875) (lf 792723705108496420) (lf 1204363)) (node (lf 352291) (lf 918813496874467344) (lf 1062953972912341048) (lf 352291)) (node (lf 106115691421873) (lf 1144030862041055276) (lf 106115691421873) (lf 106115691421873)) (node (lf 2089183) (lf 6493893499862860808200) (lf 2089183) (lf 2089183))) (node (node (lf 7379454317793767399558) (lf 3424633) (lf 1071984265401319528) (lf 7379454317793767399558)) (node (lf 1400875) (lf 864774699392434200) (lf 1400875) (lf 1400875)) (node (lf 8560226109437932765320) (lf 954868682172563520) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66527500509225) (lf 6051171644292049518604) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10035389090457605750792) (lf 107215269134380) (lf 8781695104366632828964) (lf 10035389090457605750792)) (node (lf 11215908654132547092496) (lf 918844280247222300) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 5436448841) (lf 950352989393338382) (lf 5436448841) (lf 5436448841)) (node (lf 2007157) (lf 7231916387398939181068) (lf 2007157) (lf 2007157))) (node (node (lf 6715326495144419672198) (lf 684626312090026000) (lf 8707800044979138199594) (lf 6715326495144419672198)) (node (lf 31339772715033) (lf 1008898681950535720) (lf 31339772715033) (lf 31339772715033)) (node (lf 2023623) (lf 950367284923760682) (lf 2023623) (lf 2023623)) (node (lf 3482023) (lf 801728704534691860) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9463472261) (lf 3424585) (lf 1044926383753330726) (lf 9463472261)) (node (lf 10847144912192706764834) (lf 900803493189877784) (lf 8560226102284798001212) (lf 10847144912192706764834)) (node (lf 46734412161093) (lf 900819989085880374) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876131) (lf 6125057697579801018376) (lf 1876131) (lf 1876131))) (node (node (lf 7453250302387237781643) (lf 819744752043212816) (lf 7231889378995314442276) (lf 7453250302387237781643)) (node (lf 26941055082509) (lf 1143997876692516888) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928820162573) (lf 954875279242330188) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726059) (lf 8707529812508821061644) (lf 15906726059) (lf 15906726059))) (node (node (lf 114909770817677) (lf 107214598504502) (lf 846767993437749286) (lf 114909770817677)) (node (lf 3825623077) (lf 116556286296092) (lf 3825623077) (lf 3825623077)) (node (lf 114912724066449) (lf 116009483894820) (lf 114912724066449) (lf 114912724066449)) (node (lf 8121131113) (lf 1062926485121597452) (lf 8121131113) (lf 8121131113))) (node (node (lf 972865490711134356) (lf 79172890492944) (lf 1071953475719856176) (lf 972865490711134356)) (node (lf 33539064487979) (lf 864783495485456424) (lf 33539064487979) (lf 33539064487979)) (node (lf 14564368585) (lf 1044957720908464176) (lf 14564368585) (lf 14564368585)) (node (lf 3440913) (lf 8781388850795878055956) (lf 3440913) (lf 3440913)))) (node (node (node (lf 9597689991) (lf 3375445) (lf 1062946279820984368) (lf 9597689991)) (node (lf 31339370061863) (lf 756688304174596120) (lf 8781713156148537688168) (lf 31339370061863)) (node (lf 5302198343) (lf 1144019866924613690) (lf 5302198343) (lf 5302198343)) (node (lf 7852630117) (lf 8560036922513145774088) (lf 7852630117) (lf 7852630117))) (node (node (lf 112159850864778) (lf 1144021517937393688) (lf 801730897383931940) (lf 112159850864778)) (node (lf 12819243175) (lf 900812289282998300) (lf 12819243175) (lf 12819243175)) (node (lf 130306960629957) (lf 116009215262728) (lf 130306960629957) (lf 130306960629957)) (node (lf 8523735119) (lf 6272631652368769122316) (lf 8523735119) (lf 8523735119))) (node (node (lf 12013723795) (lf 918841539252813888) (lf 6936768498711723900970) (lf 12013723795)) (node (lf 7852236837) (lf 1008893184392396830) (lf 7852236837) (lf 7852236837)) (node (lf 102762089264516544363790356) (lf 134154579869812) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443613373) (lf 8707800028486463782924) (lf 16443613373) (lf 16443613373))) (node (node (lf 85837127663780156267462668) (lf 756683910288834576) (lf 8781695110963702595632) (lf 85837127663780156267462668)) (node (lf 4362575917) (lf 864791188308672556) (lf 4362575917) (lf 4362575917)) (node (lf 1810635) (lf 129756532932664) (lf 1810635) (lf 1810635)) (node (lf 3408159) (lf 9002803822876323872788) (lf 3408159) (lf 3408159)))) (node (node (node (lf 79791760605869320014209030) (lf 3490145) (lf 882808891795603516) (lf 79791760605869320014209030)) (node (lf 97318121824421) (lf 7084369463003828371480) (lf 97318121824421) (lf 97318121824421)) (node (lf 99135754527527676485877828) (lf 7527172407557188288576) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449944167) (lf 936823494652919816) (lf 7449944167) (lf 7449944167))) (node (node (lf 10671480967) (lf 878301993499017246) (lf 7010609514903689986084) (lf 10671480967)) (node (lf 855780697633505422) (lf 918834384642424860) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 131405666967695) (lf 950356287794053132) (lf 131405666967695) (lf 131405666967695)) (node (lf 909361) (lf 8560036924712169029644) (lf 909361) (lf 909361))) (node (node (lf 116558434312324) (lf 1008919579315667022) (lf 1044928579018096682) (lf 116558434312324)) (node (lf 93696104730989123407757334) (lf 900806794946347038) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 679959) (lf 1062972118612672548) (lf 679959) (lf 679959)) (node (lf 1148553160883421374) (lf 7674638246268285353998) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 106113677910169) (lf 954842291477364752) (lf 9002866889763781591090) (lf 106113677910169)) (node (lf 12953575607) (lf 954868679756480556) (lf 12953575607) (lf 12953575607)) (node (lf 6510321693) (lf 1062972121565462608) (lf 6510321693) (lf 6510321693)) (node (lf 3506477) (lf 7010609506107596963860) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1597587) (lf 3375425) (lf 855774099891798052) (lf 1597587)) (node (lf 1400995) (lf 8265096187314162008080) (lf 1098992666072973368) (lf 1400995)) (node (lf 106115624304816) (lf 864791188308705334) (lf 106115624304816) (lf 106115624304816)) (node (lf 123709890896033) (lf 6567707497755597504520) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 2885787659) (lf 3539321) (lf 6272640672762163413028) (lf 2885787659)) (node (lf 128654337392778) (lf 900803496411463704) (lf 128654337392778) (lf 128654337392778)) (node (lf 5302231115) (lf 1144019866925072448) (lf 5302231115) (lf 5302231115)) (node (lf 128108541542600) (lf 7674485122781442850828) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 97316511015053) (lf 123158389325868) (lf 9003083054849314373668) (lf 97316511015053)) (node (lf 106114751733905) (lf 109959216431132) (lf 106114751733905) (lf 106114751733905)) (node (lf 5436448785) (lf 950349691261059092) (lf 5436448785) (lf 5436448785)) (node (lf 16443547861) (lf 8781442889593360089100) (lf 16443547861) (lf 16443547861))) (node (node (lf 10330573011789929414664) (lf 8264825971336519286800) (lf 9003074050948594499626) (lf 10330573011789929414664)) (node (lf 4362543129) (lf 7084369471799921393704) (lf 4362543129) (lf 4362543129)) (node (lf 1777753) (lf 1071972721200316458) (lf 1777753) (lf 1777753)) (node (lf 3211529) (lf 1044923084413141012) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10000375941) (lf 3342667) (lf 93469226237994) (lf 10000375941)) (node (lf 11342766215) (lf 1008889885857382424) (lf 8707908141265799938108) (lf 11342766215)) (node (lf 117111747322053) (lf 927841586850152502) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892515) (lf 738665109437841416) (lf 1892515) (lf 1892515))) (node (node (lf 24740957888523) (lf 878307490117713936) (lf 8781415881189735350308) (lf 24740957888523)) (node (lf 59926672416781) (lf 86865311154204) (lf 59926672416781) (lf 59926672416781)) (node (lf 100344827885064449117683724) (lf 1144026463994839116) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16846250155) (lf 765699906978791436) (lf 16846250155) (lf 16846250155))) (node (node (lf 114910844559497) (lf 107215269134394) (lf 7010609516003201613862) (lf 114910844559497)) (node (lf 4094058517) (lf 139646433427484) (lf 4094058517) (lf 4094058517)) (node (lf 941365585509941392) (lf 122606956314666) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 113643491687329514818043960) (lf 7231970430594467725324) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1269787) (lf 6715326490739862650896) (lf 8560136023695180660784) (lf 1269787)) (node (lf 94902964506261946789871642) (lf 900812292504485928) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 14564270233) (lf 122607492333618) (lf 14564270233) (lf 14564270233)) (node (lf 3408153) (lf 6567806583544469602324) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11208351879) (lf 3490133) (lf 855781796473192498) (lf 11208351879)) (node (lf 57728185999399) (lf 756688308335345688) (lf 57728185999399) (lf 57728185999399)) (node (lf 13490512007) (lf 1144024264971190330) (lf 13490512007) (lf 13490512007)) (node (lf 6778560549) (lf 7231889363602151653384) (lf 6778560549) (lf 6778560549))) (node (node (lf 17043571204107) (lf 13086703644) (lf 8560090981101837107236) (lf 17043571204107)) (node (lf 16040583345) (lf 1144006672784883740) (lf 16040583345) (lf 16040583345)) (node (lf 8707854109071898132676) (lf 950362884595482632) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040943823) (lf 6936714439023520940044) (lf 16040943823) (lf 16040943823))) (node (node (lf 1946361877) (lf 1008911880586788928) (lf 8560081977201117233194) (lf 1946361877)) (node (lf 11363716799950966112292) (lf 7822239229252087496734) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 134705007206549) (lf 950356289404665892) (lf 134705007206549) (lf 134705007206549)) (node (lf 137455329968316) (lf 9003056020057410568204) (lf 137455329968316) (lf 137455329968316))) (node (node (lf 10551960982613777399830) (lf 954842291477250064) (lf 846774590507515954) (lf 10551960982613777399830)) (node (lf 1573053) (lf 954863182198259756) (lf 1573053) (lf 1573053)) (node (lf 1827019) (lf 950367286131720252) (lf 1827019) (lf 1827019)) (node (lf 3522847) (lf 7674647256766074994708) (lf 3522847) (lf 3522847)))) (node (node (node (lf 110511187370119) (lf 3309923) (lf 1071960076145508412) (lf 110511187370119)) (node (lf 128104984289447) (lf 7822239225953552613400) (lf 128104984289447) (lf 128104984289447)) (node (lf 99135754527527676485877768) (lf 900825486644019264) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040927463) (lf 7674692286165279014920) (lf 16040927463) (lf 16040927463))) (node (node (lf 9346855575561) (lf 927848736225869854) (lf 8707709969688055742500) (lf 9346855575561)) (node (lf 1071961176731336846) (lf 1144014369366392860) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 8781650092566125297806) (lf 116007872430092) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7315726385) (lf 6936741460621285212172) (lf 7315726385) (lf 7315726385))) (node (node (lf 2080563219) (lf 1144030866671910996) (lf 7231970447087142141994) (lf 2080563219)) (node (lf 855784546461073558) (lf 927828392710619166) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 103367511432038938879508502) (lf 1099000915631702052) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8523817025) (lf 7010609502809062080526) (lf 8523817025) (lf 8523817025))) (node (node (lf 123708011454623) (lf 7379562399781945344016) (lf 9003056040948131495986) (lf 123708011454623)) (node (lf 17114341567) (lf 918844280247222316) (lf 17114341567) (lf 17114341567)) (node (lf 15101305045) (lf 5239505895649074839560) (lf 15101305045) (lf 15101305045)) (node (lf 3424565) (lf 8707709960891962720276) (lf 3424565) (lf 3424565)))))))
set_option maxRecDepth 524288 in
private def p34389 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x218c2bf49cd8e561cbc32645678b72159a429c88f10a520265c68acf10122e3c5ca8b41172227349bd8b97040a29545cc839b0b664dec5cb861303060704308937d17361d140af81a10f7a22a43ea926703ba0f840718b930ee94df63bd8b98a67f01ac0d24b919732081c5c84b95973207fc5c8c785172d2e3e5c88787173120265678b8d17324cfc5a086110382060c9be859f10122e5c2de85b514aa2e541cd816103421ef445487d524ce0fb45c748098b0e160c0e081830c222e643be8b9b0e8a1dcc1f0926710122e3a9bfc16103414df69bd8b9726eb184c98848098fb22264404926b8e4e0e44935533f959e2e645c69375267e2e5c2de85b514aa2e540be839b26f317ec0b093778e364c7299fc5890b0e2e6499f877d10e22e6a9bac61926f22e6c9bb840126ea4dee3c28b98a6ef186499f9376a6f318643c09377a6222e5a9bacb970c4e17642ed87730b3607b29b9c32503794dc60779288a6df1a14351536da4ca00829b5c31d083d4da6035819ea6cf16a4291861ca6cb03c494453638da20bf297bc54925ed1f7e41387dea6c3180429c8624a6bf2264404535d90ea1f0644c87c090e3185c20081ed0bda1dca3a6c8710fa91d2e3a6874b0c994d6e01f816d002e03629acc5490acd4d5e21f8562a6ab15242b1487790f221da9a9c6b125c14d460aa832ca69f070c1e781d2a69b074c9a5d3130f7d4c360e0817b261a077a9a4d27d034102660bd9328812f025c0028098a68f1d149a2c6030ec14d0e33086a2a6831b74371864ca67f1e2c5c84b938dca2e4a99ec16726314cee0b093198a8e4c6299cc6170e8a1dca99bc38f06e921c64548870a66b18641fc9333832607b2998c8790fa2074a98ec5a70a8e4c72997c8791049229e45488a6a65b03fc0e8532b88b6126a994c61107ca07140ef5327863a1092992c32506c14c8e240885990b2229441a532182ce074a42dc89910b54c7e45288aaa63b15640d0931b90b222943df53198ab2216c44c87cd03a54c5e33f8770a62b21e43ee5313914a1f2a988c6030c4d4c3e0e0926f261b074c985c7d511521f2295bc613256d4c262d6861ca60f07240f653058c0a10fc2b247e380e61f8c450879ca6071a2c344859ca6031cc43b94061843a1a2c03052ff8c8219140ac8332a5fb00fc06c52fb8cc61a82970c6610d9d206e10f881a9ce7047c0684e239c464b847394e8f8d6e206e054829e81b719a43b040d781ae001c06d47f19036222c3f84e778cc21a1413f86a09c4739dc95d8e47069e0d447118e8f1113088444447998b0a161c3cc52f98e8a1d8297bc5ff0acd4bd62f7926509920362416c86f10594bce06c84dd899613742f74e5584aa3952978c15525df00fc0b646c98d561b22976c6810c994bae22f8020a5d310a42a9843aa5cf16dc2ce52e58cc21a82971c0470ac205d2970d2bb1c8e0cdc73b406180c2092a3d4c8a30f514b7e33392cca5bb18243b0478d8f1a000a3c7c78f000549863ad875324c9114e21784db08a51f1e214865d0aa610f23cdc21b24c11d9e3cd87c68ebf1d7c2ec8766a5b710bc22952d980c2167296bc21b008208b296ac671045f086c11752bd84364af2444c15525851e563ca8888a5a722843f152d18d661ad42f742498c9a0084124864d00421ccc0cac195070d08ce10d86710e1e08cc0048330a577086c95d52cf8fca1fbe45187eea59b086c11952b984364ae2965c42f009219cc22752c9885e01243398450a58f086c333822e8fdb22843f652c58d6e1b3a273c60909cd4b0e3878332a583086c024867304611f8644887e0a57f1b0405a829ea5774aec7118e7706720d4c7398e8f257b19c43878333001208ca95dc045046618cc3388e771d1e0cec739815506654ae6196832f001218cc11952b78bfe16d431252b5842e014c11c52b38f664ac645487d4a55f199434f525d8cd61d7292dc70f0e41283650685250a2e4972506d25b24ba1424506525b8a3e1454650489ba4b6226c3759258a4b7226c92d525d942614345054b49809e19e411c489d97321a54601489b8df61bc492e47c585260a2c333869e8f33184c31087710bd213ea353c6a716921a4c5bb4797913622743cb879910721f1423f857b03454ab64478838a557184c2dd853b0c491a9e34a869116951a96353862f0d494aa630985490b6a1672953c25b049e3922952c6130a56128c27e52878c2a4a1a109c2150426085c84f52a381520342683cd071a121672950c6bb0dcd4a7e93b81f3093b07240104497893a161424b46bb8d761ae42f7529d8b7e06e294dc5bf03754a664528858a52f17ec2ab81d1252b216c44c87cca52717dc0e8861d25231f2c4528872a51f127c25e528d8956140a945c5bb0c2614bc94285d70c454a2630a845b094614a427e528788b61402942c45b0c2614bc27e52838c2614d43008622a503393c732825f1cd549fe0d2927d8faa22a43de527b8fba21e445741bd83860f4c1e141b3837a16240d9527981660a7a93bc18d038e07ca93ac6630d3d49ce36592718d9a1932937c61103821702936c38b07c649ae19283748b830fa4933456d8a8e15b42e08558a4d349a41cf838f186549a654b838b1505499e0c181dea4cb029c05585eea4c719143189261808a08ca92fc155066108a610982289dc73b8c01780291c193b8e77180251c89) (ReplayFast.packedGroup 6 0x18440ee41e38c22078a3b6c60f0ed913d630684f489df183427744f38c1a13ca3fcc8270ff1205e41388169007209c40147d190f21f4222cc89108b11e8644887a090cb228c432478f91461e3a415c8a31055211e44788468feb223c3fa47b9911e1ee2418c8991061210e44c88968fff22643ff483d914a210a3fec8a50ff92076454883c901f22a44074793903a1e4a434c81d1119219e40e8886905f207441747b190de1ec23d1c86f0f452036445880c8f1b22843c6462d90fe18b2432c87d0c59174643685d0907f21ac2e8483d90d217422bfc8670afd20c6432857e894320f42504793907e128222cc83108b1000e3c980028477085411d53eb8306077e30881dea7d316b430ec60b0c394f9e00b8332a6af16dc3029356a72f061c0f645c18c2217029b0c607272d4c5e30b9316a6a3184c9b053078c324c1a988c22126a11f1e30b9310806700cc3e353e58ce2496a961c22125854a3630a928c889710bc2254451885e114238ac54d0e2949e610f92788463086c118422d843608b2125c21d049518a630986288c4f184c31346258c261892311c6130c4515ae2a4856a8acb15242b245698a9215a2256c43309591136217844c889f10bc22744fd8c2a13f2315c6130c5511962188464853f087c14f44ff8c2a13fa27dc61509f5140630a85008a07185428147798c2e1de23b8c6170ee11dd630b87749c8f4aec723433384420cca198c22106610cb6110832c865f0884197525f8442497a0f8c61903e107ae30c81ea83db18640f641ef8c3207ba3b9c6170ee51dde30b8776a74716ec9d14e8f843e3a3a95fc21f257d4a0e2dd9282a4ef186493b53e38326100c0f9c61903e54f860ee85cd09e14c262d6860b034a4d7498453df8946138a9eec03701214f6e09e8096a7b318ec35053978a921c7c9cb53178e5e4c5a9ebc7250e4e2ff45eb93d58e8a4c029e9ce0b1de609847a153c986a60d6c87353af97221f5a5ccc1b7037605a45cc53ab8aa636e29d1c6130c0214d431253a1906a1efc0cf857b02f611fc5a985252755212643c8848a73f216423b534fa6f61cfa997d34d03390e4e25186010a56137a187d32f072620e440493c927aa0c3c9a78787183216ec2da93a2a69f1e1c538430f90722024188932f07264f4c30b878714e2306430193110c460c3c104853b027a05043528c03113a01bc735430fa65e30640fe8321061d2e3e308817b03bd0c3e9978c19101220e41c993c903fa0c3c4f047d58bf605849a7439390720e4c2de93a087274f4c3a28617107220243ea83ab07251f5641c93d7079e4f4c3c587450c2e2024188939f262207e49d783e5082a207c45487d524de1e1c30b8b8ea7af20e49eac78717d94f4e41c93d18f061e1c60e53cf8e921d1c32653bd8a5a137a997c78b107120de44c88368fbb1f749978414a75b4f0420a47d3904e1f4a9d1cc03182a01bc9cdc5fb02c206749a5934ea63f0f243b0439387262e3e5c78be28f971f2c4394811a63e2042940c74307de4dca41cc80917f64e6c53283af0f0a2fe43018693277a2ff43a2883916a64e8c4ee832125020c4c2dd93aca747184c0fe86270b0e10243b947cb914a1f2c9c6539ba7362d4c5fd8be7038620243c28bf90c26180c34985bd0c4e188c101850513ba0c4c9de8bfd0e8a4f445fa80e327462fc49418bf30bfa4e943da88a50f96210c9e753a380da4e8a9e8c80913ba0c4c190852f0a561a945f980d7018a3c6a5c7c731171d4e6e9cd93a917f14f3e062849f03aa13041e486c50ec54f361ef8760a60318642039300a797033c01045578a8e155a2b1c0c503a9110e2b1935708861b3a9e4c3ab075229c29e3c5fb26fd4f069898820a76b1ac44e653a3a746045c41b88990f6d20e6532817b038218440ed85b3276a1ef43e188a9111e1f5441c81df07c229942d986930c06184c9e085870ee64f163bd8bfca7870f240e953c194ca184c31386230412141429d853317e22fd403793bf88ae11fa940c80913ba0c4c19091b30d4a4a0c9408bf2a77b1dec5fd53898bfa4e2298cc5fb26311e46001886f0f214eee0bd81a08acf15243038566a773031460553b793b603145ed52678c220fcc93353b582f60ebc9ca53b3a6261ed29d8d2ad0f85217e43c885ea75f2d643c38b528f77209c3dd484d91522132187c809061e4eb42dd928301ae3c44062878718114eb640480971cca01a40368a66834f00dc068419d834e15cc0ce53ab83fa27729d4c603159f184c0fc8acea36f1dac8db53a78a8e16940b3871b0bf615629abc54926ad4e96062850b02294c162a49304a7471a5c2d7806d08ae143c23f53a18f164e7e3c38c18a73b2fe49cdc78517f54e66304875ca72f110c2b1539582be06829bfc15f26394df62d3937ea503035c0628f10973744b413a9280971f10143b9480990124df45cd83fb171d4e4e9a581a0a7231c5c3b0538f8d2211fa9c6c1c307a6057c0e9538b8b32165c1c15389818a07429c3c4a30bdd0e060b385fb0e364c621bfc37f0b360e029c2c73126714e0e0c585b9036d4cce3098ace8ba7176c2e99332a703022c94d537ba53222525ccc08300f600821fdc6170e8a1cc41fd8772972f16fc0db4b9586ea0f0c5c9c807172322944084b8d8a8e10dc2aa4805915220125a0c32523c12b3e2de862694ab1b744e648639152)) (q (ReplayFast.packedGroup 6 0x127c071946902f215ec94e84f102b650f6a1e884ea8d3147c24f80e303ba1f5c3ed883d10a6130437584f28c2311f49ce8ae503f22d4c0e08611040627742de86012506188c5f885050a562fd422b80e317f616bc3bd8bfd0e8a51a4391873117ae060c5cc81dd10621f6c2e4885309e151a63b887730da20f84a3484f4a8df0704933546d8382077a232c4650b39502e071940aa8d715549cf84c2a8d321543ef81e0a87f1f24958884d274b50fc0ee46efa74a1bbc26054038a8e18440c192670fae500c3ec5467894e1392a32c04d0005518e05280d0a8c3165c24d545f8d0649d2a2ec18b0375516e22d84faa8b307040e95457893e2072a2ac59b036d514e021866f08a1514622b929e81ef114433584e281e703cc07b8020a89f1cec839474d8e9a1872a26c0890365512e04481baa8931d04362875c8f271e4c00154478ce64b6aa22c5930e8217baa21c59b037550d6a1a8556a88321cc30e543f8af613c2a1ac435093150b61f681c527d550862e681dc94cb116c2a044f98d621b3a23ed39d09f211f44ee8a650a4a147c5f893a317e529969ce84f90c0650b427c939d17f6180ca1a8a6508fa27745728bf702c250fc5f8806b0d224c8c5f986290a562fd422b847f106a20ec94c8767284150fe27c939d0c064e82a1ed31303a150ee3a294398e6210143b9543782fa0e6c9be4407880e07b2a1aca650b662fea991c4370bf24c8c2ab543387e22e3aa18c043089d50be4488294a85b16d4313542582f6038c0cf94158f822e62a09c0a501a94fb62cd81eca78b115c07193c517314f5e9f68558a78b20dc23f53a18b76189a5f3c43502b61592421c5e909c9187e01e809289f3504c282847d13ba299427c861f0c4250945f98bfb0b664f145fb941527ae2b942fe80c502be2f9c3e687cf2626210c423942d17ea14bc5f8806b0d224e82a16c5b3093e4a3c260843526aa1c5c1d386fb0e7d4f165328bfb0b6650945f9847d13ba17e457280c502c22f9c3e6885b0aae156421b871717e250945f9941309f214bc5fa849f14ca2b940b0847d13ba03142fc8bfb0c3e14149e287450ec21d741e486c503b250ae2609429908e1f3aa13c74508121dca5f3c1d103862f9aa12d41309f2141423e89dd14ca14d42958bf117ea01ac2d8845717f61a4423f883b0ece2b94a11c15f074e0672a10c1610bf64cf699e819c911f05ec071888ea83f024ca0ec01102d9506e3b9877107c21b440f184f310a61f6aa0cc1632639505e9e785eea82b11f4104541394ca13e43018bfb0b6611f44ee8ae504121dec9b3862317fa2fdc2dd87450bf605845f8930100d61a445eb93a102fa0e6c5f39313263a070c38b931fa63e074aa08c5cd0979501601f80d08aff15fc956847ea7e7005c0b653e1806e138242cc8590aa92e663ec8851111d13e623e8210895b1aec27c84ac913305f41cd81a4907300f4226447d973214149ce93fd08fa2fcc9ce8ae50bfa29940fe8b5302f62e6428288390a2e2fc40468bfb0b66057c44c940488fb4e745cc85050c0218a4532939d03fa2d4c0bd8ae50c022e64282941117ea128ca098bf10b622fec34893e100ca048c09792a509c2115421a847d1076057c3b3819ea7c32e64282939d17f64fcc9f05413a5064e72a08d39d173214349418bf0a7e729942d9939d03fa2d4c0bd8ae51732141441c85fb27e6058444c819ea81f05ec0e081dca81b1d4c2f7540b83a2502698581dca7f310dc2ab84bb273f211c42e52938bf24e7a5cccb99273a4fe429c8bf30a762fc42998bf514ca16c45fd86912526115c57285fd28124e7e21b939f0aad50265fb94078b6a4dd2a02c3a703414e3e22b938e915b20c4456876ca8074a64418846b0aad4fe653293f9074e2feaa00c66f089d4ffe25184faa7fb180c31453fb8b9a13c29fccb9920dd4fde42c8478973329945fd83a717312fe6362875e97332fe45728a6517f616cc5cc81fd0a7214ec2998b5317e62fc45fa81c102f6127c22b815f03421ef4958884d03be13bc1f086d10dae2ff49fac7450ee918b63c8862c97f329945fd83a717f22b949fa8bfb27c207f45a98a6502f616cc0d287bf25324e9a5fcca6517f62fe41d38a6515ca4a5c43a87c127ea057c0ce53f595ca2fec5cc81fd16a64f849f9ca6502f6019441c85fb02c222641d3937ca7e3180c9f7c5bb0c4522660e087bd0f7e4ac49898898973329945728bf9252e21cc98985f717314e562d993948dd31ba427753eda636067a9f4c23d05fd4f869b38bf6848708f41c34195848606529e4c0a901b14d9e2ff85b50c454cf639c8558a6771af414f530d809219cc96652a78e8a1dc294fc49f09dd4a5e2fb93e8a527057c5724b99a71a2f9a5a4c60726a922a611e837e913307740e880dd01722262452c4c50bdd228e300862291431b5c27748998636051244bd3cf0ee120e641c8ae4912300e401e8564911f18349f0488d8b722e62221c5490885222e2fd933c910f1844986487f8bf64cea3cbc5b10f2d21f630c929e90f3151c94b460b8c164a4a437c359279121b6305936690d70964953482784c22d220f0c61103c108d610a82348473085411c4237842a08da14cc21705310a6e10b829a887310a421c443b885210ea21ec4290879156e2a3855a89e3183427845598a8e15622aac5470aa9079630881e483bb) (q (ReplayFast.packedGroup 6 0x301e1f6926a9803060c9a493ea93bb115c4ee4bfb8ab22fe6240836097df2bac5f4cf210556458a3f0c7e10f552f762c4862697b32f645f28bdd22ae0b0477c4be585420adc15a8efe97bb0aa41558f1297b32bb48638ed9055e42b2576caed1dae0aec8594b9385420ae415a918496ab0aa415691c095db0a941518ede95d70a8415b8f0c94df1b4c34f863b0e4129b68e28f21055e458a535c04514d319c49664a6787da417a44ac77b18e5123638d8c4088db16ac24644698a8e11a442b88612532218c3b38895034611b439f4a4f8efa293a4efc17b26922e3a456c7470ec5224e03593088adb17e424f92930df64fe22adc457115911ae3bd8ab088d3151c2b6855b08d6068c3de876710c6227c234446b88d611cc43188930e7d27760359424937b060c0be8a50891b16942d98aac89071234241859c93531a0c340859c932717cc2ac48f387a24c92478caaf0b5a332a457c17b26911fee33887208dc31b4c9e746d58bf213049cf85588da7198c9ee467d8cda4b32316c4370aad12c60bd8b628903217c400437582fa0c941f7872925022e4c1ba44598fde1fea215ce951c2a042c7b4417782be2baa0b8c7d1102902ee0bb800902e1028628e80c50c1501464d481790176014453680a117be0fec60b877b1829028630181ff16aa05ec10389df014230042d8806b03fe2d5460a8be9113249f4a1640a1838216ec9418623180e14bc2fe80c528d23032028c179017607fc10389a900a21dec5388b590b4e058430185fb02f627845f686d50c22300c05087d880a301441fd81ff040e29cc4f18b5b01821c6c60e432787ee107a060c17b0382169c0b085fb27ae156442b886125621f4c99681dc81431f049b440558e2e2fe2028c1ff00a2291c5318183040e264c30185fb14e2169402a8a670d224e9c38d937b090101560e085bb2506188c534852f018a51a4535405183fe081c2d380c10ef601445a789bd16a2070c02a83d310fd01565a888f311e2169c02a40518c062f8c0bd81c10c1e169c0b085fb0a8e1ca41f99267110e1f5c3ec93150fbe0f2498992990f8220c445781d10ab2155c0cf842b0e2e500c02887610e8217443b680a109621162060c1610bf607fc0608b4f02fa2d641cd93768183169c0b086030bf6081c0e0817b0cfa03041938be50c5a1d145ec806b27ae1c5c39c876107924cba193c17b038205842fd839b286e4c743de87bf0e2e4ac4989942d03a62fbc1e492f8818305842fd80c1064e278c98e87bf0e8a1b82316c17b038216ec311862d0a5e07443698bdc8dc31c5c989931e8cfb05ec2d381610c0617ec33e8be30daa300c035819f0f7a4ac4a168bec8dab07042dd92830c46302429780c52816303a369c0e3281119f610389e08c5b4edc30092830c462f64282852b00d62f7422b9424817702ec9c88c12817705e405d83fb09434e745fd8c1888fb0c644ee44598dae1b5436984590941000e4178002861f010406840bb861e26a405d8a6f0f0a29c205dc17908fa07ec31680c1283205842fd8785273a149c491892117c61d142009339145e05f41cb87750b0e165c395887310ea02ec40492990f8215640cf871700d61d7c60186b10dc118b60b085fb0c5a2f8460c817d26ed18b63c28be313c205f42938aec88fb05e410580fd08fa18b433e941997c20e6c60c467d8f0a0e3c5f1462d82c217ec0d0931d0f7a1efc3e0871725624c4c43a862d16ae07045c781d307c20f249b5462d8f0a18b45ac83c928b118b630e8785273a146c3a292dd18110dde057802086530204010432793b650dc4f040bb90ea1f04439931302c217ec1e481d3038602ea060c9db0736278205dcbed286e2f5202ac38f07de1d0c0e187290c1e05f40b085fb0a8e06843de87bf100a229c431931325320dd41bb876d03a2155c193832900aa19f436980c10176197431653dd8cc21d7a9aec31f083d2bbe2eb862295db06849ae8a2e95d70e3c0d04ae980b24f72573c4330bdd11a6234873e945f17cc30e49a982f22bbc10381ff13522aec5178aed0b4e2bc45748ae700d62baca0c8ae095d722643de92b1285a2b8a574caf10c0607fc55d8207135216ec94186230a0a14bc57580e315d250661fd8bfc95d32b841cd8ae917fb1dec5794ae995d2127c2fc817b0e8a506c3958bfd0e2e50625fecae10ec21064571832f07da2d02577cbfd15dd4e763c2878118394e463c28c149837166c0f94bfd8f0a2bc25fdc77b18352fde02092cc97eb0c6411e828c8dc32fc43704bf380ca0a2a5f8c69b0d3a19325ebc23f05152d4e334872095cb1ac432649dd847a0a4a48bc319083d2456071942109e51b86032819b28691b6e07181dc8c230714a19447d82fa05ec4ed81fb169d0c3e1878a6d0b5a304a187c5a70b4229ba0bcd39d08fa16f49ba939d08fa080c4ee8ae50c222fcc06280d703f22d4c2de8915122e147c301862302f22fc429f8bfb0ef616bc3488bfd0e8a0c3c5fb84f10e3a1c7c2aa87710e5e1cc493a8bd707223cd22aac6e10db61932278d35926aa1d740b5844f8cd6113a240c72707221cfa187c7450bfa070421b887902b60c3c3eb883508ee12042bd806503be06e41f0859b0ee50c3e989929903aa15541e4939082f311f49ce85bd0c06188c308820315ca0c3c4ee8bf30a3e03142fe81f916a60704297808f17ea) (ReplayFast.packedGroup 6 0x1efc98981cea52341ac00d9480a05f4a440ea4f29a0d62d7a761c08b0e8a1dd41fd878515fa2f8c61485f7061a27bc10086e5150630fc2d6938d0a2206d6989944081175294761902f1e52022c99c858726ea1d143ba83fb084a0b54a5b8225074a529ca5c83b9216206d41178671010a52c48bd54b9a1d208bc87481b50ce20214a589218a96f1e145d054b58f0a24c2a59d3a702ce21844018362a23b430488e82a721a952c63c2848ca95f3bb488e82bf21a952b695f86bd293f49e42f740858c0e161c10d947b259a18c431a906a80fb021403e8020a0d7181c3a289cd0e3e527c3ae4ec39e520e4404587450eea1094761906aa0a30ab47d0502f9e524ce42c39375205e527281ac261214140be79483fb2672161c9ba808b064a528a794c08b07f63ca45f6832517c53ca61fd87450eea4ce42cd808b1e52414481a81f105e60b8498e902f13f541461929034a05f0c34828836d205d40d661481f105da0b8498e89ef061a41441dc903a9e530fec04593390b0e4dd453387450eea301c7949034a9572c241928afca06b1dd421283c9180e52ac835903515062bf419c85f7110d40d6835836905b640d2a55d4ab1d862a0c57e8c2909622002a55c36715060e8c18c8ba29e530f242cd8587084a06ec0db815b00723ca4614939127ba0ee416a831905b640b480a903f04a22e8a9eed06b066e407a9c8c28304593ca61928183161217dc0e094590f924ac40ef83671d870db416d9030980f4f745b14a6798e20c94623408b8e8a1dd404582d50849201e0e28c0707da201a045d33907f61c442cd87450eea022c2128ec314ce0b840f84ec387f61c4479494a51d854cc69989391055a0aac7965391a1c20acc76d4ec3a0ca40f415682b320324b5c7615331a2de42bc1628efaa5f729c45788bed18322f8c89ac17d100316b49c8436186c24cc44004399873244d48d482a121c144d615382ad21853f8600b8174873345bc8a982b9215d022e3a2877501160b6c21241b58b36161c116803b008a06d2045cfe1294a3ca499c858726ea0fec388872f0b3606ec0db94ad20b6022c39e873923fa4bec901408b807208b40458399055a2024135825122690e6639e90de811700e411686a50d42022c9b08175002e03441cc82b3055a3b6a1ccc8090732528a7f0d4a51e520fec38893390e5e1caca5580bb1fc2479ca5794b10cc61bec8f24fe187f61c4405d93390e5e1caca5794b10cc619c47f054b1a3fe199ca5054af8e421a848ff54ada2ca1cf439c916d25f645c2a55d4a51e520fec388905b0e8a181c3ae871f045e0fec99c87110e5e1dd436e86a1291252540b68fe18e7a437c1a78fe0a903161ca449495139a0054a4054a9a4ca50d406854a78f0a309aa51c78517c13ca61fd8f290e2240f2794c75b0eae1d143ba86b12672161c9ba83fb0e221cbc2cd8425294a523497291ff063a0b8437281f114ce3ca4a4486cf292a5284a51816d02ea004c0dd844301293ca62cb85870cd61b3406b85410926283479482ab21b9529618c8424a9471ac4397872b0b0e1b344799495085e4d540ba54a1a942528c87283531f55528e1a8834f1fcd52868f48fd906b6435a8ffd4a123fe1ce48f254a18e7a1cdc8f44f2b9e461cf4795549f8b0e51d49aa866b29295266a4c8edb05423c3aa4ec78517d5526e2d2838094cf2fb45f18a6716b1526615582a52185525e26e80d1263a072aa4ac01d003e2732a49cefb22a6524615b90aea91f1a4c935548d8cda08baa45c03f02e95226005800d1399201e4038b91077d521e2fe80c903ad07665f580c313f1073e0e785c703b152163408734a907149c28d899aa90305b4010842f0ac91d2e3ba87770e5e1d2aa3fc043282551f6022856aa8f7011402485648b93172427754798b6a17fca3ad35528ea4d62388c32f0e261c443b95477a6b24d540aa9475808e05b2a39c4ab004151c62f581f2a60b16dc982546b8b6e126aa34c6390d3d50d601f80430ac950ce9e78762a8431984147449d831a07c40f781910939506e020867ca8331d2ca05c773112729543ba45238a46224aa04c5e909bd500e2c4859909311ebe21c882b0f5d03ae23180eb09f94fe615c90b4a7db1df4521505d8c821c82606d05d181a0d0c19f901ca0bb3e5c82e83552031071e9d783c2831b071c0c681eca7bb0c945b553d78542468a405c3ed0306301c0e2880b262a07929e3d3c703063854546937918d54f1e5408c41091a05ec9e352718eba23ce35892708903156424088f280ab16842fd851d018a187430588730b9a20f494c84c100aa15625fcd3a702ce0f4c1928bf8a76f0adc1628fd2a73b1e8c44253938efa31aa9c8c15f0bee4dfe9c9938ca6f7127c27953778efa31129a7c77b15694d263bd8a269c2b301c70a942ca65b180c5a944b182fa12c25a9d3390e8a1cac3b08b530ec54c969928b3702c62902992c15f02ce2aba450c517093e115c45046e98a2e127c37493f89ed318047b44c0182c2169c0e08c00a63f14cc314531d87fa4c2607681f090e34c2431385870b1221c2984c5db0bb210049f692f988021dca93ec5bb0a7618aa2bfc60d08ae15fa935c5a5269e1562933c5fb02fa4dfa5c7c1c1171d3da629c8628913316cc0358898980f060c6034e958c821b3a70ad3151015304e2fc843728d530367cd833d1f21)))) (q (q (ReplayFast.packedGroup 6 0x1d143ba8617116e0dac83581fb22463ca489780d70c124994777800b01a13ca6397872b0b36448410e82f303e607247778efb056e0afc857913d22dd3bbe06b80d1001a01044798398916f16343a286171dde22dc92e91689ddf0a8415390db227a47d22d4c6dd010a0dbc246808b083a0fec38893390b1a166c2c387450eea185c0fb8201040a23dc2d4912f116e0dac7948efb05ce3bba45bcf2722d20afca56875b23e916a65f68af116b2278460c838d0386060c1f685f710123c9c08592711ce216a40478c028dbb02141b7848d011610741fd87110dba2fb41c7832514e246940fb83ed16b11b76042836f091a022c20e933907f622dc0fb84b10db93dce989852710e64a5a36ec711234a0dac893821d0e8a1dd436e891301764c947e548b7810a0dbc246808b083a0fec38893390b1a166c2c387450c2e22dc8d28f7320d70e3c54783ed14a13dce10088f71e1e3ca652a83ed159629f606189c894ab2c2406189fa916f02141b7848d01160f241fd94ab06ce301c0e093eb0fae4c4c45b820514ce17dc19c9458916f1234042836f09630c941c78a8e810b0dbc246808b083a0fec38893390b36161c3a28775096202148d091b129560db4894821d05e63dcc45b8c0707da252c37286dd18d227340718ec313f631b4100816714a922de20e8f7323420f240ff81fb03ee448c0f98a67121e06fc2fb8a8f13f616b40af932f0186041c30544b197da0c948f083ed16b207fc0fb92fa810b123404583fb0e224ce4395858d0b36161c3a287750c2e102c45b8a7d06da12c40fd81f72246021479480d70c1252a4835408587720212794cefd056e0afc858913d1e51448e35e927905da07ca258d3390e8a1dd40458a7d0c2e16341fd8711116e0dbc246840b180e12c41008205224529f653e91752276497635e881a89630fb425851238b1a166c2c387450c2e082c47b913b07da0c344fd436f891a022c20e83fb0e224ce42c6859b0b0e1d143ba861706de07dc100820511ee0e4492e9291116e0c94891913b9e660adc15f93c6a2470db489d91231dfa0a841538edd227a3cda9e3d0e9227a485a948d49d16820fb43c28b56a4e30404087874d03b949763888f1123420c9489dd13b0f0a076289dc785160d44be15382a5293244f479648f781ae182493280d1006e00fc0dc48b991720a8415382a51dc244f47a548b9a31e3c043ab82bf23190dbe246839106de123404583fb0e224ce43a28775081622e425888f6a2471af440d82e71de13ca68bc82e7227522de46491650d7a206ca568f230eb644ba258c4b1010a2324794408586da448c45b82a1054e0a9404290f10d621d5c48990f501760d1c7d64085810a02ec89e8f371fe201041a392cd0ce2489289ec6b10cda52249665123843a086c48882a1214912c6258821d043e448c1b6916489631cac2589165116e41ac042891321621ac415c9178a0d702ec7e08347068645ec3fd90b0896316343a286170d7a206ca56891305ce1d6c3ac8051017641ac1b684b0a25f0afc8f3506ba25e44f41a38fba91ef41ac8ba821f11ed41ae3a2877514fa3ca648888b694fb0a8415382a514c743a490b941b1e6523de2c687450eea185c35e881b295a244c799875b00a20afc90b48b986de1234045841d07f61c4499c858d0e8a1dd420588b9064a23da496c2b92161244e2c387450c0e3b0c94848f78b0e1d142059165119201443038ec3010a1cbc2c386dd292a52240b694750aca10bc4e6821d21ae44bc1278809051a0a2c245927491930a8415382a521ae479ca0d8f2291731d143ba86170d7a206ca5686070eb6014419284b1a3ce0afc791436f891a022c20e83fb0e220f243a287752672102c1b784b1234246c4487836d05ce44a2258c39109190dbe1c887110e8a1dd48d091b106da0dbc894821d09620b9c8aa44b1916e12c451988df0dba41ac05d8b0502c63f32258c4b1119a1b7483580bb1516059c7e648b780a2244c45c44b18b66057c0d08fcd0f7e02ec9898085039e0aac862448d811610741e493390b1a161c3a2877507f6185c45b8a63091a08140ff86030c46081ca5685050962232457a89e514ea030c1d3815f1e223f34465d265280923263a2877509621c4448783a714620e9c4ca81c301861b9436e892d11ee07540e785fb02be29fc46488cb20d523de3e687cf10b61ee49d3811501c623d447b8f28925b29f4497892d074e057c8358a5581763f32258c6d115fa2a0c5b184b113de057c06181cf0f924ac442689150dca30fa246c3fb07924ce4397872b0b0e1d143ba848d15fa311c49a8c29126e070c4998c431d862952499c5f7126e24d42d081672632074c38b931310e6187428d8c3b0c1249c2246c3fb0e8a1dd499c8785184e0f242c3874515f6070c24689331d87181c38f925d26a924ce499893114a92f568e483b9235912362468c410b4a222a531c3fb17c6528c1fd8bd517c622dc045841d0e224ce42c687450eea185c102860314c652b41d3890fa34246c41dc9154916f022c3a2877526720fec2058ec3116e243c5f0890d040a014445cc6dd20d522de1fd830d116e311c498893315f627b436e820103f641ac5408b61074e4f1a45bc3fb040a07fc1038995137e22e445b89ab13de0e9c2d9815f27761b743df906b25324e9c4f55441874e16cc0af93bb0186) (ReplayFast.packedGroup 6 0x1d1445a808b267218d43ba836f010a22d4045800d0c6a015448b823080ab021445a808b001a006c02a842101a204d420f4055810a22d40459339003e015439583fb12220cc491349118c2e22d40458433267216343a285ef116a022c491801f00364ce42c389110f0a247a488d37503fe072a45cc6070c124b6a45ac8b5010a22e49ae892100aa021499c872f1606202434990de9173087c04282210c8a086c00e800b003218dc02a93390b1a166c3a28617244e23643b186cf117204d4a4b48d98016006430480d8916b021499c872f116a2f7c58148b5843e0214110821b00aa244410f821b001600641108055010a246406a9227116a248448d88d9018a3caa48cc21f0436088402a808523e6489c490869112324a0c3c2891ca3e7002c00c80d0a1bf087c110821b1223437c8f691f322da0aa41da891081170214045841ea3f319ac337875ea06b1a4c56b4e4f8d222b5a71bce4f04ce096c1398e369c9f40d413682551c9d40d681a8e3aa27743541608f20a26744cc8c190fd054246fa899d13305460ad485d5133a19e0aa48af4b5396a643f47a182b7237d2d4e5a98f1b056a3b9a5a9c2c10576433a36ec78515f5022e3a2808511262d4c04586dc96a7182436687628117224c04587452672161c761808522761082479ce31206e094c812489d90121a4c44e46dd8dba224c04588f3010a1d1499c85871d861b4c02a85970eea4cb4899866f0ce22d4a899c7452672161c7618085265a1b4c02a85970eea1d7c336866b16a71b9418c85411012124c506913323f2095486e48f3a6721cac1fd832e8117224c99c872f0e561d143ba808b11e62d4c914c31d01ad2d4e042808b0cda2d4c02a83fb0e22489e913922922ce0b0477d522985520aac7925227a15e43641578eda9dcb3b9487d82ab1e813b9615782a91dc9462e8c08f05058242e2045c055010a1d143ba83fb0ebe19c404582d50e224cc2045c31d0115224e99c8745112512c68c584b11dfe0ab476f44b1856612c28c5cf4521fe0aac8c2513da27a0abc16090bca27b3c241548ee8a277102c1008050a25f0acc91c46dd8e8a1dd416d86dca247047c09c84fc97bf021448b4bdb84aa096c86349db877242b21b7c21f0d7a0dbc14f4933835a02422f8c66d291208c2246c66d04610dbe00d89cc80ab02141b786090c06181c2ed848d26721cbc395859b0e8a1dd41fd840b0be2108420f831f00a2449c499912315c2276c5ed8bdf00aa2f82891c325293941ae39e8f308be341ac04293390e5e0fec58185f1160a0c9489183d329561a4c5685123a24617c4042906b26721cbc5818b05064a12341fd8be30e7a4812891c5f1010a41ac99c872f16062c14192848d07f60ee41d98be3010a2e7639e9172960b2c141dc83b323052c1691483b7231517c61b78603173a2c142f84b9d891a2fb22f8d3390e5e02141b786030c0e17c439183fb22460e441d28b9ca2472c0c891920aa24f07dc0f65123a2461c6c19f926aa2471e14635506b810a2d4c20f493394ce301ca5581c120d60c941e98933188541ae63189fb00aa31b25a9c74505aa1dd2489c3d31115241e062811886df021499c87450eea1d8c358858716a63b0ca4a858d0c2e241c1b78913003610cc2f781cb03ee1082483c48d07f6241a486d4b51269241e486832512211b76042841e891b021499c858d0b0e1d143ba86170dba2d4c3b18ec30d6244f4a44949520d6123418e88b988462f640fd926503964bca246c6dd20d64ce43a28775010a1d8c89e808b091a241c45c90b326721d143ba8085091a1b743b1913d0116241c45c906b22430cdc8b9506b8e8a1dd404287630d62087c14f801b06dd241e1d983b7120e0ad41608f1505aa3c02483cee1216a0aec16a90c8891b1b74483836f091a3dfe1ee88dc891b123436e83fb120e0dbc49283910e8a1dd499c80850ec644f4045821f17b2439c794c225063224124fac52b0c45241e36e8745010a1dd499c8763227a1ac4045848d07f6006c493829f07222f644fa90e7044a0c6448349f587ba237a47bc20526e91fee47b80c9018627d236ecf2901161fec36e8603091a02141fd8785184e2c1c1c881d91e6101560b380549e5302149b54ef58e3652ca582c6930f0a2e9a581c6d30d411fee36e86070be2123404293390e461fec20f831f07ba0d0419f8335160a523c56947fb8dba182430393390e56022c5818341067a0cd479d87fb1db93bbe75f82a91d752c0e1ee88f7935a031c58146dd810a107c3048603010a1d143ba933907f60b5418e808b07a21b9417082db0a821b7445c917d06da449245cc3b91e7a0acc155922b227a43da36ec8b907723cf47bf86dd244d22e677f8f7123021b762d48103135516a606480c313d112c616290b2891b02141fd848d126a24dc1b794ab0c0e180c3048c43188e30ec0b3805526d627ba246c08507f60c944a4894b16120dbc30386030c1231b45338c6302ce01549b589fa86df021499c85870e8a1dd45a987631d864ed2045c085267216342c387450c2e035c30494a916a50216246836f0b5222dc042836906ce1b7404593390b1a166c2c387450eea185c258833b064a080452a88f71dea0b9c45c48b7864a2fb22d4c08506de12342d488b7071e29c245bc5a90dba02141b7848d011610741fd871126721cbc395858d0b36)) (q (ReplayFast.packedGroup 6 0x1cd472755458c6a18f434f554393521a7a31fc6370c7e1a82aa0c2832a3154fe1c3837f0e5a0ccaa9ed007069e441aa23c049288d54ee21b8a8a907f20c441f5539a3f2112aa9bd317160554d631886390d4154ce33492c4aa63123c352552f808a19f2a96c2bf1e6554ae0aa8332aa5318dc32286ceaa4f0adc79b55258b6a4bdca0085ce9d2b18cc74a5523a57e17ba261c6b7053d12fe25f85c309855486a9083f107da3122a90cc7307e6309aa8fd1af067e4682a8ec6730f35546e2c385890705117e22f80810931545ea8b9072aa3319c4a5355179f42066c719551586fe0e1c0c78332aa2705ec36d5511866e3f8aa87c5830bdd5436334866b0ad5542e42d883eaa131ffc1b155078e8a1d8aa82c0af05fd540e1f0805494cb1264532849681d3116c07452a980b2025282ec4ff0a06116c2a244438c624172188c5b708850c2e188830b10110e26199838888c31ccc23092a8865316ec297845b0926126c01e8328a3df43445aa9160876f47bc8c691f5076e48aa8f7d1ef230a0ecc8b751ef87720ed48f75035853e18c49664e4f8862152c2ce4697a06a1a5c7275501a5ca1984a58477985b60b5c3bc525985a20b3c1c3511da23a496415c82a1233d49668ee82ad22c5466e8ec9259054e466aa7fcf210aa63aa2a7ed4fd057e0a948c954fda39e0acc8ad54fb8b02163c0db54558b0e515211fc45f047d53e6a46822f29ef19c43ae54f59d6e3a9415c8ea8a9e7088410e8384a9e316342a6833307094c8e8dd91c50aa63f3a50dc49b092a199496d485980ae00dc04a40798a3e146c2848a1a80ef216423b400180ee000403c528d8a2e1a449914243880a1cc40c5824281eb03d494654efa6ea161ca134bdd83de07c42ed8bdca9db1d143b9940b0b0e3b0aa75c193080607c2a74c5850c49539e29986250b0a162427e85eb03d518b62fc862ca9cb18fc10e821f0c8a1b9c17c4807864a201a2b1c5fd0ac505de0be8176a647168c99154a58b6653926b9c13f294932862888ca0926700e44994be586a635ca5aac2a116a923c623688f095db2f9457654598bee51621e0c66f07812ba613e8ae8a8e719fc97249f58c0227d2893c187224d02160548084a72300ec9c8531d83f64c72203c193080d173e2da85ce91ef16f447b487183fe21c29b0c5b726c1140628084ff08c651ca973c205280d12b62a492e6816317bc05884aca9cb1c9c1cd873ea9c7023429e54e18b6a17fc9aa54cfa9423fd419b8fb8a3170a0c1184e378bda1d8a435ce37299e21ac85582651cad3b96772918aa9bf088c25882c32279537628c891aa9b71cf485d54d9866e535ea6a917905724552a6ac2a1055a46d2a69c7d303ad4f5e9eb90d8a9a33c4479b82a71df9533e71b8e6b219e094c89654cd8be640bc51754cb850a52eaa64c1c310fd528ea51878b0c9a25844b284ab0f02262a0e9c3d30386074aa63c40100a91f2e3e59296a94719344b08982a5270f640b385fb261d25863c387850ef626144b084ab87fe0152074c0e9095613f2374c4570bfa16c421b81610aae4a4c42b884d0dd1173e2ff85648783158422843bf8782173c1df487f8b4e21fa35cc67f0d7219326d7c5bd0f8d365622884de9b1306b4a514d6d9b1235b46ca82b51ab935b61518d6c9b1336bc6b082a91b1135661718d5888a7010c3358452a98b13349654de587aa2c52682cde51a0a33cc1618d12a9870bc41494827842a209a11fc23f00c52ba60988ae8a983087c14f8643004135b61508d6ca97f002c06c54bd808212326a1cd391a860a8469f54bb8cce529e02082309aa734e46a982b91a85341e6b885910b2616542c194a71a0d52e66d582bf1bb133e6a5b8cf91a0a0ad467954b7a96e358415d8d6ca96f0adc1608daea96b022410654b38cce0a1ca55c03b0461522614094889bcb52ac16282c11bc952c631c86cea95735b41638d76a94f0b146f554a585120c82a51c6130c3204bc105549d80b21a1c12541278c2a184c24781270a85525e2478094a92b1df4613548f85c6107a6c2c6850495360e02c805705f535666ac8dab1ac209446c14d59a91e35641318d84a91f095c1278d68a9131a1402c824aa90320dc9df54178072025222cc0af08b14f1e93d876c88b3185430c82e50516048c22c53b5809e08e29b5c04f04754d763578298a6a3014c11c532d87de0fc45a153258cfe185430b86b10dcd08e633d8238945f1684517445980ae03ea18bc459062d37561b98dd51b56099c6b44d7386960d3c881437386e636dc1358d6086e7098c1388d7286e30dcc2be8370845300bc114445988b20a6297dc073252320bc3d25271a4e23f641aa90d6a4e30cfc19e8fac86eb0e3c1ba51e38b7a080c9a850ed8b361dc417887729fdb1c3c1984fdf9fbe3fb4876834323c549ae01b811b282543761a7833921853f7e9358fdf069e4372935c33706723eca86fd0df069e0ce487050dfa1e20d0c8f34c138a36304a650c5090a1a328a609c5110a4232825efc44909bd247e3049416923b156494a93889237168c609491982a602b401048b59e26431c16291c081171adc33686ce810b010406c40558e8a4ce43958085116a022c31a80550ec61d7c303872080ab015430488b50116244632186350d9d0dbe1b790ef21560974724436f86de09441348e5686df39e4129913880ab) (q (ReplayFast.packedGroup 6 0x17ec99049eb804e194c23985530876271eae186988453196c1628228936705d40dc499d933a28849f58a0307f61dec511499da7d6280c4ce89b3138e28844f588f7143d27ae9f58a03298e1df451149b393d626cc4fb499d93d627dc4ce89c713673854510499d93d626744fb89b302fa0e3c9f58a0310020dd450f887114454fae3c38a20a6ff057c1cf937e8fbb0e2c3ee93eaac3f163c2c081b891232244a00561d8bfe2244a9255b7879e56daa86d50d0ad64d6426d85b72861586e2598471087118ae2de862a8907120c352509b8272035a64ec6390d45326e64d87870f0a1dec64e5093a1261bd4380909aa127424c3759090a8ff003c0038094a3e3413c1279032867f0cfc8f8947f06ae0cf47f3433fac360cfc881834721b10cfe19f835921c9586e7d58faf06823ee2a3fd1f11fb60d1480151f186b60d541a191f0a27b003c0038090896312c489e82c705623b5a3f9c0e70f621fca935d47f24d612529f7c53b27dd4cfe1019332a5d716c499f407f8b7e4bac010807f09295586071823f2ac158661029332a74b213495881c1274955de2fe92f729c2056c21a9577039d03be29980ee8d930ab436444a98952140a64dcc9b2b9f1e0c3c58cd09937573c64d54d3a9a62182b0bcb870ef62e22b0ac1530395583e3c2960eac27086c10e828aa8531304a1481d6836b16ac2fb81b528b15846afb8bcf2c1f1e045e955f78f0a1dec5e852ab83fa4aaaa73d4e72bed583632a847300024a469488438836f06ec0db805700722462ac0c21b2b0208c2b05c1f7084958261fe8424ac0f153c2a48174a81b1d6ca0656058e1e0cba0f2c1c503060fb40f25603809a009407f8072ac03195441395ff8872575e41587e498374e9c0b388610fa6073a45ac8b52bad02c60588c1aabfb15cc2bd847eaa0b541414f46bf8d7e0a7a8f4d5fd21ca47c41a491e8abfb57f48818337242157f619a833d21e935366a58d4d0bdd57eeaf88333002e40d2afcd0c521de096c85255f7a02e406c1389024abeb0e8c1d28a70abe73eb41a390f4916b57cc45a82b5056e3d1245ad5f31e3a0b0445a55f385860b1415c8f12abaf57ccaeb8ed9058e22d2aebc2bd2bad57ce8688ee9057643faa73d4e704ce098c83854e7a0aa09ac8264465a60611928a6c40b074249a2377c15f110d13ce42692b1229903be07794e703fa175c2ed84fd0b3207aa0eec49f0a16038c2fe80c50382077427987d70fb620f43dc86eeabe30024003829f0c820ccaaf7c0250ca212e4af6c473087157ae7f48ff506ae3eb2489c1c3122557a60b089deabcf058444355e5838a0f940f047778e621b942028776abc70e2c20a55e18dae315a11fc84d25622452040c081047d539e0fe94e6932716844c9462d8b4618b242cc11b10b111a62d88468923b17ec48e54a98a9252a22b6c50d0ad913c630384f08dd3142437455df922e025c71155dd847a5452aedc5790ed91b0e25286c2abb31e2c50355958f161e0450444f381c6565427945138a26078aaebc2bf1dbd5756333879aaaff29a4abf92cc9eef10cc21784e49d3f3a7c0858f76aba7275c0358bbeaba31b9429655cf8f02327aae6c781156d4fee94482e10a5131e62908c78834b01a41cb81a483c7213495880e303c607842bd93fa94ef0e9c1c88a76ab9716641c340e98a6203a2adfc5ab2b7d2b9e2a58ae6ab9318d43238720ab8f1534390452d81e214b4ae2c4a309fd4e1e30a9386ab8720ac441491581c624542bd84f4ab8301ac7114529894614a4a2d491787ee245aadfc3a727754e9624f914d81c64e92745ce8b221e094c8a655bd8e8a555263cc51118f14db62c7818926d956ee1ee9486a4f749ec0f255b993521a82a21c587288556de1ea8178ab6b05842ac537982f60e9c9bc55b3801600740b655b1a4ca0362ad7c3d52b0556b69ac856b0b6e4b2aad5c5210a3631da96dc66b25b556a600495a78c660ccaad2c2ad2081568e0228174ab434c5caa792750eb90f0602383c0ab3f0b1482b44518ce61142acec23d2a7d50062b2940126b154ee022822c951354ec544404b8b7e05ac025559b82c62ce2accc7d3290d4ec6335866926a9068e0d193b1277d565e01f816eab2b21543ef81dcab274d2c9dd55918da25142ac7c6b724f1563636294d105660afc8aa527f82f649fc0ee558b844a439a9d7d3af0789562602b8020ab0f4f040ea40f781ee1382ac2c5c303a94ade29c92b6ab0717f406481d4aaaf555c0f055818c6a0082abfc4490ad555f606181d4aaf750d4069404b888a2244a1a947b009551462839450aaf308f43988405070d55de24f9429097950fe071849f287e0752a15c0c52856158aabac6930d222eb2ab9c7bb10c155c63fa82ccaadf22440dc556d8cd6112aab3d3170d3d556628f80c72ace5562aa9c5bb2aa555ae2c68770a5ef16d497b55698b76116c2978494a5d710c49755567822a1eec42555658f66045aab1c435097d55863d98114a51b01ac946555f8b6a50d4a92555d8e3a1c523d4c7a90f3d556e11e828aaab3147c06386c70981555e9598114aaab1cc43b855538a5e188aaa8c08d2a9f198434f554d81ba0bda3f1c827009e1f8aaa5c531250d4a7e39687148aeb127c426881d0aea4a7aaa4c06f0349551e908835521e949c693890e723be0d0c7f44e4fa606092a39ac63d0c8e) (ReplayFast.packedGroup 6 0x129c1a8817509be157c8254f9d807e04e406b80d109a6005c0ba816d0b7206ec9aa818b1fda0cdc81e4f6784fe4dba765c0fd023e04e47b39045009a4becb0d43c1855a0b1475f80650d8a38cc7c983c11f3a4f921e0c0430ac20f040ba80bb030a4a6a739c0a51ce538ce111834f0f19000603a8001009a03f4a318f668f3f4d84810478da0360ab481f414fa5aa29ac3388a6917ee0934011804900761e7cb288e33143e09dc76590491f424224b2f90952a2e40e410b809f085219e402780750f3a4b4c3c6936b029e0d9411990649d970acc7c99043208e40fc81684732bde066c0278ebd905e1e9403a479f849a3a8cac28ecf1d96380c50f82770cb23b3475e8ec508e6013c0cd80750f3e20ac3638438a0b341647638ebf05623b3aa27d015204e0ac480e53e5a0960ab484e539d9a7a0ab46a85361a1120ab48215051a0a23e4a8c5c2df254d41b682382ad21293b4e76982c32b493b4e82482a920f907360e6906d05562c9416290490eae3e7482541cd839a3b4c8c593911c6738cc1598e28a3170734769866d211a08bc1428e2d1c621cf4b2a508d8076462a836c1cd1da62c9471390151a6e34e4159902720da409433082890d9e0c843ad92d1082e4bfc3fd901f07724062836c2b3211a409a0e6c1cd164a41b415982ab26c2409a846c757211a40aa9b0d01b0eae59ac815506d839a40541629049164a1d5c836508d8e6e5952836d04b039a40547cec351207d2c96592901505824102592c2af05564072339c699273a01d2327ca6b0f36193c336965a839b4d840328ed30ce62c947ce904120da412c5358f930366598c0e6819b2c9d41b6592903f1da619cc592944f208e1cecb2a4f9da88e410ca2790470cda01943cd87571f2606cc81f904b0aa6066c39d8aae964b3b4c339944f0cda4d84a238065055e5984592908d210e1e6c7ce81b320da066c39d93e4acc33b4ca2787572caa598483d4b258ce64d84a978b251f4a3e64b35c7392ca9513e1429500a7cb2a9406389a0964b019459281b320ea066c4cdc99b018e03244c6499b9336030c51c46739da64d849f28a1f2cd6193c339944f2cb7287c01280452cb608b41268277138e0acc84a90892cbe40e433c804f0d32220c442882b0f4610e40638072938f41248239043205a57bc2398679138d513e032944eacd7287c032879b259a0124a27d44f056659a67c9904b2ccf0d4c81f544f8366513c84e951721123e842a98aaea7cb29ac9f29667056641cc7d0833920c9599e7c9903f067240f29b0ced326c25954b338a1f2cd20acc823873d207d59a684a873d20e5599e3ab8a1f2cca598639e9662acab598406180c716514d86b2a93612cc1597e84a847321114d8606386072b5a1e6c339936126aa32942dc806b15495956b2a965bacb6597ab32d047055e41eab31d03f055e41a2b2fc79b0cce19b4a27565b8566412c3cd86672cc5595630395aca89f4274a279094a0b3416482482af20f9416616382b32081414e82990750e7a4262829c7390e6e41c2769d65501ae414cb2d965d0cda41643cd804900763b4c1528f93208638a408587572096154cb2f899cacc740fc39d9046acc3285c06489b69da7035c829965b2caa59843ab8ed2acc3035c829965d2cb641640248ecb2caa19b43cd8ea30aa65984186899cacc31c5cb2fc75b28f95976b2e8ebf05423aeab2ec2b7054a4052b2dd657057659661529040acaf3b1c1518ebea0b319f4b2a505381ae595481d8ec1055e413c3ad8ec10556405c157904f0eae19b43cd8f950cfa4164a3e804920a62c962a9899d0186031c5925655aca2035cac256538e260ccab28d651057e0acc81d5651a0920a9482b564f931a031c51c55859d823b3c1538ebe8613038c0e080c3061204543dac7b30f6a13cc9899584ac9b07f4b254aef8b7614bc577945aa8a35144316547d809251f2203c4070bda4c02b25c0ed29d530061f483951801221e2fd816107ca0f3c4435649863e02240a1564788ae143c27a564582c2155aa28c857109a5142b21c3a3100159062fd95b4923b05842d3891cac7f180429584e083a317ec0b081d0ac7b07fc9ba563b8c0e17bab1cd2b128d918ae101862aac6f00ec0d9563583f236baa1fc1c1018a142ca1f5633840636ba38ac6070e3a1c549889358ab73199cadc56318b3a12140dd562f844208741bf562b8ef62eaaaf6c6552bd9527e2c885850b32162c4d48289090a1a8a854d49f21520984745549f844609b47454ee380563b8a5a7c605087e137a55dca4715762d3cb158b56969f2aec5a7940696a34afc35b949e969f2d3c5ad877b16b12d3e20580510c0e291c02a83fb0e8a10645a7876116a258b638e83d3064a0e3c19791deac5758ac3c58178ac572d641d3962b0efa2d6ab15c3fb16a244d45a7562987d20f946145627866e480aa0bc059282d07ae0c381ea86170c2c0bc8307061a274ab12cec101fe38aab11c82f0f4a01c2af5d5eb202d588615990acabd740ec1558ec0a6db06149b655c38c06188aac5c78702f1551e301933296ab551c5c98b5522ad551e86390ff054e42caa9bc3a32b15280e39e8a02a7d709a412e90a6a643450c12890fa94471d14a9b486fabd621bcaa3435786ae435a1a0c34123d12886510833b06a24362510d0e7068a477a50fc285258d280e39c924293ef))))) (q (q (q (ReplayFast.packedGroup 6 0x180c47b8a7100a21dbc0bd85a7274214146018879181214e429589e1181e01ac9e286d70e0e2faa43cc507183a01c42a8878302f223dc02886032742300c3b78a7115e210dc2d381c102c21ba443c8c0f018a14cc4f04bed81c6143c22b817b282a4baa5f1c6012c31248e39e87391f1d2486299862a8a0f141c93f48b7a8f629a23b7c07126ce014431447158b6201ac9e245078e8a01c43c38af10a0e2d6498087150b6a22dc60a47158f0e141c5ac874515e2248c4908715182a3b0c204940a8e2b01c49d48a710e8a4c045f1839502fa4df43df93130faa2fb2208d04308222e52283c78715e201c41ec85070b0e16d42de9339182a29c41f08b948a0f1e1c57883d903821d14205943b17c64a4c1f487dd0716305437b8ec30a0e0f7c9074507a876248c490874528164d0445b876f0e2a3052232d2d908c901de2d184370a0e115c03b537f82c201ac3169573120d4dbe0e0887ea6d7002cad99524a617061c98e50378382516498581de90231ca43a1928110221db2809d03704d6404a9b0c3f708494bee3fe87bea26b0e3c89a52dd8e8e4b7474a51df8072507a250c3f10ddd01c603884a0837b203c0de4bf98e360e445fc48b788162fb4adb8be3116e0e2c8ef52f98736499a60cc38f20b501c6038878b24fd01c60388c18a3bf059c1ef91df26223fa297ac39525e901c603894c72b154bd60be92e98faa4d2c9be4071983250ec03852df805657b293fc4ab02f14266100944aa0db05b42b25055a272099c8945051a7d6394a825c6472945410e0e085a72bd140e62d68176834b05f40d2502d83e207bc2cd85ed25f140a600d801f03962b9a1c0c3d30701408638b93469ecb1dec6054ebf8ef6305a75ed48d25aa1d7a719c069265d389e2058051157707fc55d4d39840e4c7a5f5c0e3047e55925f0c069172f071493f4b958bf6579a5abc5fd287d1e360e089de8d5715c45ca43c18b624dfa072c5fd0ddd01c65f08b571c2a2faa001c053256a03943d887e880030f0400082b3172e3aec0019021054e405c362944f1c6601c435584d924511aae0218d391a6e499418e80d080e3105c80f8747063a01c481180431ce63d9421786ab01a21bf400b8019204a0ccc3328fed0d724064713902907720134083878c9c670f045cb86c507be513a715c04325e9220e2f7874525411fce33294308f1b028c27587f305351bfe0208a690dfd053e0cd802700e901c609c84cf01ad000e441814f00020a9c1e08b97202e1e34001807120260b6c37590289a7f0134015865908e2586c083962280e33e440cd82b31d760a9c80b802b0cb2013c12e8071204611c475e961a80e33e4469c8d3702720ce480c807108a30d4c81540719a7e0024961400387822e5c00082b31d760a9c80b8883029e00fc7398f65009a000c69c802b0cb210d4715819902ea15442dc8451105e1e9430393550ea252a407e813900e211c4811445180561964b0d84510879000e01586590852085c00b814d01a2047c09c8f652046028c02680032c3538ae01f802b0852085c05d935b02da15442578017029a10f4068882f023e3d940519464972f1bec00082b3172e3b34838804114d24264715879b0c6654ac19d90629c570104534909920e20d4c7cf4b9780020acc3629045143e5612441c6fb00020acc1538883172e38ac70194cb1c612e5ea59939120a9220e1e08e2707821bec8128001054e405c1598ebb1106123c01b8131086a1b1406b80d1138f02ac2af4883851238ca37fc0d701a2134c00b817502da195e2dc93548ca315ac30280d6812b04c402c8ae9049602540c58b968c9f04c406b4451895e426c811414f80020a9c15883c10d8a513c827814f05060a1413b8e2f20f640cc239802b0d8e58020a7c6c507821144a274001a07e0f0480a86c50002053c825822d008a0d4c7c94451a5ae4162000c24d0c9e410c32c800108ce0f0480a86c50ca2053c50f939104ee412c8238e29205a1cec33c89c70d3227ac75f88831f26010422846518782405436296512076561432b8bf68c9f0f04986901480030f0480a8001261a410a000c6c50782405481c800120a2093414290470ca209dc81686791c5211cc21a903f029e412c37f873b008a193c34c8ebf110611464158450a0a30f0480a953b0782405496a96688dff599c7c940018782405436296512b0a010411683c1202a40ec000879b0caf199c37f904688a300ac239843b2bda15442578175002e4bf2000c3c1202a1b14b289585008240e47148f930002410c965845109b255fa000c027049a0f0480a86c52ca256140208657105e1e9481f819b000211cc82390458cce2fda32bc0270782405436296512b0a0104534904b0cae4ba423992df208d40e61e090152966411c81c86ff207540f601d822ca0730f049c890149fdb0a24245947e9f3b024c765c00f01a138ce098803728fe034269fc7510eb2499406843c184461e3436283c10f3f0d3c828455f8c12137a1e0c2b9055a40ec1628ebf078238a409880371a7e1b149ce8ed301ae034400b817502da18142dc92650abe133c3a893548abf0ab41628ebf078238a401b82b9207604c436280d101ae129c8228b4f28fe0a2437e906c87830ab41628ebf057240ec32d86c50446019401483c10f3e1e341348e331f2600fc7ce904508e23b2c06b80d1002e) (ReplayFast.packedGroup 6 0x2444604437b881601c48ec83b50ba6303c1bd86eb0de23e321bdc40b00e2174c607858706fa389c7bd8f65081e0ed41bd873106ca0fd4488c14126e90fd6205876b059e24443008627083a1bac60883b70d5e028c1fa4c118dd61bc48cc491180e21dac06b8c0b1e562444783873d1df9303e03891d91c4e3dec7b2840f076a1dac1bd873106ca1a242c9858d0b36161c13f86a10d4a56e4331853b2506035c60582cf23ca4cc439c8f0d1d42244635789108ba7161c1be8e270ba63dec7b28303081e0ed43b5837b0e621a245c586eb0de20c6460795310d421a94332853b2ad24a0c5148cc9197e038c24f85fd2ab1303e84a82cf083a304460745d383fe174c31351e59dba3bf41568f369c4f1cc41bd83b51eca47943b5878518e61bac71382cf074a30128fdc3d52af938de2ed8e36a3cb1cc4ae791e4a0e7000483951e58ed61cc464f876b0e620df41bd83b51eca31d437582cf076e107483283b92091476616c8f649ef71cc47bd876b20c72cfc7c7c78516793dee3b587311ef62cfc3c38b149ef73d941da837b0e620df42c3876b0dd64dd420e8b0b059e0eda7b2c3b50dee1bac37891d5236a0dec8d486890676477433186a104f60cdc8684ebf971632fc5ab8cc89c4f08f45e84e0384f654ea3e5c5f70f951b863708762983b08948624c17ab26073a60ac3a5074e2982488c0a307720fd2207c3b506f6164c2c6859b0b0e1bd437b86eb0de247ec8e9921d24aa09fcadc833722210ed634483b5081e1bd437b86f1182a4742207c3b5081e1dac398872d06fa1a242c9821d1222305c60e896924e53076212841f09a249cc3a9896103fe40a260bc98b24e51c560bd871492230ed43b5837b0e621a244888cbf0dee1bc459f8c75182a469c1dc915f1d1e01c40648f1a92230ed4207876b06f61cc4396837d0d12087448889690dee1bc460b86690eae193435b8c57047a4b9458291a6982f1bc437b8c1523661ce48ec491186fa0ed420f84250e5a1a242cb85930b1a161c10e8911182b08f49724911903201c43ad875712221fc4336879b2b5a19f43269447000e002401d92d10932072c0fd963d0a89302e06480c31431248e79d873d1ebd206609b80d68fe31fc439b8739236643bc15b8f348fe31fc440c873d21ea0adc79d4819a2320adc7af47f1a3b21cf48dc43b5881e1dac1bd873106fa39dc40c82cf05b208f41da8c9f17720ebc54c87310b0e326c9ba820306410ed63b58731182a1cf41da916d18162c14b158785075e31cc47b8a90876b1cf43f8841d076a0e94b1547f186ca1084357873d0ed6248c1fa83b920c50fd61fa87f10535248e0518757124530563b586f1181e304420e9063077231d2608cc75076b0ed41dc91ec981f45b4823841d160a31d2605c41d208d206673b840f06f60b3c607836505b2302c357876b07ea20643f7829b0de2028c7bd4c0f9cee1bc48bb440f881e10343448c0f047a4b9437891b2981f10342058e77047a1bc4838832102821bd490d4c0b87721bc48f24c09847a0c82602d1790772479a601c6af0db12ff6b328ecc903b20743e4856297db04047014b599e223b741508efc95770c1486249e390b615624f0ce4104b2429a44ed0df1fe1223e062891a90f3278c9dc8af290671d14ad0476f84a246ca283c17d064a4cda0f6d3dd20bd077642084c080e307b43bd80710c061dbc0f68507180a4a0c2dd93a127de21e431189e30a5e1e1c608817911ee29cc7138bfd02f607723b7c50727a201c43018abb0332223c41981ed0a0e05e43b782071c4e05ec3bd8c031822278c0e0852b02be21e49c4934b2085223e038888f0c0601c49998b58911f01c430180710c5207b43bd8071280e20cc0f6850715e6305c60881610a6614ac4f1928d10f120d603585af02f64f1439e8bec9067115c0f685af13c22aec41a850f00d611e441992b1109a223c0cc81ed0a0e01c460184831d7e501c44e8e2700e1300e0f6850717f920d655d89e108ae07b42d7850700e2302457989e30f0e1a44286817908ee081c41a94071ed24a6460b8c0b02c218b25acc1ed0a0e2d6255dc1ed0ef6141c6018a7293c32aec257807113c24d9ca0384e908ce07b4038853f040e562a55dc071086a27842e7815b26ce1414a03845703da16bc2838c03181229cc605853913c61e1c0358179284a2aea604c77b03d927860f68507180627845fe4c0380e2141c60182051139300eaa3807093c307b428389e116b31dec53949e183da141c75f81ed0a0e01c421b89e100d6300c0288b5910f214e43bd89e29807141c9e849e18a1a27825acd3fd00e127860f681610bf616bc4f093bf0e7a1cdc0ce931b2b69278641a883b25321d9c99e487983da141c7b241ed8a0e01c443c81ed03fe22769e88178890717ec2d893f72c8907b643c80712752141c9e8887914e201c4a038c150c2605e430193750ede4e842c085870b12300c4f083fd03da2f7421285ed06320b642418809113a025ca7c88f293c303bc29c8c0f18121ba4578487996b201c443c8c15280e4d9c2838c1d0f0605e4973820714e22bc44f0817b0382057c7c78c0903ba4e2460787cd0a5e1f0460190438b624da27c7c07110f23054a038507183a1e0c0bc8af125ce29c40af820713c24d9c28285b5250627d46018c0f0b62277243cc507183a01c42a8878302f2)) (q (ReplayFast.packedGroup 6 0x21be3c38cbe86af21bc8368be51f5e0d448014341868228848f4434186820d5a836c86f17ca0d241a68fb885331abc9da92cf05314156012810d00e540b67a39101058a4912814c72d25d93e8ea7f8f1696b32d647d190c5054a42c27d1c2b7055645527cfd65d2bd53e367c691d70df6476a7c6c6eb0de24752746c4731d1903b618680ec887711cc21d4f7b80565802771c02b2c1915b622b856c80ef17e403b477f8b621dfa408c3ef102139e610096489ccb169cb2246c98b6a587232cc6592c35196e32d86c89b2b153c6ca4e57abe240d2728c0651dc538fe2d39640849358bc12441a38b62068a71ac30d2ab115d630685748adb168c2b644f18b7213c26cac58f29e1338e2ff955e9737056c81b474d8bee1d324eec183206d262e01b946292ff22d4038497d806e02a409980d092f7066c03a47e18086114c26d946b089d08a64bd87e1045125ee01784b70206032a4bac15925851aee97f86ba92df43bc39b90f492db089471f90ef04c242924a7c2b9057e3aea4a5d1a521b60adc7934943a1e224fe15f8edc8edf1dbc49f8b9b04e209bc72b493f8ede3944894827322711dbe3b7893f04b2096c73c493f8ede399413091b28edf095c12f825d1cd5098e131876f2bf2095c12f90ce84c724fc82a826304d644b249fd0a5214209c4855476f849e09543b7492786da435a480cfa91d4a3ed415f807091ff520c4cf851f154523ee10f8007003602bc24e4599845e08b43188441800e0a7a0e4cead1d720cec755419183220ff4169842483230ff40c692bf0c3207bc0f885db0bce17b40e4958f24f216640c894ad0c6218e428194c105fe0c7418c8bdd0882035c021803709be150c350940288834afc2cc850308821504849444189c6150c22084e491bf0d0c4bd48cd86860d6c1a791a12c0a46e2462c1932a7d230e95b860127463652446c63327b106260ba802103122232355c3d3064a0fb40e28183071e1bbc3c685c50d551dfe28789dc8803180c1d9c6292b8616f410443ad8b0e4a9a076c0c3022900561d681db01da0054200893f118a251c309877f0766253a200c0ed12c2005407688ff11990eb60768015118623142008947075a23363bd894e875b237c4668871127e0eb430c84330a96180c4ba87452602250c2f789270bf605840df943724ce1efc38b931327864d1a200c8c3118a00544a385bd03f21f1c00a894f01da10043bf893e880318642de81f90802176cb0c48d591ee25d2461c01511f50f6e103927c861301c41ed8308915f0fcc39493c728dd220e1128ee090f7031c7ab440f90f61eec08940ed9296005632186470c9618f431a94a3081e22bc07688831202531c4c586d70c8618f437388f72c7a07fc2dd954512da501c4be842f001a00548459097086e11cc4b88e351ed2024a441c8af11d6190c323864b0c7a18d4a51801b003e076c0e580ed115e103c00684330a9618f430988f712ea180c47f88d512fa05bc441898b02c21b5c3088fa30fbe081c4614903840e501a477c2071ed1235e30b8ce2918b186c1fa48af81da103c4b088f70ef622bc47f88ee915f25d43bd800d003e05bc30188ff11ae25fc0b088af274255144b786911f3d22be0b085b311fe180c30981ff040e240c46280c11eca1ce445748ff8c06184c47f4cfd8b124c72481c8e71205338ea6388e68e6b080421244018e6a10048934735a66a1cd24acd18122ba0ad485c41f583ea061c4ac4be1885e003400f860720d92566204930881db0fd40768be122b21e1c309842f001a007c47588d50c061d148149301126e0e540be92e912b225f239ac1870e692f860768be10f06262a5f0c78701d924ae0fe8f68903b17f4a1543b58b720ed2393c5b3075e2f82076c9650c86191c325863d0c6a03b4a51877b0c2625a41d9c60311cd03b61d988bf12ca190c323864b0c7a18d40768727294607f45ee472788123dea2bfc5cf14d653821d9c965081e003400a80fd0a2a3e3430b902d22b223442d986030e8a40a4980892b0e4e05f41d992832a8a254c049806b0d22338c2bf43b392ca23443a286170c0640a4980892b0736007c323833111c610cc2a585ef037e03f4306800d0036255c069849f018a3c8c67e83b31d8a07a479943b38bfa0eec1d9881ca2b3185c3018745275240a2816c96112c93e364b28f7b8ef625a23efc0e30e8614543ef4f65838a544a769c40103f603b48164ea1871e0c948f34c099812528419d83452be5389e0fd83fd264d304603884b1a9be12c2607c41900a90df61be90c9216a0a947704357a3d2303c1ab8a20981f47a41a68a208e9b1d34a36497b869e416a4bcd0d723420a848b248b185be1dca3efc7df11621f6c42986d707e2576c27a4977864a0f8c8f04975885e003400f895982da173a4a0c1c1269a4eea207c40f12b21e1c4bc492f83f21f1a47fc87111cf1d14814440f928210bc006801f11ce25d447f840f12ed23fe49789790c0e385447f94c712f61df44bb85b503fe189a473c01f0c8e0ccc4734c09a942533c19c834321e9239e2a895c912f21c6c006801f0c6a239c0ba81671fce3fd419b92cd1f7124be49783fb0f0225ea488ced3289d174e0fd964a881f173c973816c87eb191c32586350c8618f4a5143b58c0e15921bec37d056e0aac8ac437d9e2a0a84780437b9c4e3d94207858706f6) (q (ReplayFast.packedGroup 6 0xe445a04ce7a40a43dc6738351069e48b44448ff699cf481487b833723d5328e6518bcf0f0201545e94ca380aa57da041c201010606ca63bcc7704d209bc8674c77a36609948774ae58c0a519a50dc4fb09fa1b4406e927b0ed925de25193bc80fb01f40d9440f881e28ba4b5c1b90366061c1074849a11643448b082ab1e391eb65ac948d21251eae06287d1109250442b147a9ab0e10523d3c3d907962c223d0d62916c60f8c5b54795871625da32dc41700a9138e93c9522896f5944ac24229858a08a224dd1e505660b148584125a4ca4bf207bd17b0e6e45da058c58d016100b601680f7235a0cdc86a40f786a20cec86140cb9e1e0cec790402da37243141a291a0804f27dc94a862c80471674677896b025216740928023004e011c0dd854924f9009e2a4812d024a009c96492c1050a126a013c2d90252049466b802d0252175408f812d0bc6138c16981f3013e12bc07e84b70cb603dc2338d3b009e04a409680fd1a9634dc01382530195196e01682d303e6027c257800b15ca34ec0278d4b1a6e009c6a7825308ea032e06587a920a912de2578027005a027c06587a70fda4d746aa402392d604a42ce812d023e04942a494470cb6002c011879519ae352c69b84b71aa20b4c01e81f305b22b9404f8d3b1aaa094c14c47958a92511c0134023825216744b58549288e008c013cd3705560b4c013402385a6008a32dc549143603da011c0fd024a04a42a4944703e604b4011809f19ae34dc6a8802501961eb43ca865a8047027c2a4944725b655b401e800b0046119c16c8ae501961eac3d387a10fda34ec9ae8ce71af2013c129807292d704a4096859d12d6352a5ffc62f29611f8e13087e29777027c12982ab053125ae2ce8cef023e04b42f185d509c2049424a81290c4a25ac66b8d4908e212d463b878b194525ae2ce8cef023e04b42f185d509c2049424a81290c4a0c7c66b8d4908e212d44b58bbb17fe328c60984fb05aa0bcc0008d3b1aa209845728d4e99df047c0948ceea4ff182427147e3804a1f8a93ec54f02dd499e038921d80023b3c82482ab204d47b633382850d41476630484e091e30054a0c86e688db23c423685a10b4e2aca5efc5e90bb22f7a8ebce7b1cba0ee47374ff5901e0f1a7f3c3572a560d02771c5b528e938ce10e821f05f137d66219135199537be3e485732c7136867978f4d07723c326cfd0071f920ee47f34d9d800a50726cdc15f074638ca6cbc7c913ed20e641c8e529b27059c0af8a949b1f001c9f94d8b855605e26c0cb3b074a2b6a6adc163161d34f61d381630e363fd2332c6650cc64d52692c34f21b5345e0e185fd0aea1f249c6438183860e0267ac20103164e02436c5f710d9336607f8e5297cb4c0c3264b05999607e45c1483990724512554c64d048e545252dcb0523d927ae0af8fdb07723f0a4d9d3ef041125ee5ec8070926719b4a10457196aa01c2283c1770ae2141a440ce6704c246fa41cc26d214d1e76044831b0529119623283868ca7194c6f78df48ef316342c783828913122441c46739a6637ec2a98df0805f17943b1402d805e00b468f403d8a92162c2c092db2ada00f424d4653896a2f9211dc5e52ad507ce0f98d8e846712e477141f39b26356c0488d25089a0ce46c540b78a92153c2c78581136502462a4854f2b45009e6c98d5b016e4b540488cd91b26356c05b8a6b1a4a009c1268277050a36046c78d9b009e19e40f98d9708e625ec3ce92d304760d941b482331b1507ce6c9930d1ab502de0488d931ab6368405b81f3049a09dc1428d811b1e366c329873b2a3a366c33c8cd9009e365c01584730d32220444292d30f4608ec2a5c38f00e907ce6c98d5b008a368466c858b0b024b041188d971b1e199c6cd84990e7609d48ec40b79b1e024466c8d25004e364c6ad85490b1e16040cd81b9016e093413b82851b02366c02786790ca61cec4f58d972592119c33940b7812233640cd8d931ab617942f185490b1616349608d970aa6296c12e8d8105b20b6c3bc8d9f0a062ac436b8aa88123364c6ad821b0bc615242ea82831b1e02448eb8cf5016e349484694b3258219b43388d9b1b2e13946ce8da10e76154c25c8cb6816f364c6ad809100ae0a0c09289331a7902466c98d5b050654ec6928d171b1e364c6ad803b0506086c2f385e30a9615242a7858b0b1e4234a5992c10ce2366c6cb8da10aa61cec5e5825f1b02016416d80910042140ca7d82d7016e330c09781f3133a038c5c14ae58cfe2b92048c54b0a9e087402c80210bce178c5748091024a02da7bdc4731ef5486e09a82109b27364c6c74ae58a9a152c3308ae4a3d35784628481989aa20628ecc473177d364e1a4834f06a2364c6928da123b6476467a51db807e581a8ecc75700e20b146ce444d8a9a153c19940f78bc615242ea80f70899475e01b854b0a9e0294ac4515d8a92153cacb51599a5a066c66f51398b02543a3d8c4eb26a21fa43d880e6a25b0a8c7a25129854e1e6c75350aba15644a477c82b11e2544a616382b322ad42ae78e9161055e470284bd58d29a20a948bc5093ab1a46d2845d08b056e0afc15290bca11741b477482a11e1141b615382b91dad35d615b82bf1ae9400e1a8962690df21bc6454def897237ba5f2c4b71be12e362d18b8c9443288428f851b141d288650585271945) (ReplayFast.packedGroup 6 0x2bfc1f88acb115207dc56e83a314812f568e4833b23492bfe20c8aff23ee0cdc19c910715e6401a57fc41906760d441a98fdd21b62bce454953a8be71dec0d4437b9152166207bc0f706f617cc39c8bd48be70a8415382a50be60cec1dc924d1b42506c88345f3a3fe1ce4872840f84f64b1a1bdc37b0e7245c21bdc33706760ce48608d9f0f3654bc39e8667233503de4878a6322f6459407b8347068a3f0470190b083531074607841915e62c2c1bd81a9081e17cc5218ce915fe2cfc1d3890f15e610647508a6385420a9c46482a50772298a750c41906fe45ec8b28347068a3f04858823d2a7533a61929279071e23248b24cd387460c1448745f3881e0dec6078b0b15e6107420c82011372334c57f837f03160e0c2c385f3181206e411e903c99a708044dc830d24f117ce207837b181e2c2c579841d083217cc59c860726aa4c34016830511522b7a207c1a9181e2bcc20e840f19a6055459f8ce9148623dc7c74ce983320e9c0b6803f16b1334e6078b3f181e0dec66992f720c5103e1bd8c0f08324c3495c840f2a560ccc004818f045a08f459f83870b0e15a4669cb391a7a1e148bb440fa5724c341bd8c0f083218cc396879b045e08f41c38589081e15a459c440f981e33a20d4c1a9212a06a4453844d257e0dec6078af3083a106420780170166334ca0685952a7e2cfc11e8adf044a0e946b44cd383521064607841d06f6103c00b8333114e1cb438986330152001c579875d0c0e22e459c817519a6089456f823d070e33a60c58d3d167d103e4538af30d7e130c14f875d273218c432086bd0c06181c595952b06662cf459c800901b222e4669822515be08f414582ff00ca037409189b90a3a031c2074cd3920252bc1a9855321d5229e197832d0c82005c14f41a986f6303c585841d0832334c0d488a70d7e0a7c3ae93990c0e2ce46748c0924fa17cc57f4ce996162bcc2cc9263010a22a457f832524f23a8415f81c91e460d4c79748a796162bcc00380a9114e08b49668667167e47fc192927a914f3024016927d1b1e2bfc10081ad06fe26e48308b3f114e042c76e41a999a64afc1bd8c0f16161064ac784c3000e19f4604927d1b1e581c57f81a9281a164c1c14cd3a57e0dec6078af3083a088c604802d056e0ae48fe8e8f2b1e130c00380af1b1e581c10081ad281a26e4669810519d147f680191e7068a48921bdcc0f16162bcc20e84190eb21d443ab837b044a2b7c8fe82b905424a348d38ea124f5469e95f844d2c0a25d438791a6a51b088c8bc834f066e47ac4448398a3fb2bcc1128adf1616107420c91fd24f249ee4548afea3fb107420c844d2c0a22244ba870f1e564afc8d3c5ef0b265772795c4e3069e3ef41568fd289c753548aa437b981e2cfc3ab87510eb22bcc20e837b11124af496180170012138c91690c521a24afc1d390ad14860acc10080d11db1138e20c8c0f083a1d5c59f927b0eb21d441bd92c3031e002400b8975257a22242268af309c60e1c2c385930bde4afc8458e2b01a215941008d3d1671138e1bd92bd0832107459f927b114e469a1bdc419083a2cfc93d837f06f63cac45384e3234f1c0c8784f2ba4f62c2c27190c9218a357c6b083b9074e0ce48568a431f524afc0fb85ef01665852271c23d25a90dee1bf8af306f6138c15f90c323424b5413d873d234d138e8f390e10e7a4b5413d91fc86f70dfc5798f2b0732435c6b28d6321b652b427183a521c6190456f837b2bb93cae96a8a6904f60104795527b96162bcc57f960507220c94750927924fa0afc53480411e4549e619291a524f64682750c32523ea3a8493c527d864a435c86d927b871e49e61f68a4303ee2b32916d0c51abe3ea46b090dd240b25d42f751eb9f8e3ef415c8fa6a3673f347f882a71f8145de47b8c0f21131dec59e4d3d981e154420580511a7a39c63bd8a429a7b10740b183a71a7a3f343ab92bd1fe20ae47d645f3883a303c20c8551017606a40fb85f302aa54fc738807123660fc442b4e71aa5619040aa8175000e0a7c022803f15e62cfc5ac88a7874a08f456f45f38aa202ec47b8c0f20c6154405d81f70be6215e844877d159517ce03887430c1e154405d820111ee06b40ad8547038a0fc442b8e71114e17cca858992914f154405d88f70ef62cea42bc5c307e207141008743083a10642a883c9035a46cc8bb88572562203c45381e103be0f1406e857d052e4d8c3b651b382aa54ac0ba8641000e00fc022829f06f945de0ad8e71132615642d28b3a9ce3071420e84190aa20f2438d9177078646947388815262a078408289b6a2ef0cec1a291b121d20114a978175242e005c15f830f1e65458610088f700e21d0c20e8c0f08320f240b385fb038641c40e987c92562203c8b083f103be0f0c1e2857306460a5c489833b068a243c7f590e9054e54bc90b516183ee23dc877c781170d4256afd95f10c664b32844c8f703ee2b22838c71b0b4a306c48989f920df1df44fe4c1b8186306a60bc3a702be16cc60b5061a0c20ae415f8e04a0c3392c15b8e12a0630c0c08881051d3d3d2e7a582b91dc1409684a908908de4242809d025202640c2812d06120e20944812506184aa097c80d43ad875a4dd282ad0691c5e09d483d50238f0227627fbc77b13b13c76a0381749a9f1f440e74cefa04641bc19b90609683)))) (q (q (ReplayFast.packedGroup 6 0x33a66748d01069e33ca674ca7d069e535c67f8f11295a3e3a53ec76b19d10c1620c841d0eb21d443ab8af5074a0e8c112876b060a29f46798ce894fb07dc53e841d15750c1611287570ea21d6420e83050c3233a455d80c3134133a67748cf11db23baca56906c860b263c51580c3060a3b62669c20103f629141d283a314a12bd6674837d1a0e11347fa4a4793561d5c3a1841d08320f2405c8af5148e33a466992c3002e00240688201040e07ec0978fb31c8629140e283c3102a1f4498a8611145a29742fb81d49c870894864826f1c853eceafa8808948f01c452389ab0eae2bd420e8fb3066e0d3c80591eb01524974068800925861dac7f2500b852e0a847954a4787e226ac3ab8af5040207ec52283a3148e08947d94ff592ea548a7d9c9ab0eb21d443ab8af5083a1dac7fa844d12ea4b0c7d980170012358491690d11f52034406c8e2b098e04bc08e90cb219a38ec7b5819b1a7d3fd67fa8339073249748714ff59f563edc1dc925d23d53fbe1d283a3060a27240fb89a0948b29141d38b4a9f6710649618017001203441038d81860e328a57ac41d0832485457a80710ed634f257ac07115c7535c92e906293571d0c20e8419079230241918ae300e2360457a8d2101723a844d5876b1a7a0d6c6f4925d1fe534f686290f321e20a9c69e4ea183860d441a98fa91f6a073c1538ff50f913486690835106a62402690cd2112864312726c2bf21e134861ad8fcd056e53d257acae31b0201c4604844d083a1d6c3a98af517962d645a88d011ad20adc6d54bcb86a20d4c7d48d211d4a2d441528fa695eb1d6c5718d810832107457a80711d1e543440c8bcb06a20d4c7d48deb8e123eca5e5c9ab07e237a47d690c502ce057c5e58305133a08040fd8a4c9bd30d6c7e682a11f813606038841d1b0246e46f490f49b03106420e8af500e2302457c91071f721dac0b3911f1d4235fc20e90d5089a1d6c3a98b5121820a94776950d179609bc1828e4d025e267257cc34f1fae0adc15c82a11d72403c7478fc895eb2bd44d587392a792bd657a88090ed62be46c0873d1bd6447c88c94731d43447492e94ae9bd70d3c80590111fae51cc15c900e9b0336048dc8de9856e0ae41508f3b244a3a3c8bd4af98e721cdc6c0835b1fde3fcc7e6947305723fc257ac3a500e21dac6f44ae3883a10640388ae30efa2bd44d583f10ed62be46f4c2251b0325bc86290f328e643c415f82a71dba34f692e90b095f32b6c0ff8ab895eb0e9c1d28d8111ee28b2571cadd157608941f88fb1220e0d4c4d54ae1966e1df459a4abf8c6218cc55ed3e7053d243e3bc832d0012005c45392b9262258140d4841d0832243c55e8391071e2c245788a4107de0df410080d0957b26ac1f783f315c62afc5ac81fb01a126ae90c8feb06b643a2487c779065a002400b832f0e26229c95c93112c0a06a420e841915ea2b8457e890f01a203641008609273234f4a868af8921f0df45ac83f1074e2af40fb8a308ef306a43bc890f13560fc41f78ea0935726ac3ab87510eb2107420c921500e237a46d8cdb1180a29ac8bb4de98e06106420e89ab0eae485492487510eb244146f58de905424634a5686f7249549265358703244747d419c9004a42b46c490b8071057e34947018f3295ff07149d7942c9357243c20c841d03521de457f89ab07de47da8ffd0db12960ae415091f51d1e45a28fbc419064a47848fb807106a20d4c86d8fdd24c654bc8fa82bf054e3c9c40d91689357106420e81a90ef2243c57f8ae1135647fc90c8a6323c20d1c1a291751fd643a4931952f103654b490b51ff883247fc8fb873915f947fe20c833b066e0ce488390070f36199c924873d15f926ae57083f1157a07ec18689aa95ff2bfc5ea83f11d432af40ff878115f52f565ea91b095ff0fbc19291a4921f1de40d48af515fe0e3c51988f7121d2bfe571841d08322bfc8d891e11d421d5c69292171c0654b2750c41924320d1c1a28feb21d21e6c33392150e6e2c2257fc1a90ef22bd41f98abf03fe243e3c08b068ef306a420e841915fe1d643a887570ef2243c5718ea123fe22a45718ad325aa08948318d6921e252b485882a7218947fe8db8d249d432bfc20c8ea1236f22a496a519b86723c9a8bbcfd106724692750c90f15c610643bc8aff0eae1d443ac837f035210746028ea121ba43ac19b876b1b4e46aca568398a1d7107460790d11ac21dac7d490d3295a1a1c85682b31db2499409290e5270e4a82750cea111522b4a750c3a3060a28cc10089ac980b33a460290c91ae2441415f8ea11e964afc05490e50bdd243e20c8aff0eae1d443ac81a9083a22a496a8071121e34948758c05980a0cdc8d250eba5aa34943bc90c91ae2441415f8ea11e964afc05485ef19d2439646581fb2c29301615c833723e9243e96a83f1121e2aee56e8acb044a07dc0fd8a41136e0e8c55d490f87e2243c496c3a5074e2ae40fb8a2c921f0dfc83182e712f2301448783b91259418e8db8f8f8ed643cc15c92229d430a9c9fc4e038ce22fda6cfc00724ca29a48454d25a362485c15c90e899d3334c6928fdc99a70cdc19c8fb095ff06a420e84190be62c245788aff19a62b2c1f891b123c24864531834522ea0dec8744cd383ee07ec52089b711522bc45848add060a334c2cc802c95ff10642f98b090352) (ReplayFast.packedGroup 6 0x2eae061906f14a9278e0388c0f19da278c0b38c6f151623dc68f49e3981e0f244f180bb11ee08045d58c6f1a3f4e4c6364baba0e231d43c08c70968b2db44fe81c10186149c30549e397562d146768c0f13c631bc545877d11ee31aa4f1c5a513c52eae5a28ced151e31b447b89e30b4231c25a2c41d1756347c7d6841d168a3ea2676cc0f0332057c05d8a5718de169c4f18fad074e31d2602c6f71f6d2eae7d487031f69278e20e83c91012402c8f592bf13c634a46b78d790eb21d4449649e38bf60adc15c81cf1fe21f341a889e294af107452b8809201647ac1b98d7905723fc41a8900e901310743ad87570ea630242268d79056e0a844048e8f19da2d4252bc41d08323ea47d68fb11a3e1dac7db8a57168b1d6c3ab87531f722f2c40c8dea94af3ea44808fb524ba0a9c7d348099f820d447e44373860a107420c87590ea21aec8d3833706e50c16602830507922b4c4048c0f175635ec52b8ba90efa2e9c10381ff13a251045a24d7b91ee1e045d34c05860a10746bd8c0500e2089486283a3074a2a3a6c0cd811acd35ee6028201060a10740388225218a0e945ad8a551a492d6e20e90c51ac2080463b8b5b291635bc7d492c306a643525adc20101ae18240fb841d0b722b8c3a88747005a54ac9ac48018eae5432182c801060a06a46078d7b1b2229845ad820717a21c243e54d919012080418689d89af730144004c1d87460e9455b4b5b93b20c344044801860a06a420e8c0f07922d6c304880100e230744ec80c31a4a31dc6bd815b007e05b447b81f717a22d345e98527036935ee6b7833325861c4c3ae950d179a059c7d48d799f9a0d447eb4d6f9ade35e47e68343234135e61a783371f9535be86290dd1f5131de00b800901a1307620e80710c1208946b090c51abe30747d4835321ba43544ba92c30ea21d5c2f780170012434495f80d1215a0acc6924c1d883a01c411290c5181e35bc30481ad1c7609d463b8c1d005a2234a954c1d883a089486283a51abe35840d48c0f0ea2232c69280c314512006100820703f601c460e8d6f14c22f440bd8801182a2f4a6b7c225218a30541d18ab696b721e41008d6f03f62d6c60eca53169a0e8c60e4d6f90f2081c1008d6f00e2032469281371af608946bc90c507462ad26bdca61182e2f4a6bcc2250a3643326b7caa7178a32f40bd964290f3035c6928c0b10f1349676c8f11066e0d441a78f0f1e4222247544c05860e01c2523c75b23b6291a571d4a90b6a16e41054a459e963c521b9c39906e61dac220d1ff23490dce1b982b91b9248046e394ac86e7369c6d294ad23550c163a1841d07920c140ad807106e61d5c444877908821aec19b8399052e291235dc41d08321aec90a4a4583860f1c40a87d1039e0adc16291a88d773e3c57182b92a4d110620c841d00e20dcc3ac87510eae0c144448b4307e20fbc220876b0d7624fc1cc908b0772476c6ae88cb040207ec1838a44968734946b78c048d774afc20c841d08820fc43b5893f0d7635ec6bc911b0bde0afc05990e514f91aee35e82e7053e0dfc6c781f704023fbc5a144419ac243246af90c30ed60ee486994ad21590dce0388305083a34f422086bb005a4354a9587390e2636441b9875c9b231074304860701762fbc10092fd2caa3b6235dc441060a01c469e841d08321aec304875b0c0e02ec10080d7211652bc19d8bef053e190435e952b21c61dac86d4bef800e3f8235dc441060a01c469e841d06e61d743a387492a561aec19d90e107320afc40d8eda8d77447440d94ae88830c140388d3d083a10641a882250d762fbc22082b9056e36445a591db1a293646304875b223a3d8c6b8c0a925f911065f7841d005a36e4a9581550c822d2c3ad8607223a11040ba4b4b96961d725f7c41d0e8e3644a9582b900592d2e20e875316a2291c5f746bb8c3216542c98ded1b764cb4150876b070e368c1738dfc86e70c140388d3d083a10646c086bb0c3235c46bf83f10e721dac5a58d7b264a0dca6c0cd7d089a2aee19d8d628d771d4c0388305083a10645a88a4706fa0fc41828a470ea62d440388d3d083a303c20c876b1b0200b48698ed921aa54ac35d87390c6618ec36786e7270e2aeca3980c3219e36a40fd81ff1c871e045124da9ac2a272407486a69b03390c15290c1217e0cec39c86b1215e54ac31986cf2a5618ec37393871b0258546c783071b5136060ff8d80948f1d4c5234e439dae3bb477583b929321ce40aa8e431b5202ec7718ca29c8709c4a398ee69b5307dc5a54d3d883a10646d48d6921d2359c3b5893f0eb62ae249fd0c521e234f449f4ab98ea62ae26d4c41d0832390c6d5802d1b5246c4a9587131f1e1d6c55c4f8f95c646d41628f109c87107420c82b905420adc6c88af50eb634945718f369b231d1c3a9952b23f92bd657a875d157234047478d9095eb476c67f4ab9883a2d445ac8a47a4c2049487284dc935706b401c816c860b01c452389ab0eae1d443ac841d08320c1457a9214860b291c4d587570ea21d6420e8d071572390c18293b71201390e6838b59257e24b4831889d295a334e15f8da8925b11349024305883a26ac3ac87510eae291c68383f119a60c14721892d1575390e0af80c3132207dc4dd4ab9883a26ac3ac87510eae291c68383f10c3252e466983051376030c55c4d07a9ea)) (q (ReplayFast.packedGroup 6 0x36341508d64817f2fbc604409ba57e0c1420e80bf0136229c10c87590ea21d5c11480a90166363c6b7807106e635d417f85ee86e7107449f94f4845302fc04d88a704321d5c3a88759038e067c20e8c0f08320a7c35e82291ade01c41b984598572437c220d51111390dce0388d6f16863014038815f06e6435c871876b150a0e4455b4373864a0ce48318a8484530a7c05f809b114e08643ab87510eb24afc182841d0832056c05d85610a9208a422084590bde585487281fb09ca01c417280bf0136229c10c8757038e1074607857706e6302c43c85f385723cb419b8f368aef1d5c3a88759038e067c20e8c0f08322d0c2f985771dd2438419285a88be71d5c3a88759038e107460790eb10f115de15f90611db63a5c53e8325020a27c222cc8a700e211646bb87031ac1116622c82b91b920cdc6ec44599b560cdc6d34441914e4afc4d581530bde3624038842d85fe349467982b91a250bfea5c82ff1aee0afc6b042ff866e0b146e442298d7a190c10f828b05fe00e422c8057123217ba10ccc090176363c30384c302cb1afc3ae409b817e071c0cf8305049a107420c88a917ea08f4226828b00e2059414e82190c0618243ad8607017610b4320832b10360a7c4628d21013602bc10594af027a2be490f92251e7608a47be442d817608f414588a90666005c004829f01b211b435e8d2112264fa4a57812315f226740618f3a853b1d1c9f386be84331d745a886b7264a54120b2c7590ea2469a05fc07103ee23dc60780bf02ca2e240c0c7851715059605f820111ee071c60783c902ca41c4668819f038e070c1e4816513ee1f24958942d262621cc3e6885b101e08046078167017e0c1420e8419132628bc10c88a903160604ace875b02aa31dc69042198a4e27c20c0d2bf052e0f24454823d03160c8c226959d070e0f1c0ac944482cb02fc10081c7033e0c1420e8c0f02ca1f2498992b110e650b40c0829d0c0e086214ec99d188a21b411e8a45195d086605f92bf043e0c1420e8c0f0a9216e410c81ad02d205ac145829517ae090411e8665298224ec45380b3053a4f3c2f7864d0b26557210cc5b9017e0804182841d181e10649ac8751234e22a46b7830d13e1060647b92bf043e0c1420e8c0f083233344c28c490a92181c2dc88a9047a062c55f959d05160e1c004815502b2023c2c98733123e50020b2c0bf040223dc0e3819f060a107460783c902ca289c66680c30c0e16e40e7815b26b21d443ab8891127d059610082970386303c20c83c90bee51640ea815b0186302c4ce86090b724d645148751100e469c45489f0817f08040fb88f7052e067c0e381c3060a107420c83c90c1e1d0c8b085f307e22bfc1e288151722205c43b87d1262a22ac0f0946d01ba15cc2bb857d02fe06043b686d127d2229c2208219017e27b406181cf06720d0c87440bfab0617dca2c861d03aa17440b284eb017e10b435687928be717cc191832511521aee5b0877d16c517ce3a1829703860f1c40a87d12b0617cc453844107de2d844df85f72af917ce95f821f115208f40c5844d157e0e1ca9f85930e66007c0ac93cf123e17bc3038b78838f06a40e381f710ae0f240cf81a90ef20c8c4878743060a107420c81c507e20f0c40a8b91262a22ac0f081df01ba15f435d876c838f0f240cf81a90ef20c8c3ff81c70be62b2c0ff89478f022cea3ffc5f314811aee36893e8838f1d0c0e283f1038e18420cfc19f03521dec584419f860a107460783c900e21ffc35d8947033e080452a8c750b562d1252ac77d14a9295ea2c81cf0186270252acb6b28b21f2498992b110e651bc4fd8c2910da317411e8a45811e0a2a0cfc9470d7617dc3ff8305083a303c1e489e3148a2a3c5b585ad28b205ec37783f30f9a30a43e0819f047a2fca522c3c9181e1ffc35d89470efa278e5488c7516da51649a595be928f1aec607815f128e080468f494793c6056c35d861b0ffe01c43038305083a303c10585b926b21d443ab8891175624fe20e84191a4a422c8d390df05723b7419c8eda9123056c9ac8c77295250d496180d11ade437c05482a70572357235dc07113c6181c20e8c0f08321aec0ad815f112231cc54682010b7227e40ec93590aca1d443ab893f18ee035ca5492c3260a133c30a8c5b1fbe143c633493f9a0e2912448c15f02b61ffc03889e30c0e107460784190c2623dc10392f71522265c3a8875701862b8c6748a448d771ffc03889e30c0e0c1420e8c0f08320f2435d88910c2623dc10385b514962a444cb80c3039e1f24958946f14ea22a4a3b87510eae222457194f49123181c2a4894518e6251c5468b69040216e40ec81cf0f924ac4a378c27031622a45fa823d0cca0a2c1c3953f011e06b444885930e6640a40ac84a5123d1aee3ff807113c6181c1e486bb18e22dac10381c102f629544fd81cf0f921f3495887c10db6410c634955318b91aee3ff8071083a303c1e483a7127e081c6398b6914ae1aec60b8d3d0eae52e249fc3a703321ffc0388c0f0792082c30986bb16da51044fe46bb80e2278c3038549083a106452b8d3d15721d4444486bb16861dac49f47ff80e2278c3038549181e0f2430c81f703f607fc6948c7318e22a340ec83a702be073c52b87cd1a7a2ae43ff87170d760d8a694cc0f19d9347e548877d151d33b63c2878118e9) (q (ReplayFast.packedGroup 6 0x106409183b50ae60ef41b941238136107420c8245257a0b240ad930d083a106411483532426048c79985530ca22672122c2970136107420c88a9048a523496b919b033d0ef63cd86332a550ed615282b31fa254bc8e342c9854a46c41a991c8845347247a682a7283649320f0c1e10832026c20e83c904520b24100820702460ed46388a8f16d62c240af83a328b22ea43e488a9047a4ac484a954d281d0ed61d3877d15190b2604d930d079226b416489fb0382526c4ce86070afe144c105422983f607fc4fd877d13f1078620c809b083a303c1e483f103c20ed40fd81ff077a08a4454823d212a23140048c770cfa0df21dec193261a390c1d383a5131a264483888a9047a267495e83870c0e161c9aa43b58792303c04d83f103c20b2410390ef040e0fc404d8a4f074e048e20e822904361064454823d212a0bdc17c811d024603c41be847d0cda1ac433f88f086fb425c84942c98792303c04d81e1083a082c4e4898f031e0e9c114d48d25ae16640cf41e1a61a23dc0fb820113922694838851d133905c60b881e106fa08a41f883bc84532794103822883c305c416481e10aee0fc41da8a4903fe12921dac90f01364c340fb9161076a2d7a0f0c2c9121e030c07e817101364ae420e84190aee0fc40f088f703ee1aea2bbca75185223dca4a42c9921e030c07e809b083a06641648577008a54bc6c780d1206a30a41d394d08aef243c0af80c301364ae420e855d861a0f167e68fcb1d520cec7018fd68593243c06183c902be073c3e787f5033203f40b8809b2572088c20e841903c20c347e583b90591078653580452a5e363c06890351b42534419d80cb1df60a9c7964171921e026c95c841d08320f240b880c303c21d0c0e1855d02be073c3e4880f078a15cc1b9ca6b2a5e2f5415383728ae73f4475882a7283640122aec90f083a05c4061809b083215cc2ae81f7094915ce98688f70afe02ec53f8167061a3f422aec90f0792078407e809b261a082c8b087811882147630385138b720b2e45b935483c30b2c53a88f703ee309c5ae85f7038207543e493132562144c43981e128da309443680dd0ae6308430e92890a3a308a165c15f039e1f249588b8f16ba07fc114c781184d05c648783c902e22794100820703f629d461382cb16b905c60b8855d11ee0804114455d932a081c252ca810efa2a0a0b8c90f02e20f240af81cf0f924ac4308837d077b26fc10386ba86fb07ec0ff82298f0227b20b8c90f01364ae420e84190792091411481f703f607fc4f2899513da1d0c0e185f7078a05c49c64229921e0f241148b5d13ca08041038a75184e0b2e2fb86ee8453106420e809b25720914487930d07921d0c0e183c5102620543fa87d113ee0b2c15f830506e61d6ca97856b16be2674114820114fd0dce8fa921706764932182c09b083a10643ab921514d6488a165c09b0446107420c83c923620b2c5ea86c50eb21d446d84245854a0acc5ea8757238d08a60e1874302be18443eb8b91078a0a947e88a6b17a9071e1f88b94833f425c3d6418f8136106445492bd047a365410d841d0c26180c10381ff031e594ca9f83330eba1624319863b0c822d4431182f905ee13dc478418f915208f40088017031e395c1c382f905ee161c07d84f70c45056637590d282a321240a882c52c41054676c82ad1df103dea6b8228813701c404d841d02a205640e380f716b236ac8628a471bd103de0e3815901ee0c1420e835106a6067c7d441c782b205443a987570eb603dc226841d237243546dd8b4b15f105660a88757013610740ac82a1038e45ec6d18af9148e2baa0e3c159056e0a840a887530eae1d6c1ad835115ea20220acc15102b2071c40c8deb01ee0c1420e819e838f05443a987570eb603dc226809b060a10745ac81951796067e0aa93111356556a0acc1510ea61d5c3ad80f7089a026c20e815b02b22d645e581959dda0a94860415982a21d4c07b844d04420c1420e8419032a0d4c6b48158832b05443ab875301ee11341108305083a10646bf8159a4c2056419683330c8e1cb40ca8021006e556a0acc00902b24bca0a8c0f7089a088404d8305083a0544845819f0452071c10c8353223a1d643a8870f258625d4b0280170012007c63b80d9025e0a2c14a82450cc6193425285ef1aee0a9c6ae41c79112071a114d0b1054e43c210cd1eb054e3ed20e3d52b02aa1c4ca4586070eb9067e15094d705720d44946919e82a303dc04d841d02a2535c7958351111244720a8c0f70646026c0e3819f083a10641e490c9218a434485682b3077a34945ad821902a21d443a3911d2a563a8210cc0f70646026c0e3819f083a0f24304875926b63a8488e4151883a358486880f7089a071c3ae8889258625d47d48c771c56057c097811d026e432c71d8f6b1a7e433207bc09b033e0c1420e841900e2086411480f706e61d643a894d91686276c1b98b43077207cc6ae90b11b3e0ce48f5803f119604948728201025e17bc573816d017656cc14584a502a2157438e871f17c90dce016911d06760d1453190b081ef106420e819f013601c410c8229064a0c1460787571812291c2ca86130b2636241c1828b01ee0bfe6258781188d08a65ac837d066e0cec1dc90ad21821d5c845421980e2026c20e83990eae30240168219148e5264a488efa8433) (ReplayFast.packedGroup 6 0x534c9d3435da342435c15c91e681e703cc24e430589c64312165c23d11890b262dc81708467062c454823d045354fc1c3815528a9020e116953b010507ee28b8437097d07666a985ee835300040da81a920ad06d6000904883530a84813419f86324d820c8c191129e409c15b8ece8323405cacf8ec0831f01442124151859e0642050c0512c11026e845815080a301c40cf8051040207dc47b818f01420d944878c0f0792026c0d481b503b22d9c4e08b6902ce295c98988730a4e28ba0ecd46f03821f5c98989f703aa17dc63541b5818607644ce89c102ce277204dc19f013602841b292b9083a106419291a523ee380c18282bf1e4d067e028820103ee23dc0c780a106ca243c60783c900e2067c0d481c307da2e145c489cb0186149ca6641a998de31cc0b385a11689067e050805103ee23dc1f783f30f022da2028c19f01420d94487809b2572107420c805110220fbc19286f72349014620c841d013602841b292b9121e102c0c780510176067c0d48a8b02ce06d47f58fd11fba0cec8038e03060a0afc75841b581420d94487818f0832107404d92b90816014405d819f03522a2c0b383f3149607ec4cb80c30ab906a61c7815f1fd63f643b5836d1fe63eec17383811f81067e0c780a106ca243c04d8223181e0f240cf8a9118de0e3c77a8c74833f303c0508365121e063c20580510a3a02ec04d92b9083a10641928fdd1f963f641f6838f14a607ec18689a2831f02841b2890f01364c341118c0f079215fc0b8859f0b7216dc0c7819f152231cc62f838f02be05f42fb89e30a4607ec4fe419f864a067c55a838f02be05dc97d835c833f070c89a85f714e62adc5508e1514a607ec4d180c3205e21b20c7c09b02e216dc2dc859f261a15fc0508365121e4ae460784190792063c1f7837516825734559418f831e2a340af81770f7a1efc958931328de073c5b481fb03b1063e1b282230bee1df45478c5d071e057c0be90390a461ef43df89fb25621ff40fd946f180e0d720b8c60701974c3416540a180e2026c986841d181e0f2406581a9014230ac0e1817114d60114a9782331896526c6228b490b72363c5429035074e0df20b8c1c302e23114a4d8c4a82e305c498682230c0e15fc0f088b71896312438b85b90bee2a140e983a72a121f320b8d30d02ce057c6228a850c0e16e445b81e0814306a404d930d083a05c495e83bd03c2067c10080a102ce2674061818f06e615ca050c09b02e2067c100822903ee23dc98692bd077a078484a81a9181e0f24164907118de33345c2899d038616ac0da80a10a0a32e40c784e6859306a420e8c0f1452030c1648ea6833f026c9868171257a0ef40f0909503521074607851d033e180c304875b23660dec63a8ab719a232fc28d87ca833f303c0d4809b261a05c495e83bd03c2147484a8323083a0f240cf803b0cfa46cc3ae837b0e8231d466781c313ee1f2440783c7048a04bc114419f981e06a404d930d02e24af41de81e10a3a425419183c9033e3f0460e837b17a631d466781c313ee1f2440783c70e821d7433e8009066618ec3208382833f303c0d4809b261a05c495e83bd03c2147484a8419083a067c11e847d05f2199c33f8bf7048a1ac41c1437b874e2ac42d2837a870710746078419047a063c17b82f901e21b9a1c0d1b31f9a506c1528eac86f72ac41c08a9083c3181c2b541718352026c20e8c0f08320dfc0b88383076a0deca8d81e10eb21d5c70188b70a3a09120f0c1a901364c3420e8c0f0ad214740f08577854a3f2c7eb833b1f9914760b3815f1561067ea4692d7033e091460e8c1502be297a1bdc18b06f606e21dac03b04f208b21c1c41915e6026a1bdc587070508ce04d952f0f3629ac11941718832026c1bd81712836380c5fb812304670ed4100813701764d6c5ef939882e3106404d837b06fe103c20e817104f208cc0ad8a6b2a5e19441be84a5067645bc1e2c2bf22a508ce20e809b02e2093498683c502461d5c1be851d02be0ce48b6916f1df645ac1198e5a8247048c7e0917b068e4592091c1231f920ce48b84171a5aa54eca46819f094a048e1a9833b1f7d032e04d841902e2032c95e91b68197048c07e818f01950f163bc80c31dfa3a9c19c8efa8197032c09180fd0832026c20e85730ef2030c1e2837b0aed194657981c88aef3bec1be833b094915ce84a83bd04520df425283530a3b3f1c289cfbd057e3a9a252d1631e1a0afc8cf40cb8246026c20e82970196129405c80c3054a0acc3bc92bd0a260df41a991dc8a27048c07e818e894b032c09180fd031e0dce14b80fd013610741b992bd04520df41a98f21054e3d8a1b9c419013610741b983c591524b5a1b9c29706fa0ce479682a71e1d032e14b812301fa026c20e83730ef2030c0f08a6b2a5e0ed41be80cb054e3cb419d8f62876b54bc98686ff061e271c06b41e1813610741e282a7076a3fc47f18eb70676380c0f043b58eae506c0e4437381fa026c20e83bd04520b260c78245848a0a941598fd2848b3aa41538eb6831f026c20c948d0cfa063c11e8009118a54fc0c5820a84532fdc63b95a683c33f5c75c82a72836403a091c09b083a10640f081230452091495e9095231e0d4c8ba4245845222a4a4692d70b32067c19c9168845308a4454953b0b323f12114d095077a3f12091c09b083a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2042d2859b0626020422a86270f06333ca7781fd133a0c546368395079e0f8c20a881f104620143e085068c4f02042cd8455170631b40e085c10fb24d7c3e083e90a0d16963c38aae8b37020422a846d188511fe3c18cce88db1e0ca1d8cce88ab1e1c040444781f251c4942431381020e6c0d2c9930f0e332a043c7c102ed0206043898f0736325c3bd8c990c2216946178a950b66314c0e18447133a147c22a8c7b01022ecc03481a506261f0c3dc890688ab1a4444c87bf0ece4c4c44f8563294a0f24810444798a62934058c1fd29dd021e1cd8c970ef6326430886030b4a2a549418833192e4a0c63d86910e8a180c3098c2f0b66314c043899d113201ac29287bd0f864ac4956942d08da11fc5b88c8d08aa14ac25192a50c5237cc0f385ee810f314c6178f6903fa2932040c5bb073612bc301861312ba256c3e382090e8a509c204940b0b36165c3ba869d0162079c040887d010e111c24c46118736325c3c28c948b4b0e6c64b877b28763262236c5b300d64e3a235c24f21f50e6e2358781073623dc457446b873612ac47b89e319990e6e1cd8b370ef629520eec0c50bfa127c9d281dc873711b423581ff0c064e849fe839b0b4a1f7c29f45a599fa58f2089c7db0f72044a235c46b18da1dec4c8446b88d60e6c4c784ab0b4a1df430887d72626189c03845a5970a169403847df83fe0ff407c8bdc8efb1dec5c145758a1615d23a6c3dd00e11c9e82e85408d77175c355c5e90ec111b6355846d18d631b43be89908d572b8452a446d88da0e6c4c787270d5626aca63805507c21aec4ef8a7e8d771aec0bd851b0e991aae3938aad1882057c1ba86ab199a531c5c0472790aa0fec4f14627838656ba1cdca4707362f8c42a439b93b64a0c1cd8f69133a1804314852b08d61414313872688d712ac2354727966e2c6c3bd86911672531c51e462793b618041cd86290a561414313859f1ed2267494187df09561c9c41a877b195a330c03586d7022e037441dc3fd17b920d66578ccf198a01ac34893bf10761d9ca1147df8736276c7b4899d0c0218a42959283143612ac41a8c6d1986333c3ef8f649437316450d8ca693b7291c42acccb0ef612ac6664835906a276a1cdc85525060e6c656877b095632ba50dc0e31eca14543ed87b90f7703b4038439b80a221540ff820725061eec29584a313ea16142cf92a501ba12ac235839b0e4f29cc5c1446b88d62aba1cdc99d00d605ec1cd872714361dec6364a1b838a1d0c1f88a1a8e4f267403587250e52310c29295de873731bc6678b970e4e0e6c5368c448f772154103899d03fe29d45578b8319861c5629285b100d6038c3dd871494eb2154103899d03fe12ac23589db106a29ce3bd8b8493b71dec6624855948e21545c08a47298e3334457c77b199521565238b3518d6076c10584ab199a1d0c4ed8cc110aa14b462086d1115d276e3a186d7115e310442ac31d13b51eee37881178a4a115cb23885110aa20dc3dd847f0e0e045a536c9171799298e0e78a57a766046251eca3d158e2c6c38a8b2c94ab12ac59c4a47948e264a527c5d90bd21382526cb711c2a325a523c4ab13c529164079372946b042c82649e5838647ea4edc3f713b5278e3c28781199d277e55794c71c2a29324d5c61b135637d489a937693b74d84028841e93271e2c4c949c78a0600524d5c7811561269606693ca932b149c30e88750f8240e24c9c785192d26462558c6e906b143c41a498f996e263c3bd8cb8931f263c2558c84931f1e1c65b498587b21f724bac1c1073e057c2d889de92b325644ba90fd058e3b9a4bac2c3058a3d0a4accf5b222a0b0491f494fa8f650ba49fc5cf099e4d9a3b7c2630ede24ee01d848c9233095489b48779b26356c51a40eb81d6128c43b449b893645e48f282ab21e1244e28e948a902f205c48982b5056e3d22489d13b2389205e88190d505763bb240ac959102e0aa440a4817902e43ea487c90f11960ae4801490f866e0ceca5748cb9db6430c15f90e0916f0804a2648aba932524a44ed11d113a0e62454cb59005a0cdc19d8194913b0cec07b48919ec60d1c79648798cfa29a43af4877800a003c06c486d8e8e0cc242bd15f1e360abc8df4849a3763c5c157915a90330a9415d9182902f256415190cc902b460415091bc9013201c40482a9056a40ea404d01705464052403d01d20820a8482747ff886210cc27d80148fa304dc21347ad80e21e4e5aa87930f5a0a8c15e90bc8f5b434415890ac8f272d545c982c323dd148e29180708ef302a4747876d8d7e1d8a396d52116c22da41f78b888ddf0c9460c46bb96be44d45b346ad85d6107a331c5f9171919465448a868b6f16dc8739173054246ba2dbc5b722aa0ad485845b785520a8c86245ab8c0e1d1c38e87608b4b0f746678cb91562032460b4573a7da29022b5c019297d15a653685691e920a948c4456985760a8c786455d8ad215747e64569aa3e15762ae834b0672468a2aecfcf066a3f2a291d0ab0a461574152912c8abb148c8c282bb1e11148e15e82bf054e3bfa28ec0170012036210cd1eb201608647d444e38eae06a223ec5492c750f1e7cf8070871318ec3998388876b057c3554387801600740ba430582ce4e9c94a95ba81ef03dc1824383802200140ba4381835202a40c8437b815253021b9c1670bf6) (ReplayFast.packedGroup 6 0x38407e840b0f7e501c10485b517c203920bfc783156d03e63df85b513ea4a0c07093670a0a0eec07c817e8777019c20587bf0b6a038407e940704122f840ea874511325814072830988121e52072c949132103860ea87bf26ce1414a03806701ca080c0fc80e113f611dc4e487a707d2060c93786f70fae1f643ed8b9126be214c9b9926d0b961c8c2bc92a709de1b9450e40e58f7e501c2da8be1061203940fe80e111822642072c7a70f7e4d9c2059407041214cc0ea89bd0bfe0c4c03387a10a0a49a407283bb0bfa0f04937930f0fae4ac40ad87dd107a207c2e7849f082a10d438184ba878329441e08b7687772dec5528975194903965478c6301ca2daa184c7bf0b6a2f84a039367081614e407088c107cd07563df94070b6a019c2058937185207541e781c30e8a3b0c1f289ef061230ec2b187c92562111c0fc8b6307761b942e092a6888f24dc49a83e7280d0c2603383e513de1efc2da93670a0a501c20589f5187e111c0fc830916c5111e49b893507cf264410443e580ce30a41e787bf280e4d9c2ff81fd0a724cfc3d08b631876039454143e38812224a1ecc38b039d0eee61d8b6316ae30fa0e7c0c50bfa073c20a439f8f062e2a0eac78318950676035850f0231037e1f183e718e9019e0ef81a500ce1efc2ff85b501be59343118acf250627d49ea850502fe038407cc7830f4e31d455b8cb303860e7c0af806b0b62115c0ce932f0f7a1f0c2e1884d255a13bc37893be81bf019c3df85ff0b6a1524309840b0c46501c22a928313ea141444f82090f56037c184817e81bf062c398840508c9019e3df806727aa0d842ff8acf2c9a03e406f80e103aa05fa1b0c783197d075624f80c50bfa1efc2da85ff0c461414abb87170f0631d455b83150386075440e839f02be1f24375861106c20eec2ba417f8f06332207cc5ff159e16d45f08403032603e4223846124ee4dac77192c30e3e1c7432686df271612a2070c7831451019e03380df8f062602033d43b0f7e0f6420587ab113e07042da85ff0c4614141b2878318ea32fc4c389891d7e0c541f285fd018a158caa995570f521f243e78cb301c2037c1ce92b10f722f4c9948907047a05fc033878f0fca035c1ef82351de51eae3c1943b1451073e410882526261eac5f381ce87b31efc2ff933f07b224524c0c3cf287631d248ac783113e50ec55b8c75197e0f94072489f8f0650ec5c5488b8fae213c48a47dd82be2aaa2e0c5970b82579449a89ef01ba038c4e684a9187d0fa64e483e903821f721f4c9ef07d2272242acb7f08ae2dda3dfc40b0f7e326a3efc4310866271a3dfc7df113e222c1f281df034a1e2c1e781c30f7e0fd4a76840510aa1f740c1926f0e121bdc3eb87d90fb62e449af885326e649b42e587230af213bc95386e5198d227e3c589811306077c0d2889f13231024a76495d87d21f724add21921d20d148f04887a10a407c1a2905e90ff01a471647d587160f8caf18611103e1714522446d8092125a1f5c4fd0029077e3c1895b03be0fac2de95c30a0a4ea4457895d18ea2e2c51483cf07ca11b465f852b1992078c6cb446d879e14144ad81df018a2d5c2b18cc90f921f343e7852f256220dc4238cb32652168c21b81fb0af611b21f5c8870f060fac0c9840312ba077c4ad85fb0a8e102c63a8ab71452070c1e787d510fe1f2438b8991196601ac1cf939a9323180c2dd84472506570c664886f0a0a127c4c29449103925764ad8603267e256c1f5964d110f1e0c0ef8c75156e221c5c543eb8f06077c63a895d156d0f9e1f583e71851146628c937e930b1834a2b495da5ea312a4adc1df113d22be0e081c316d5227e2058c9a90a3032450a4627858a3b1a308c3cf275a074a23fca5713c9104629593fe83eb52043db41dfa87607d420885bd2b8614143d3847f038227dc3e788470f9a20dc3e492b1252618443a2840b2c5227bc31381df03c61c5c2bd8c3f1132214461d447f8c2210440fa93a913920c54a1d8b6b03861e9c3d0847f16c51846208963303eb1e2c0fa8745170e4a4ca1c8c4683eb1e2c3a2930107b2311c0fa8a2518e218440e1831508fd07d60fa8410913318249e64851818a1b945778c3703f6168c21b846c8c23311c1f18c7088ef27bc1f189fa882350ec428841115064a4c52883d90bf611dc4d083150c222a3a428c5510176102c8a6816107b20f7c7f444778c0607f407792ab1ed222643e3862915562a7c552884f10a2167c2828457093e10dc41e883708ee1bec25d48998c0607f407792ab1ed20eb45558a9f2b222a9243ec0c313dd142e300852b27bd104643e850b11320f84208888a91334e1443e88550a163004445c78b170d101e108840690fb4f543ef885525ea142a42ac78b188d20d67cd90770aa642023efc78b18e11efe3c5898085fb102417e450b8f162aca0eec50b03b91df698981d28ecf1c048de4627838227dc6f7888a8c23070c1f1847e8b37451437d91468a0f04fc273447f93ee4f04af1446d8df611da22ac539114506961cd84550103325c23f839b08aa02040d2846d0c362c146d7446d992e11b462183e9038216f49ba8203133a0c544c2446d88da325a0d2c39b08aa069464b44558f0e11520eac1c3079e075222ac39b08aa02041cd86111b5e07e4a1d8c2f149a314a22ac77b19310c4e4d993a08103)) (q (ReplayFast.packedGroup 6 0x18243b18f770bca17a442182d523f20c7448f8a85090e1a0c4c8c5030a8503d603881ad1822260c4d982d30a8a150416a845b01ea12a414f49839d7a06b460882d51489244680e903304a241a2421c5d9108523ee83c870120f9203664d88550e8a1d8c2eb8609148e203409f814120aa0c22406c5410dca417416e93f48fcf050452b477990aa1de41844789a7ea326a3bcc261027627da2e2c2d127e9157e1079058835b157c18e81ad01ae18243bc455f864204d409883091526295a0d6c1ad026a23ea184c78900ce2ed43c28bb6835b2a4c03883090abe00dc068913d1512269c48886fb035a43fc906834f14e5157e190855f05ba2954651455f864229542af82df19450ec6027836b046a1f9c40683b10332066c2e28a728abf01c451e83208613291c184803701a2035c2538fed0abd0c2603889811356035c257832113ca013c55081071222264420d946305c2276c5368a5500860dac4c182351416575c1844aa1864229544ea878109562762549d5190ebd2a2e8a1920904be48da544c48f28fd2a1e72e8e830566382a542ca7d14fd2a0e8ac8dce94ff48fc375924094fb1bc437d924494f704c401b92a894eb4c849044a739f863ebc1568ffe94db45cc90682ad21cd28b65168e7e94af40cc7178253203928f651e8300944314945104a5594aa414489b4a5594aa094c9f590e694ab39041288e74949b452488082531d09291e52392390df648da523c7010e0a48fa522ca4524761bac91c4a458dea1c049224a3d883624424c4ca0324d120e64c488392416094487e4a2da1f6094c8a14a1ba2020ab48c34a0ba48a43fc01a8e829307260c9194a01a47e460c1598f4293ff27fc91884751cf927fe23784711d01269e4d3923e93ef4074819825520f527967208e83055a39724f1c9e121b20ce47d749e1866e0d3c7ed4839907226224c0c9812471277e4ef90fd1c8209d487349df93be09a41358e8093bf482c1368e7493b745f487b82ad245520e612f825521cd09861308838938f3e1c74e82c51ed926f687b922b058a3cf24d9c1410c4d26ae4ba9146934f43f415691829317165c2544261931609541308e409327097c1308e7493233e1c7b682ad1ee1262e87e8e8104a645124c4d145214e09ac89b49879de6040c7b74983a1f20ab48bf4981a3020ab487d4975a14e0ab489246b98e8e1b4c35c494985d6224a49bd1bf235e107c12f82f122551b7636e8afc926b094c733459d8df646fa205c40b1e2506c60838f74835706c40d5859c9183086c10f85708f132b7456a878915b5214e460885284cf099c127825b21f9099e85382672289245638187092471241e3818707247d23ee38880709187530c20f48c18222042c7a04821904239fc0848e18913f1824a194411882216144fa4899808201242724897804a01ca43fc68d112d21565118c9a90a7382c08792ba820b041470581011c310416082810b1d3921460858e8484e709cc12c914480bb017407d483d84ae39d2137c26f226d20966f38ddf0aa634b2132c2651c8209cc87e426584ce0994740482393c209941278e52904304440828f828473047421340e781ce470437591c281cf1c0c37b9244806b197c01a8253009e11c4aff8238809b013408380e6903f0bc44784805891e201240ec0370266525a3fec5270ff9203e336908c8ffb146c3fe4805827e15123fec52114151f7633594308fb7269c516806b15ad1f5630195068f873284654851719691efe28b8a148f732664549806d14b11eae36b8b308f533e547c882b91f411e8647d84c28f2b019c6448c7f0dd23242391c0011f411c46000907c89631d9435f84b08dbf3cc487382ab22e5189e83e862720391b267988659a1ce0b149064611806e3e7223bc0df0b6a17fc9b3940708aa04dc0a084768b8b363ca0245c3856e39322e0d03d045a01140d94363844a0e941b14579866e3c3a1e1c3c30f9d15d635a945a8a030554a4544bb80ce030c0648a0088f744047a382ab230d11de45a8bd927624b120dbc1b703e111961d1887e81c31524070446188c2274c03789fe88c301ac0348bac888f0ff40ff842285970ff4165443b818a2eba215d1af056e439a20ace67237a11c48dd440b9cce03fc7ba43e9a0d63d0a1b0c361014a0c3c14543e7818621421f2c0d70c0a52a2033c78700cd0f6653c843714f50f3e2fd85fd131d0f0e42384be8783477c36443bf8b6a17fca1a80d31b1e338a1ddc7ff0a010e7e15f906c86e3195421d43618236262a1afc5fb1cc90c26015865883bf0e6c5874095806e02520eac5bf2c61073e29c88c2814716549b640038146000a07cd2dd0ebd019603290a881cb10acb12810517d90386932957a81bf4c342bf406783be0694070831503aa03843df940701be07e445787a701ca03e403387a126ce14142ff85b507b225745bd40e581ca0e7a07cc1d508161d1444c871707161efc2da89f525060754070940701be07e445787a701f2019c3d093670a0a0c5420a881f1042208c9588805101e21343fe883724de301c5bb885516fe0d7c1b883bf07861f542e285cb02b61ea427785cf17761bc421a847a81f32dac072c31512b9037e07c80e103aa1efc9b385050bfe16d4033840b0f4e49a4072836101be0c540e740e580ce102c07080fd0f7e501c10481d501ca1024388830881cb) (q (ReplayFast.packedGroup 6 0x20841268485000619b410d8745254e4c5c39586d90dee528c8c38f47241e1a0c354809f054a104c18b4791a54e165c2c3930d09291b6689591572386399c33d93b50d5e2204a5187eb237a1b2c434854109d21b62397c299014a000c06b872f09aa1ffa397c66d04364a9c39780d685331214052846b05f6208c14c86f70d0721447a34299814a1214235882105f6208c3418c9b049a000c89591572386399c7898215009e027c33d93b5004a0a643f487eb122e1e8c434883d099a46ec2148791029a46bc12680030cda214c233814f0f363f3a429d54f0a8618ec27483311806468c3c0877b14cd20f623580c7018621fa411c04128c520862428a2304b65842139c2731ca50be624282f8882b3abc79f85531e9109be986841484b720f4137425784ae096a341c8531cce3c4c08691bc890b121418e86828e974d3c5594683890a1a0c09687ff00060294336821b19360b743a54683814a121418e8003101e326c953831b0b0e165c2f892c10612288c36584a9093214f434186f5151512160528821050a0c64242472f8d962732242c003101e19b410d8c9b27ea4a9c16e85870b2e1cac39787df090a49cc254930d10462994506870c90ff59543bd8b2a9043029440ed48d0005046e4408820814b227c40e897b014a0bec08d828a890b273443f42f987fe0be2235c48508d5227e40e80a505f60d844bd485990b2220637a8709238521668de88218dee48ea40ec0a50636207416e93f5014a0c6464d40db8e4e208c2eb85e901b5207618080a500e20c6464d8409103a2082411c6cf0d6a1c9a410c20f0a51207618c8c9b0fbe000c953872b0e5e20368f9927301ad20166b58dad054207ca3f3c6f10fa343f47a182ab23051d9e87b917d05563cf2386d2370de248ea127c4d52135029612780a501cd09b613689d50a2a147c2928bc717824fec5de426d8a4e408a0d5d0790dea41fa073c4ab2c210296073897b0b3a09b412780e712f616741338d83103a0292073c1ab01cd14a65928ec68357295409d891081cf039c41c412781762032073ca5500062444294855f01ce1bd453a40e78cc2527c205848f024e039c9a18681035514a66c38d6b04a2373a248c7852b9912163c08785145111ae9a48a2484db04bc8f8901c814b0bec17c83fd1b06029442c80fb09221214294926a849f0c24136897b0b3a360c133859d103a11ac384824f225511ae8de846b2285099e133912b17b646fa2cec91f104644aa136c30910721674136440b8cc2527c205459d80ce1e2c3c18a23167909b613688388abf45248808251241d102e402848f098a2642138ccd91de509b6190826d149a44048c381311b163d1a136c32100e21bd41368d730fcd09b651681311dc9039e24793da8007000c138826d01ce167413d94bb081509b600182710abe039a132c265218e399c13691be8dc30bc420f457185de107a2afc2e70ae1102e1738522836320840d88e6684e3000c167827087631a14581427180060b6c1388a84850f00ec43c427184e23044001868523d909c6138890700060b6c542800305b208743ef80d70d0a1824370427180060b6c542800305b601c4a6586eb143503d60028eca8007000c07a85230abe09c420f420b87fa082a082c105081509c617580e681eb000c2ce82710abe000c07a82870ae202a401b8427025e0342138c3b10abe000c3e882708763000c07a82930762035c2cd800301ea199c460830f06c2006c17d867f113d09c600182708b3702a4187455f8abe000c64d874512fe1d7c33885231182039c2ce86bd0cfe166a2afc0030abe1c3409982708e1b000c07a82930006326c3a2875f262e1b4c386804110f11c36460857101ce1af42cdd4a30e1a0bac3b9455f800616740018c9b0e8a1d8c304860701ce1d7c36987210e1a1dcc20486e5041e150447d44d382420bea0d8c1b123790ec607a828b00070ec42cd80f50636000a0edd181225e3d02001c00307620b54542400387621d9c07a831901ea134c608828307620934440923f230a3d147c38e830cf203fc00181db0abe01c2440c6fb140201c23b3c2e11509134e1d880f50632291c64d87450ec6134c06b43b181ea0ec43b3914705aa1bac8a44767850a451c4ba8070876301c407a831b01ea0a141d88c1111023d1490682891d060b4c14289c701fe0c641428c1105aa0b4481689bd081a0dac3b589e72b7a28221d8c07101ea220414290ff241a0ec4739803f0ecd0ec644083b1120f04d483e43b1910203d414290ff241a241c18c83b0920f02a4a028767869e3ffa1d8c88101ea0a247418285241a09341d8876720f9220603880f5050a220460886eb05aa40b2440c0f5050a1bac44082d501522914880920f027250141a79000910303d414282890dd62204380824d14da260409c8a1b06320ec68f982df13b610341d8896119361b4c449488193ca0b547424767841e0c042048c9a84e324543b391c081eb03d4138859d920e16748e0427181ea039c33f8b0284b74514138913684af096c12b920a849f093c86342599102096c12c8e8084df44ac1378e52907b24d412c883c926b399c12e91ae849f094412791ae923f208c49a90c6912f013c44b48358ce21d7a406c83507351a0e8a4920f04ba3a120d6c8430ec503d675e81ad1822087c71b8983101a01c41698d0501ea) (ReplayFast.packedGroup 6 0x46ca5e81ab13be046c25580db0632009416d81ab00e6000c13680d709aa1c3208dc0db00e20c6401282db059e06ac001948d06c1036e0d5800301b6082ca5e811b061206c4132420b80e6046c138810501b606c60018c9b12760bf206dc02501b609e412080730006046c64d81b112f6082c3ef83eb254d082e64d821d0d62082c1448633101906c617382e327e9046e01281ab083e0bc408d40db80e6000c1378c9b04e206c408284d50a821b9406d426f8356230c08d41ab8356000c012868525c906ae1378025050209fc039800304f609c40d5810484f709bc01280030cc20a52137c02504fe107c17882e307fe009413f827b12f60a04001807308d606ae0d884d501b501ce1378073004a0b6c09c8135035501ce001807304de52f417c82fd8c2e0094255874521da0bf411d95bd254e0c2442a858704ca016472742fd8e8a12ac01280030d620bc410587730da60c24398949d04c90be6039802505f20ec408d42f9800609bc03994bd004a0bc4a398c9b2c22108c097826484df09bc01282f905fa0b5c9fa42fd85fa326a1b0c7e708f50bf618e82f98006009413782f927ea0b8c4bd866d2b7a01cc17e42f985f2326a17ec97b046200146c2811a85f3107c01282e312f60fdc13782f90d0a046a17cc0030cda01cc012824b000a08c2137c26f05b60092137c025000609bc173897b0cda0a56358820b193509be370802480e70c6c03941b99ee20aac7b6414784de382a080ce411c420d0c737408d80560dc2039c2f9000600940468101254e1a2410e87df0e5649cc038874521da55549fa823b0c2e0b8c17e814700e625ec1b080890b2e161c14a954f288606e409b803f024a22e424a4361841a201a039c0730049051e33686d30cd2051a17cc4ab0119082e343821d0dca207a080c08d0202082a144c6352095082e012868700061ac410e823d0dca0b9c17888f1041619a403886d3028f1e744c485b68203009404682f100a9023664d808d028e04042134147804a523c012808d00e201cc5ec4101826e2162046c02505e2107c64d407384f6046a012c101051201cc1908003004a023414481010e8a01cc3bc86b10be222c2039c1010512215403983088203009408082e100060094046810105f2051c12c874506c21b8c16f877307d71cac4064361863604020a3c13909aa051a18bc34f24110be6080808d0e8a0a2401280030dca1b8c18d82e105aa0b7c1388773041601c4398872b0ece0be477289870dbe10341b5852718610be600a854124e6088491386df06ce243217ac9630f0a257a080c10100060094a0d82f505f20d8217ac3170c12040404686170e8a000c038802528361b341f5880524ca137417b840905ea0bea1f5c6e5002a087c4a4431780060404a0d828d004a4d4c00142f5804a000c080941b05f10a1e03387870f162cea0a3c6e50a810406144808d004a000c37286e3028e09c418b8541050e040417a820a862f1b8c37286b10d9a0c5c10588f1043e25ea18bc2f505d6041412d897a84e309c43c295d884e328143c38a24828f009404686e50dc60a2400186b1062e051c105897b043e23c43698270828f102417a8147296a051218bc025011a1b8c37280030d620c5c4bd821f05d623c436694e312650c5e012808d000619b427c86090a6e21e4419803b05250bee63b81ca85f30a34145867f2aa10a26255808c850f25ec176810084171ac410d866d11e104864cf87811345023604682f90512326a046c2fb050e023417c828d0241023617d82f91936048400180250cfe553c20f8427011e023410542fb85f204840128003052624cc358867f0dce553c94484f885f3326c18c812085130a240124299a46e39fc239922e84e309c43848705237d01ce039800284e346f4383923684cf304c3e1407384ce19b4039426f9cba0aac72042579de63d0c7058f7b1e7d0486001802528e6584409082571935048664d831d2c2251cc23582e1024220e440793d304de264c1388f6e84df3a0407f8f84824352f441c410182420404137407384ce52ac039428985ea107a12bc257126d09ce1528f4084b700ec33e4259886210cc1f5412184b63a72012c121004a4fd4174812104b2000c01287df0d6e087c95389cd0da6046a137cf75020646f212cc0250b8a048609082590235096e78981091e81096612c8c9b0632207212ccc9b0632048441c9610847356545028783144d0486012800302421adc14f800710f1048600180251936048474786610d6e01c43678cf90256182420f829f07ee005c05a80b30bde1d3c43683408243326c18e80250006048414482d30816584453a86f50abd040608781011f0504ae6b58dad056e340a090c1210b3a0a2cb08412199360c6452a961080e70964039912a814b182435591d8804b121408d802529660292012c485004a046e08d91c30de246fa08dc6f70e0e4902039c25904e5009601282f9014a121414c802504b601cc17d83090e8a4c5c3e28791024201c437b9187054a3d1a039c025053203f424280032256470c73380731e26288c12693b50fd21e8c44b84672a9e1a0495340738532121444084d32379009614c848519360bec01284270256046a012c0a5090a326c14c82fb047203f489591c31cce3c4c027802504b64ed43f487a3084e01cc095826e85331cbc14c8769014a)))) (q (q (ReplayFast.packedGroup 6 0x4772136c3ed15fd08fe11f87770029099620c84170351068e35294e6822b0c3406380e3093e045471a87b30b8e13ca013c02702f712ac1ef41798bfa03240bc406980d21f6c0368a3682f31b1ca1440ef872e5522034c19900d21f6a013c1a3079209b4132802702f20f6c103890307360f3c2a3817b0c064ff469c80710a0a03240b38305086e18b442e8861108e1f4c94780ef2b750c166598cab18ba183c24f81c30e8656642e840ef838622bc0778c6882f7068c136802702f2240c1e7820704ca0f2447b937519fa11fa0bcc02702f605e4209899c82f3068c132817b142e009c13683c90c0623dc02893a113f601c44d083711421009e132826d00ce05ec0d183c9140e322464f860327de31fc0138c9726ce501c29981fd19222dcc45081c1109e4c4cac18178804f019c9f78c7f267e2a5c6448161004e4c7c3ca402780ce07f401381c116e5099613681a30792099447b805126ea4ff403894070b3e14141cd80bb02ce1c6c184832301920c142e686c70da90c8e1cd81670e364e9c430880306c61dec5538c65178a0c7c1d381c31f9a3bd415b8372861309b413288f700a2501c05d839b00e205ec0d180d70612032418283230386265a184c1a302f61dec50c42658c0609b403381a307920c2499f93ef04ca0694a0381fd084617f43bd827915322dd42d7847884cb180c18493ef267e09b403381a30792108c3bd8c8115321ba464980ef16ea0d8413244818aa2019c43b430984da019c0bd830886e3070c1b8447982be0e9c4a04371886e05841af9295290d09b60bd81a306e209b20bfc17f152d09b64db8b3f0c064cfc9f78a4108f2240c69c8b3702c609b223cc78316250dc623c817b0346180c47b80512742501c1cd83711a721dec5958b2114862cccacd856c88f31e1c23c417b87be104c0bd447f997e2a945bd84a118c511a62d9815f074e1e320bdc3df11ee0f7c0bd84690736068c07e80bb00a2035c038965502ce3a8a234c8f703462ca407e860300a24ff406b8af10736290405d93a12caa058c58f806b086e38042448eb282f70f7c47b83df01fa068c1e4817b0c0601449fe80bb01ae01c41cd93a10a0a031c2fc871b064611a49d3837310ba17340e188470ca212f2234ca370d8e246a191c3a702c63ab20bdc1a30792263c19181a3131e0f7c07e860300a201c405d93a10e3628e45958b17074e058c307872500d611a40be817b15ee2b141fc9335031a17b41658ad929f2025c1128e1c88f31dec58a44238ef621ba206d43b13cd068e0d18be307bd03b607181c101861ed4076440b838a2c021d8c39515ba55e457e41a383463da410383de86c31ce49b7427999021dec63f423f880a224a0f1c23f0ed6078a0ebc1c101c61b6c95980ec82ef18340be872902ee1ef442685c910c5068e30083df034614ac028862883470f7c0d1827907622aac4d084ab25062a7c28783c9156e01445478a71280e070c061839b0dae17ec0b381d70f924c4c426888b2c8e0d8452843b184f20f7c1d884ab0ef6268a1d8c3df0826068c20583de84f3068c1ef83c904f221c420683b11392104c1cd950317290ec61ef841303460f7c1cd8161081a18049418051017601c41d88628881b0f7c206841380a2501a206c5b307be09e443881a307920e6c2fd816108160fec02a807107c22e541d3871b138212044df440b87360f24191cc1b00e109e60d183df0c024a0c1e4832300a201c43149375280e14142c4839b0176057c1d88a29142209e44fd837513de0fe40f880dd143a28a44fd85fb02be115c36b84f50efa213a1d8c0c31d46135430887231c36166c03795d306321ea21b0c0dd04150c8e0d183df079216cc028807126ea501c1cd937902be0e9c38d85fb17f60c8c60d877b139627f45fc89f107fa546a105c1ff1075068e1ef81a31482263451d820b148621c451580e307f628cc4058a3084171dec52041a387be4a0c0d18b1f136e2cc42d8806b0a1e115c1058871159605ec071877f1732056c41b8479086a173c0b1839a8417068c4db9283163e2cc4287806b07be2cfc3d580510416501c5f5839b01762b2c0b183b106c20e3c57e83eb87f2063416543b1963e025c3528add0d2a38921b0c3191f99068e1ef86012506014431494070a0a0e6c05d83610956068c3bd8b328347068c1b8c77b1371068e0b1871b074e16cc035869103461e5c2be873e86c30144a03839b02c60e9c03889b1061a1dec590865b1f990c263bd8a0885fb1e0c59f42f988ae01ac287848285e7187c9f0405b80b64a92173c0c308fd0b5e4aa806711c90a664f9806713590a565b7806715850a261f88ec8850329dc934427b83822d9213cc9b7145227240e389fa84e318c4a34426f9c5a28d4762426d967e2ca458f8b310f565142132ca9904822dd2079c18d01e509060bd81c10bf605849a6937c84172bc418689b683bf1494ae041b1a57e48720d5c51f0d8e21ea08dc109021e37fa07cc10d1d35036e0d281de80df01bc034806d153d01be508806f13410186ae98a5e804b05042a14003804a000c16c806080e727fc14c40618006009417982ef0f1200942b880038006009406d82db05ae1e22001c02501b60b6c3ef82d7035601cc18c81b10236009453d8ae90b7e000c10e80d709b61354249868b00c249cc9c5870f01f106c600180db0632) (ReplayFast.packedGroup 6 0xfd4211922721b20ab41db952900060356005801901a9108e1fa807107a2086c1dc8ce687eb01c41e8821f043608848b3912121650dde10d822127ad09660688bd88227038c089951282df1764a04407b801a087c1bb4011802601ec00881b2823b0b0485d4011801a003c008401f8526575414540158f022caa006c6430c8e192c31e86352946003408e801e801b0fd408e800d0b6a17fc00a861517c22b3c473816e823b235400640d591de034200fc8eb00ce259200dc6032aa5003600f8015001a190c323864b003618f431a94a30c0609643bd842f01aa108c29580d1023a18a2217c603002a003400d8d3911ae0344211897284b3180c00a800d086225c447584230a564a94033862928c6081c4b2416f8ef61e1c4b440d592e21e1c4ab401f8c6a18f432586470c86528c00a86032aa61a7c01380d504b2019c4b289530ef61a4428b8969003e06943a2848912421d8c38b85ad0d8a223a00fc42f001a007c0b785d1034a058421b900884b323ac3c388e281ab00543018027095e0034321801b0c6a34e436780d50ec610cc35f82310632129a08ec137023a09622e8c8d100ce231a2d6c8b300ce22fa276c41d2439129e038800d0c6a4b3404d443380e230442e888b48847005421784332c7d08fe26a88a283171cc4211416b8e62062ca79823e82d305ac03381688893321c0338b268797019c591423f8e8a16e4761823e84fb181c38f8665089219d20dacc5500ce2c220d8c3dd07a20f5c58041a3819a129c93f416b95aa0f2c569416987a62e92043cf8d0e0e1bdc381925680cb01947458e551c8d016630d807107f6021c276805106e633b40e982c90b7251742d6805902d24d8413e9611059e0c7411281cd1d7505a6a2e818b01ae4264b08813119ea068a02cc0510b72517402c938302d2181c0c5816b059217dc3ab88890ac206c41bd800104ca06d484183b920c906c60d884e48bef16e4a2e938326ae4d8413e831d282d16b602883f7045113b61fd861b0747143c1b9418183020b0c1608ece83033aec1639026810f0fec30d8181010e0dca0c0c61b09da000c02883f707f60dcc26981810bee16b40af89410746067c65141d583aa3e62276c3fb0c3613b2306c2a31d4e154c781460b85760abc7de855322b5181681f8f93033638a22f8c42504fa08a2119c3f7046508f618c823c8bc30004812416b8b7205aa294cb251dde14a22e8c2d505a61f7a0b5c16b2add03be2d880ee8453062c114837e8b9f0e341d28afc8b9b0e8c5e744bd8c0a195a1a4c4bd0ffa1efc5074335a4e20d241a583351f5517268d7873d237d171e30193fd274214fa276c37309da0f4c2b645c58bca17844d493ce8b6728c40c48a808b4f2ad40438a428b4358bc5544597874a0e3462340c194c227640608b4c8afb009c21345738302585a2b8cced0ad90fce52583f3152115b644a8c708abf531c1b945598ab22c222adce71148115663bd8b0a8aa30dd44f644f58ae628fa279c9b90ef626da269c4910e95132e56e877b15bd104e52f877b14c1101e0aa8f1c87b73fdc4eb43cf8b4e15621b9c373128e2cfa1b9c78521110c2680c833920350b2e15f91bc83a70624255818103820e6c0b381d30b42149c3058299818601c20c0c781030108e63c08b6c83ef132ca0641d38956074c67641d586a23e420e9c39b0bee186c3c0878508d6059c0e9931310e628bc288851b0a42332465f9365196506260c4808700ce0f3a0c4c61b010e0f7cadb8002810f531c04340f387fa03ca043c3fd03120c64b05808683130ff411c808703ee061c30c9127031a07c498385e703aa015c0c4842505b2583c809803b2b0106260c486a483ab021c0fb818703e2063430d81bb03664a6c2dc86a502ea011421282d9202658420c4c88d290a0752008c0050022062211cc08703ee061c1fc81f1031a109416c88c4810f0c241658239010e0b2c2094087810e149c14c42398472186c18482cb080d0a660338299226a279a11cc3730c360c24165823900ce1e0429384f486e7019c1ed82cba98e0dcc16585ad061217dc2698f73132a17dc3c084f289a7134c89a878113e1143e3a6800285970dcc184861b08d60b2c00184ed87a633b2165c3f90bee186c1e48051266a06340df8d9b05965842269c78113f90dcea6384908613143c18487452602134c043806709da44d41b9450f89a6104e033841289a73b4c18440878b5a019c94b87cb10ea021c60f43099c4e019c2698781061213d63e58c5686131e0428d830889a7389c26944f3a71a30aa276c7851865134e03383da822b142408a42fb814e0bea1cfc2bf073d0a068a68280897b03f451043498692278223bc02708ed111e013844681d703ac07a44a189b61f72244c027268d06260c4816c890b0c0c487439fa2520e7a04ac27d0129120e126876e832b2bac0ca447f97b2130c45a423da7d208f499d82f681db145407644798fea1f3a211c18b29e5104e3c28a9687b71e0454c43cf8f0a31521b9c3730a4231321cbc78512c50c2664585210a220c2464043738a22146c6289371189d07962d181e4836f061c0db939683cb060c39485470c1e07942ad4371959a019c5ba43639f3e130c0c84361861a01ac29282e683cb060c2a381c50b46115c418883f0fb213b40f2432385b253aa184d37119250c167e991cf0aa6)) (q (ReplayFast.packedGroup 6 0x7e40258bff0026009c0db85b90b7e06bc18c83832a9e5844125859712d908e6013872d044203241b942219e4e3ccc19b8ee08147160c30c859501461cb40dd80c90c9e34220c5c071181201440de818b01ae244c2ca938109e107e602887570eb61d4c30b83fb0cb60cbc0c58195aa5e58dc33e418b80e230240de8125a3b604920bcc7571d2a0654a46817907f6196c197818a82f300340ca804b00a201c43ab8e9517fe009c9728179084a0c7440681cd20a63b142e68ab282f306545ff875702f24b94a468027082e062c1bc84832c2105e60ca948d02f2012c00a80710eae3a54013832f0e5a30240c5822126b6105c0648883194506560288e95032a067c197419580a2067c0bc804b002a01c43ab875b044203240fc81948443009c0388ac9160e28fc57d832507da0e3c8f09165082e06a646491a082f3009c2af817900a20fac00a807101921d5c3ad8e95065e06a40fcd41b2a5e08841cd8167039106a674a832f02f21d5c0cac319031701c4604935b037905e674a8015031617f40ca832f02f10656a638051004e0f241fc9335194606fc2698d9b0ba611aa0bcc01500e2012c0c580c90d8a009c1e48179151a2e9c0af8225060e0b346a787f682f30054038804b291a062c06494c70c321d6c3a986c5004e070c0ca832502f2169c5e8815f044a3eac6b181251db506560648027079216cc5d0815f044a0c1cadd8479059905e601383c9250220441ba881314ba1fd437b82250599012e0bc804b0cda19f436784f9000e00240c5875b004e072c05192d104760dca051c61706e5012e0258e9500b20cbc3ab80a3017e130a051c0a302f23a5402c832f00e21d5c0d440a380963a5402c832f0eae244c604404b801a01443ab875b0ea6004c0ca84f1009607e406b80a3270107e63ad87570ea6065427883110d6e08840bc8e9500b20cbc03881a9835206f645488aa8353009c32d8372832b05e474a8059065e014401387850dba29043778b088317009c2af417980b2005403887570eb61b141e480c903a606240bc851b03162d740e187cb1492159c32b815b086a0f0cadd418b819217d40e095830f9e4c4c4238873097e187421a859f169105e63ad875703a608840c4801500e2032474a8059065e014436283c90a3605e402a818b0382560c44387cd0f9e0fb43e08847207212fc1f984350cad062e3ab80151d2a0164197875b03a608840bc80550316056c0af85670921062e3ab80151d2a0164197875b03a608840bc80550a36062403880c90d8a062c0e191350f0256ec52987cf0cae211cab1418b8eae005474a8059065e1d6c0e9822102f201540c4823882f3146c0c4807107920f84604815b0f0227740c581c3064a56ec0bc87c90b9606f20c5c4ab16d9005600a819503f2196c3ab83c90352074c0c4878116fa31941da818a844354bcad641a9804e06a20fcc1950cb6009c0fc81a8832b0144013819503f24d8461c41f980b21e042558c3c832b0054013819518c21e146314195804e065425581a9997a1dec65d41958eae0f240e991350f0212ac0c5c18916fa2a9c0c183ed1736159a00ac027164e12ac00a41018632166203cc0790202144428a8a14820301e4509852719690356013934481a753f4781401d832a2fa486a401980024242009c019002603541cb401380260066033878711d1004e12480d512be006400e801311fa24f4069818b1251034e70a8962803b0354013821b003a002c110816d181a004c104401981aa257c00c80d512be009c08080d31279040610181a881a7035447083d3043e00740058221119e05b44f580d5119e23842348962803323f4009c0d5003a002c0d481f902da2384013821b0016088400981fd03f222f4467815f00324a0c4a8809300d6040470e833d1c3d006610d800b0032088416b80d3018a3a94755833d1d5d092612c80d504921dec4b142598f0609220d4d407004e086c00e800b044205d40d4833e849303544b3806711d9087619a89e283ef087c10d897a8353192431b872081ab07dc06a805100e2009c00e8019043a0924212825912620fe46ca81cb0351096606a8071004e2514124821f0436088419288ab073225e446c856b0eae0e3c26d8c0911a6195c1c34249801a009c03886490c8a007400580190c6e105c124893104b20c6448441f781aa0144038821b003a0064110805904ca249446d818903a623d40e585490352196c20b893907e207b20d4c21f043600641b18d43035207dc2b5426581aa0144038821f0436088417b842504ca0c94455839911b215ac3ab84db18120e1c32b95b284cb0f8402883c900e2087c10d801911ba06240e988f90c0e060c81b826506c6056c40042f78cb60bdc3c0894c85ef01c420b82590cb60bdc1f7831912150bde20b8051043608840f64259843608741108225071a43a449390a481ab01c410f821b0016006411082f701aa0f4400188f72b660cfc1bb82070836096206ac2f70436088406a841b06820db41bbc6490c6e501c39040d580e2087c10d8bd90f2654a406a836d8a1e237217bc071076e3dfc10f805500e2086c005821d06da539417b8e3317b203c4a0984f71176205406a852712890db61bb80710436087418c8905044a43dc853836d2c5e24921bbc21f044201c410d916721b23ca41bb43b780e2087c10d822107a2) (q (ReplayFast.packedGroup 6 0x342aa41d3801a4f3a0c2c00d139905260069272811300343264021801a0082042c31d0039007e3788e80803b081c2be4011803a0c7c1008427003a0804119801d116e005418f818f002216e45f785bf0b0608041f0860900e223dc044801f0376510c1789311254e14b498582e305de585473c8149098e13542f787410ea20214207889c810b0e6c042839b06e615cc2b882ff03a617ec6688cb103ca331a008c00d003a08040088089063e22dc00f96132132061417789a51cf1007647b801d01cd06ee2c0858f03750c26336883485ef0bdc88a82a923310bde16182b12175095612f8ed4849709ac12a8ef082b30564135891882b3429c12f90e681ef04c4283401d863a0072041c3dd049a1a5c34a8b1e803b080400e8426809747548df82c71e350076100936104020934041873501ee1d5c17b804b0c121d4c03882251b0205643668011003a18ec12586a104c50076006801300e2007419789a509ba054c60442f7849a16546ea93810d4905666ac8b5081ef0934041873501ee01c411282eb060e056486840f780e21cd41268083004e03dc1d2838d09560fdc17f42d782da02ec0238b48858b0e341d28c32855b0b0c1638edc84df31e463e850d191d07560ea826f069e1142137d07506b6406a11cc23911be0c2211ccf971f320cdc7c841d583aa3e920d4c1a91ace376c1a28dbc835306a455d8d7c83530cdc1a88dca8287048c0d48248803b2d6400e81bd06a60d4492f823902863ea2132c2651e760d147914265866e0d4479742599b664eac69341a986a60d1c0d442498aee072211cd25f06623f047e4800906a219f47d341f983f245ec19b917083f30d441a29164830309dca534143854a3a92090d0bf05823c2a072c1810c4d021638d889a802b04840388051009600540fc8045206a000200ac14301ca0484028804b002a01c4124839b0472058c042818f00e24c34069909505d6072415f86eb1fa908e6124823902420144013807104b2067c3638af703a630e212cc071024201440258259010b0214000425980960d9495c8249073608e4072802700e209640e98167039203241f388b715450966255802706e50926072804b261a0782122c34720e9034e12284a501a6154c2894245854e0acc7d1423980a2012c1168007045e18c40908071053e00020a1c04b020208e2072c04b25aa0c640068051009629ac534800725aa004c004807d01ca1d443ac803b1c06009c11c92bf053e1af421283fd05d2072c0a1872711fe353211cc05100e200040904219843208e419c839f1f7908e61e28efa8433091415382b3035f0ce478740e582420144038800100a2012c0908e0314d200ec96a8319035e10941c7807105d20fdc07281430d8e27a20d7d2d5063229a401d8e03004e01c4000842504de0ba41ff814308d504860068051009606bc5358a69000e4b54009800900fa00ec7018015004e4af418c951700e210940db82e907fe03940a18120836711cc3f141af80a2012c00a81af0432009c21280a327224ae40d9951707f6134a10cc1af0096005405181d987ee4ae20d7c015009601140fc80d9077a498c03881d9053e06ba0fccbef0592363a0d7c1af06f9076602583192a7506de1be81ab0672062a051c0a3036e479c1a39224836f028c1a98339240506be0d5833b23ba3d8c152919e835746a479682a522dd062e1228fc68147403c7f1833b1fe1026e46591a9056e3cb204ac1b30452091c04a404b8146026c025801501ae147419992c30e261d743038913063a01c410c911d06a603da051c09b0096206c320851d0665026e038804b0136229c1fb80a3044a062a0cad4b91a01062e02c818f257e0054013807105a60b5418c831d0e4e2f040d589d48147026c95f8015004e028c0c7409b802a026c03841799f4e3ed41598ea480970054038804b02f2026e276809a82f3012c00a807124520e6407b94d906760ce488e821912264bf405380ab0ea211f46ae8d77054e358205fc0bf06860d3c86f82ad22c902fe22082ad1f820cdc7df404b80e20054025817905aa02fa025d2bf002a009c02580a385a60b5418e905d0e4e01e488886eb2225012e0c7804b257e0054038841708321d643a88179032a028c0c5851d01520ff40e58d3703b1062e03881259196049448040a380e2105c0bc92bf1ae210b4051818a832b4afc6af8d611ade062e2f780b307fa58520bcc1791ae2062c0ca82c50af23c420cad1a9066e46d20c5c2b70be505e622c8d6e824b0ce44a140a39abe35d4678404ba57e00540138051024a181c3ae86bf015e012c16a80a2824b30246b8801500e20494016c02d090a0d742e18f3b068a3b72092cc0917de0a7c35e80bf80a24afc01382d301470c7482e872700f233ba025c38100e100563a9875b0eae005435b808b2b1e4afc26186cf22722afc76180be802b012c00a805100e21d5c74a86c5004e0f240bc81f9032a04941818417014630241b9856d02b603240e183192b76328c3e782252ae1028e092841700a205e405181950eae01c474a81f9002a009c199952b0a3a159c0d9839b06e617c40b380c919460894752412580a24d84051ce95065e05e40fc804b002a014403887570eb61d4c01381951812062c20b80a3035e049411c41af801a1d4c3ad875702f23a541978051032a062c20b80711812) (ReplayFast.packedGroup 6 0x3bf478882a31e610a2633487f081e70bec14482bb055e03cc39e915485f717241f482a5173a460a144c2891e220a8c77e428985121cf4179c2a31e350b5e4ac873d055b0ab479b82c121e10a864ac906b0e7a1962144c73d1e0d09f639e8ee705523c1a136cefd05523b72132ca0324161cdc908411d823a3c1a131c4d501ad0946003867c848f18b49cf81fa847b0fdc11e40ef82fa03ba11cc3c9066908ce0e98762845b2c5439c93671256036c9b7837082074d9c06d406981fa040c033806884330864734422998fe019c58f42258a4654bc5ec406380c600820aad265061d046e0138357068202ec0aa9478820711843dc40f981f24aec08d810283170eac1d48a408207040c70b40f9831603e2110c2b52215086615a8e4483f30ad488441b79eae0af478c411b823640c495d41959b8e0ce469940a1832a29a40038e0314d61d5c95e80a1036d06560fc86c5032a380c5358671257a08620fcca69000e028614f875914d2001c35f80090d82110c0b8913901420f7a0efcdb51b6e17ba0caca69000e380c3ab837d0d7e06540f881df257e1d642f741f199fe334c6eb411ba062046a0efc3df14d2002400380a18142072a0c4ca05031226ba084c75d2732181c489409381260d4419b8dcc812735fc19d8d6480b737741a28d6880af180423380fd0332128c29581df00ae0bcc049405780ae016a081c109020638220c5c107031503e674f811101f107be22681a883db134445241eb8a3614441e581ea82f309bc033817883d7146c2888c8283c313e495341ab863601c4000859b03aa08e4387833307be0c7463b419186a61c8a0c6c027050d062e8188e9f01fe3c620c3c667143e2fdc291417982f22cbc2868b1c82f314842888b1882cf4c3426f415796a20c020a8c02723f21c7ca70410183e6040415182a11ad504066d682a91abd029615e8f5a808f029403884ab008e03d2037c071010a01ba052c0bf014a098c01c8071017e02e4a478bd8814b01c405f803901722f64a4786a500e2040416080bf0576428401c80b9116a19846af8bd90d6e52dc3678609218a09745a88e3b0e9e123c24580a4820301c401c80bf017204040a88157235e431c134826b04a2399c5a994892255055e01c832682a300e4193803902a20214001415180e200e405f80b917b211fc05788b502560a5ca5b800311ee180c223913d16a204143a089cf137609b44e8410180e20c1c01c8071000612ac04280f481a7034c15d82a31c0d03d626580c307b503ce78d82af22bd034e0698e0881cf1a94941950081a70abc72c406f8ae20f541b9406180de018205fc0391d7902562b48095264610541528fc30aa645fa051d2830d9d0256305860d1f45011e00e96108073014401c80470072009c073805100e208941839016808f01c4a4692d70b3212da01cc01300a2105c04a80a30072011c1bf82cf048e005493387530eae4a7c0a440478072028c18e8095082e014401381ed00e2328c11290191d76406c1b383a510fa173a01cc0a300a202fc38780392622075201cc0bf0e1e18ec051831d012a196c20b804700a201c40138059007208a4167926725ca414c6388b3b170e289466880c3051100e605f832b0e1e028c18e865b082e014401381d502da00e465184d308ca11aa05fc0a3012a014403883332a560cbc0ab81d50eae1d443ac921d257e24b42c992588147025432d822f045a56a40514095863a4b5c0288c77012a00fc0ea92c30471025602382fb01ea31dc00a860925ae105c0098051004e0dec01080ab012a0cb405f8071194608940009026817f1d4c3ab84db227230245a4948a812b004c63b80f5004202ac02382fb002a182496b8051012a1d4c3ab84db22722d240ba81d4812b004c63b80f500420dec00a860925ae105c0288071012a363c83980010f3e409a04ad2d700260254114948b048e0b6c2dc827d03a61d74361871d0111011e023805107fa063c00980f3007e0ff496b83230471011e02880d302a2531c0698051082e0c8c05181010eae011c0fc90af21820cec858404781a6014420b832300e2531c05181010eae02fc023816702f2061c18e84170646004c07982d9007207ac851825d1c79061e155826482f33c8c15590d682cf034c02884170646531c05181010eae059c4ad83b9004e15c20b3c0d300a2105c19194c7014604043ab8337067640aa080c0d300a2105c1918071298e028c90e40bf98121d5c998849b017e0ce40bc40a380a201c401392c125aa0404a46953b0b82078409180a307360acc0e4816702c613d2069c071030e4b04a46822f045a54ec96a859903c218cc004839b0666034c18281ab031622441a382a50949061e028818700e206441fe87a0830f01441e3404780a2004c20b818d03de08cc0f885db0bd6011c2c4818705ae1d5c272801483d707ac013953b00e208845698adb15be01649888ad1064a0fbc19f841705a6436c79382ab22d10cfe03888ab05d2252a110c009000e07ac013953b00e206245e889d501860d8c0138ba7082e0c8c11083ef05b223145d041eb98ee00fca02946302da029c0f54323831a0cb419188c4801b00342e2433d801a1682079c00d01e50ca6006880c8623003435c42ff801a0f8a03ec00d00f90bc6006889280ff003403f42ef801a0ca2119c00d093908060068bf083cb))))) (q (q (q (ReplayFast.packedGroup 6 0x4e440d5961f083a486a099d4cb0a9201e4964858d0b1e373c4128ddf1b82378c33895410302587c66f8a83070a361c239836914f101e6986813302b2024403c803b00e229a433e81f10392063467583531a2901e62c0858b0932199c2a685490e4202442c7929d00f208041038d350696376a103c34d06b234aa100c549104a2a0c091407980f200541ef41c983e234cc1a98dfa831b1b1415f81f11a4e0d4c6dc417399d634541a38cfa82b3162c2c09391143e1262099c58b0b0204cc8228498826701e42c585812966124c09980d680f3086c2a4854f0b1616040ac85370a6a01c40c680412836380c96b8bf70cce126422f9391011e00840b980a903e607241cd821100f1072633982a704b1063610d85e30a9a162c2ea858109ca19f4a46803b09321b2c10041598b16160424a94b30925048e1cd85a5152901262a4822b00920114091839b0496050e2a495c6824701140dd85491a8a3474091834b1a8d048e0c6887680f301e4a0d812280f30f7c69b814302b2351c0f982b500f235020acc2891a8d050e18e81238b3600046a8407981ae13542a48453095e179c2f285e30baa02a416a82cf034e335c6a68d491a6e355401a8d3a80df09b41578334803b007485a82c105d5015603c812a808f050c0918249008e0a948d683392371011e0a181c91e7500763b382af05d500360238159003a0154103800d063202fa006c071001a595202cc05905560abc7d740599f860b047d34055808e007420d805506e605640388047003a10741ee8003040e01641fd8c0b0ef6595202cc159008e007420e807107ba000c10382051336032406181ff138a16a41da87fa803b011c028830102b201bc00e807112f6089433692cd00120b5c182831f1336058c1cd80df0b560bcc02c83310aba0a948b3833922e50c7e023820500050c167e182a51f9d0c06023815900de0074103807100a2089400182d785760abc16b834b1f790bee42482a5057645fa179c3e7164e031c4da42d785760abc8aa41c98286072419c8f2e854721241518f02835f3c1c1798f4282b30b5c05f831900e20b5c0ac84f9002a01bc00e83011e260bec0d7834d0ad106be18082fb14d64af40d743018dee0c0478541af835e3aa2180c6f705463d1a16bc2d7063201c40ac82d7008e13e400e806f083a04843788bff25ca0472175c7671e020aa477042d7803a011c037805112f5056633486610cda18c4317806f008e0074038805115da25ec08e841b05ae015438286f11dca04840a086e705b613dc18c81592c22275c5e18add040a05449458413073614645df406f80de54cc0458603004e1d843a380271fcd01be023805100dd01e667b82b519e101be03786b7003a01c404586cf0cc219a403c82eb0d5a5954038830116a501e635b80710d9e19a4330808b003a0b4c00783052caa0b5439380791eb21bc47aa430584ca0b5c160896f0e721cf488c42eb860a01c20e6c1cd08560b0415d90c4839b3c4479882b51db901be0238051095601ba023c015084e0c640e686b70d9e0054045801d008e1082037c06f0005011e330807105a20bac5a9804706031bc41804273a30209cc8de4121824211ea04ac97b00e251f40248045012a0e6a0e6c015084e01c4195866d09f202fc00a801d050a0c7c0e68ed10de22ff2195c01500e20074294412182420abc1548eea803b035c914801d002a107c1ff83a284eb1cccae5868c82cf19f40b3426b823a277c13a826b05520cd213ac32b055e09b413a8e0486570cd413a8e38863b354469b82c31a8d09b61368f30861f1bf43798322860f11d42388f5084bf3a4474082b11cc1095600095168497352468e85531aad01e62828079250e0d220acc15904960b04157833504be427a125c26d04960952031c58f0b16153c03142df93020b7c15882c321710b7e8cb82a922210ab671c82b11c950a867ab82af232d06e60dc830685130aa469b420b899a2ffa060c0c11e0e0b1c8cc40c185620abc7ad400d86560034038802701820ab436440c18512082c042831d0181082e02a841b054104763e8811d055e0c3a060c0c1051200340388027066a0cbc19686f103fe082c16f8420866b42c477e82c122e50cb60138071001a030414488f7065e1bc410584f902a20c64196839a865f1f441578f348417483c1578f38818323dc14482d3258a54cc2558151010a0e6c16784c3063244f4105877b065a1c6c88c8e9322a2094c060432d8ef61cdc34980c0851301c401382890657021406b43278cd213e2006c00d064e007406b4327801a01c4013828983ee25fc4bd8bff1d2a1adc044866105110c968ce92450552446a191cf61248a0b0488d400d810a0032150c2df0759003600682a1063b0c64a8043079d323a5c1548e9c8543003406b802704fa54cc150427d80e209f439e87d084fb01c4183827c861f0aa4773430780e20b0415794da854301c4150841b00aa035c47b82d713360ebc18c80f4801f1ad400742a1801a009c21093750b8e0b7c2c282dd0a0612a4007c6bb0cd21b3a006c31900e2009c06b82a1182218fc352888d2a6a0b4416985bb0842082c102860316061b4c3b186810d7e00340078017067a065a060c0c109950bde17b89a685af0b5c7af87391e690b5e39b892285430b5c1504305902e1cdc5a943019e8e3bac15a8f1e85f7) (ReplayFast.packedGroup 6 0x3b40e18c5482c305840338247191200be2fd806700e231541ea81c716e624ac1b0802e822b015c071817f1936040c0338603193e1b4436b8c912aa6104413c8c89022a036c21b81fb273e0d7a08ac10300ce326c3018057193e1b5c648955304f21bd437b80e302fe4d9c299802500d6057c3a68a6281c7326c08180670c06015c64f80270b7a4ea499f95c316e6009428280e31912031408a8c912aa601c406b86c70336072437881ba8337015c0818067193e326c301933f004a4ea45b985bd2b8614140718c89022a3244aa98071061a03140cd41c98206019c02b80e31912326c3018c9f267e009403886c701ae0314013815107ba3d1427c8f46822b031436b81dd0e065582071c10300ce326c2de95c30a0a015c64f8603267e00949d48b7313ea324407181e30f661eea081c05705fa2c4c02bc77b0f0e2c543bd8c9b0f0e015c3488c81250621bc30195531926127c9f78a090e7a1c1437886fb03ba17f40628b7509824ea44208845153221343e084ef0af64e52076c1610a8e17f49c4891d0f921c5c4c2874101a9030e94183930a564d9ca29405780e21dec02b886f0d8e07240818c9b004e180c3c38b150192030c50480ed159e2dd408a8c932aa606ee1ee8f431e8a09c497040ed8ef61e1c54c805710de2c5406481c91936009c1ee83a71e61030e3bd8787162a032436387171936180c0dd405799361e1c3bd8b1500ae02fc8f1853912562a649b38b7526f2326202bc77b0f0e2c5464d928304f216bc3018057153216f456789f516ea324c1ee80ec80af149418680c300ae01ac08c81f5192507260818c9b0f0e1dec0e4928304f202e438b8b1503a2282463b852503ca07840f8d2ef127d07961868b150172180c2de8acf13ea2dd464980ed2ac20f548f441e1962a32642fd8a090a4a0c3454c806b05ce315a0e8d1e30a7224ac54c936716ea32640e08e3f252a07420e4c0b90e2e326c30187870ef621bc36380d703774fbc13c8517123611dc06d41039936009c30180d50ebe1d240818e8f03761b3c369866d2266035c12781350c5106ee08181bb0e721dec3c38c9b18ae009c3af84d5047e4a0c9b385bd04f22c5464c8a9903860f542fd81e102c24cbc0358a0882071dec3c381c91936315c0138b1507aa079405f853903c2040a0f2c0c31e921ce479841e1962a3da40fe82030a722dd454c822d0481072664d80d518ae1d24013875f0d9e21bc3698b1507aa03247a141bb8ef61e1c64d80d518ae009c4b38de50e921d7c92186d306221b3c92384d50dea48f20d5d18905563d220cfc4430e421b3c456401d803a1d9a0cdc6c718fe325ca6e84370b4607ec2fc88451096216c3fc855706b60d64166418993ce00bc4e18a071c2a27ca017c0bf005e06244d78a0727520652017c1890b6a0094504819b125e00ba0cdc19b27aa279a0cdc18903320d940178027135e27ccb168488832b00bc4ce93791386062401784890e2e4be4206418d85f60a8a0c0c03b08d904ce25d813282e7279415682c30552398a099c9af018e2c32037c06f0dbd04ae96084e68247048c1ce83a107162e8a091c2c5176e0e445cf40bf804a2822048c6fb012102de366800c81231bc41924079843a49c2031c74501c1015602a812b05760b046af4049804e1f52017c02f004a12ac4d1402f9332019c4c64025804a1e0c3bd8a06804b1da427980250ef6268401789ef06ea27ea017c02f004a01c402480bf1342275c1ee95368093245c017c025004e00e40288781033e267c4da855113f1009647b876908d5008e2a4806307364e440118041005e04d40128027016e0842012c0250bca175402481332c3d0126011802f026a01c4a65804122ba012403c82b1254607ca03cc02322ba532c01280630a9201e49648df11bae37e46728d3308e6066c54e404980c6152403c92c91bbe337c5418de308e62a72017c023004a152403c92c90bc6162c2ea85810092137c3128091005e448c1338d4a8123476c01140498376008c2a4854f0272565c017c02300e2010401280630376152409192a304a9008e2ea8023004e009401740238b1e16042c5858d0bba01e42a492c9004a018c2f185d509ca263c0248545004614f428180790a924b2402485e30baa139429e821b0bca153464d94f703c901263298d0b1a2212cc6864025aa5e203cb0f802500e2018c2a4812303622a0a012c80f0cda152403c92c90436178c2a6858d0baa009ca46941b259a009402440638122018c407948d283619b49668049083a1634013854900f24b2410d85e30a9a1754012cc9b03c208ec0f2802509c105660d880028123175403185e50ec219b40a14063889a018c6eb8dc7032a0cec5358dfa80c7018c0488277059e07cc038953b25aa0acc0b9409181224e4403185e30baa152403c92c909ca587c2c6858f070a152403c92c9143e05646e88cff19ba34ac6e984b908e6058c54d415982b20e3c0c6818119f5063619c83691a4506062a480792592370c66d8dc5097211cc54d41598a9201e496481590302058c19c83d91b8506062a48079259234bc6988cd5097211cc61a41598a9201e49648d0b19d6058c1ec4063a3b6018a099ca6b0ec9018e03181f30082152403c92c9026629a4339413380e20564158813280c7010410d82cf0152206c1698631211a018a0acc02725ae)) (q (ReplayFast.packedGroup 6 0x229c02d402d80a200e421280150c12018403c807d002e00b4961829d0eb900b60168191012501f600a8609257e00e4028842500f2139403082e90d7e08f414f9399114e18c432087210ac2024a03cc60900c24afc054881b0d7e18c431c864105c64e64146828b0e4225f45a7927480c34afc986889909ca02a481a40279812042401640258b0e5182006c8f7004e00340129407012202ec08d925b0471009e038800d07ba0094a0380910956004c3cd92cd045e2fdc003800900760e6c079807d0ab6058c30282af1d4500360488061001a0c64117400d80f20094a038091095601c40138613001a050c22187210106180c9fe8747033e028c31d852b14de1b9c5a8806a801b009c0128085001a180431484cd17c6501c0934085804e009403880e500f3009403c808301222fdc012802706820d5c01f840681070094a03809100261c8431d80c280f3003426a86010c5101862be802580c2009c03c8205004a17fc2da95c3001a13342b28d8f01f2037c261897a80c3106c1028091002600940a4863900f2028c25580850bfe16d4ae1800d099a15948ef85490c2602dc3a781ed037e27d428280f901be07fc013831901ce018416a82cf04ea020a030c07100de0474135827d01ea104c3538bc900c2044c4eb408380e201e401280130632039c00685b52b86152430980b70e9e07b42ff84cd0aca054c1028091029218e4051808523be367406f81ff004e065c727810304c2020c1b74103804a152410285ff0b6a570c03c800d099a15946ce861303fe02dc3a781ed02a6065c72780710026039c04881490c72028c255808523be12bc07c802709960f7407a825680f3004c01281490c7203e406f8205004e304414f81031b1e01e207cc025040a021463b81f101ad02de0128071010a0814a3c8c7725ee363ca7080df0bfe004c01393670292082c2584025816e0094079c091259a001c2618095804e180c3b64025812202dc11792cd17ee4c34013860302a206b4012874f06320252012c091016e08bc5fb8151004e4c343019283259a00ec003800503fe021406a819d0c42138453784a301f60c64255808500e2009c07980f9004a28a20cec0d5012202dc5fb8151004e4c3430181ad259a002400381ff0c26228c2628143039617ba0a8c6030122009c006819f0ebd02de10280b70235030e0138603046502de10280bb0122009c390870f00f102460138309016e009c3698631095601c4042819d01ae18bc0a880c30dce02441028c7725de009c0d2881b05ed069637886fb14fa40341aa911a82a301c4013867502a2021403880270086035c95184cf05be1c1417b4091810a024433a819d01ae13642678628833b01c40138150812301c4013809102a325640138c1112fe01c416a86f10df60c8a048c6310c5e12ac0428071004e035c06186e71036024417b41498bfe009c2d5815103a61d8c0a4800c818b0314588419b836a0f541e68b128327076c15082c705623c120c8c01717de4b8c572417f8576384a0bbc2bd058e38220b0c1af1032215a092c12502c20aec157903a82c359648274125acae3b02000c0a102c24254000812520e505860b081771f4a0ce4833417786760d4c7cb41719cbe0acc7064155804605520b0d05b048a3e620afc5010cae4bc2092c191213904662558558822f045c0e1827a822f102c560411580260bfa081c6390c762af204dd0c5119a3f32049c09b1add016e049805a8103020459b405b80b636fa076c43b13a5038e64480671651026e09282b705723cdc19b809a81bb19a417840c98cd20bc40c2918a818b1e14589406b82421bc408e40579d061bac742402f80ae326c013810300ce038c0bf80c90d8a1d7c38b8c5500d602fc062802f034a040c033806b017e015c64d802701923154381940726ce050409b83d31e250316a6483d500e101ae081805700ce326c30180c90e021bec38180e302fe031406e8c912aa609e403581190f6e20dc3e095fd02be410a06ec0c500ae038c0bf810300ce326c301802701921b143b18c550e821c0437d86eb0e06037411492831a2e322206ec5b100d607d40ce40c580ae038c0bf810301fa326c0338603004e032436287630dd602e40628c892506142c4218279192210d42d8806b05f20372064c0570206019c64f80ed01920a6401240dd822e03740d240c981da00be02b80e302fe040c0338c9b0c064fbc13c8c9f019211542da802f01b5032602b810300ce3224064807081db015c071817f1936040c0338603193e03b40d2940726ce057c08a80bf0a724fbc0fe8533191209e45b98c910bfa22840e0943c822b326c081805700ce327c071817f01da06949b38115192214ac0cd411581c6040c64d805700ce327c0bf80ed034a501c07e820902be4d9c282811502c2322494182790b6201ac08b80dd81ba040c0338c9b250609e422b805701c605fc2d8940704124d9c28280270b5616d42a48603193e258c30981771866100c9f1819324ee17b471b807116a20f940a4817102421a1c1c4415f80ae038c0bf815f0205066e07181031936015c0338c9f02fe03b40d280fd0c06009caa9827900d60efc1e08e0b07a631520b0c5fd093e13044208845109621343e087d326f613bc9c480dd0af615bc0df81a127c60a02076c60300ce0584114955325064fbc6488c89004a) (q (ReplayFast.packedGroup 6 0x19c00d8bad00222ebc5dc80ed13a6018c5d9848900921c5c36294dc80c7000c00882bf00ce03b45dc801b0d4a2edcaba86130bfe16d4031874502d603840918f3480c7000c2da85ff057e019c4e9801101da2ee400d86a5176e55d43098069012e018c708401b803601e62dd853b2b85006e00182bf00ce00445d785fd177203b44e9851f0092006c3628bb1093e07742608b4710964ea43e98a59271a024a008d28300060afc0338bb902d2000c300874509120124038943b00f20c84008812329f2026a0b4c0030d4a0afc0338bb72aea2eb4ae88539176214340b481ac857f2b74001878715a90ae60c7811b08e2087201bc037007609d2065c27510360762061c0cb018601ea15bc0c5026a04e49fe407f800656ac28d852100fd05e60018178841b000c1068124850f086c10f8050818b000c14380c50e9a00e2159c003005d0ab615181e0854f18c464e42a380a2035a006c74f0bdd000e006800280e70a8c1534001800201ca035c00100d5049600081248553000454341b9800206e2153c00114fd0a8e0008a7c80af000402b4121800204820b0c00102c10986000826080b3000402c4055800201520e6c001039901be000806e832700040c94273800209ca150c00114b50636000818c835700040d5419f8002067a12bc00104ad0476000811c84bf000412f4173800205ca14ec001061d051e00081468533000417b428d80020b7a007c001001d0a2e00091d6803f000400f404b8002012a132c00104c90076000801c820b0004082428980021c42140c00112b109f6000950684f70004291427980022c9213ac00112fd09be000953884db000467c426b80022d4a133c0011dc90966000922684ab00043694251800225ea125c0011de5092600090a6848f0004681424580023d0a121c0011bc509060009144847f00047a4423d8002452a11dc0010ec108e6000913e8467000479f422f80023e02116c001240d08ae0008e7c844b00048bf421d800246ea107c0012281082e0008dde840f00043b1420580023e0a101c00124690806000923a83ff000474241fb800249020fbc0011f1107d6000920e83e7000483f41f1800245220f7c00121b107b6000910083d3000485941e580023b7a0f1c00121f107860008c1083b7000472041d980021eb20ebc0011d5d07560008ff883a3000479241cb800236b20e4c0011bc1071e0008e208383000473741bf80023fea0dec00119bd06ee0008ce0836f000468c41af800239ea0d6c001246d06a60008e80834b00048df419d8002490a0cbc001241506560008e8683230004881418f800246f20c5c0012285061e0008f40830b0004705417b800243ea0bac0011cfd05b60008ffc82c700047b7415f800244c20acc001226d054e0008e5282a30004717414980024822093c0011e25046e0008e668233000468d411780023e2a089c0011f0904260008f6c8207000489241018002460a07cc00122e503d60008e5c81e7000470c40eb80023de2072c0011e61037e0008e7481b70aec03d40cd82ee39b2065c00101960b2c7a040cb858e06da061d1d305763d5a001c0010006030c3a681188187000400183d100e102ee0009237232a0aa488740b7816e464c154910c816f0b0c15890b680a3004c028802e8147000483c40518002004c00683a2802712ac0008071014625ec3d684d52876004c028800102b10146000862b050216da009c0010026028c3d6897b09aa01c420080508027000403880a302021eb430b874512f613740d886cb00261b340c284d50c1202dc3148038816f07a499c40a38002028c0ac80708147004c02484890d96032201fc745007e0eb2050c0670315024e5d2806715a502460008355062d02264b1806711d1021e000859c80f7000403d80390c06541c017404d89d60132042c471096a4a44b01408380a61ec203fc067162d00969659447004a12b203ec00126ce000a03dc001001a000a03cc0010606180ca8380792b86098c0fb87c70e8a0354334806706160bfc1048243061a062203cc0670b6a16f403c830d032a281a03cc0670b7a16d406d859f0b0e1d1406a87710e2e00fc0fe81170362120498c403f80023da430180d5064e541a010c51503ad00460008a6b002225ec02a8cf90e9e1d545a84011800229ac334803f0e9e1d540088bff0d9e01e435b8d6d2b6100463a78a6b0022501400080a9014e35b408084dc80231b2c3aa874f14d6206c00080cd09aa136c6b68101102a13740a992ef00224cfc01f828705ea008403f80eb04dd01e6000854d0202087c35b808880c30004303847d2272032c6b64051841e014202dc74d162501460008808808f087c27d83bb08c601ea01cc001000500b600081871821009e0009058802b1d7c000c17b005e00e4013802d00e20284000941b2a5e011c0ec818e800300e4013807101424c3400a817b00a218249cc8749108605bc8228bf7010e18bc37389770dfe0002013c071007200b41ef805109c60f7c02881d507be016c00a8609007e01e43a984db02be01840a9802680f3016c01c802d021201e444e405b80720f7c028802d1f3d009e01c802d004e06f402d81a909b901e63a3952a807300e41ef406182da12f40ba402d80e20f7c0168039863200e2016c3df005a1d4c030825109850186016875b0eae063c0f78b5107ee) (ReplayFast.packedGroup 6 0x4c00281510282287c0004031830a007c07a809f028e0aa4009822b000a02fc06980c7049a0a1413b81a902a6037c33c803101e60b8416e81ff035e1abc1b582370fca1fbc415829b00660a2a018c005003e051c0698285035209dc0a98679002608ac32a824d030a02fc06380f5013e085c154842900624ad402987e510561e3c21e952f02ba071a019d52f257a071c0198194803f001400f805701a60a140ed80df06a20d3c19b8195038e22240e0405780ae007c35b81bd0376042c970801300fa293c5a8407d80fa001200fc00505aa007c0ff407d8282054202bc00505aa015a035c17501120812030c4c9039d004e03d930d0cd601ac36780a7013201840098445003609c401086910239004e009806b021602b4227406b899a01f404c4013800a0acc3a280ab056602fc05380610cd64c340098147037213e45ff808900d6121c95740ab85c20b743ba40a781320184335800505a64b14266843f003602ac05380be8157026433592c5087e0014167831b258202aa04cc0610cd6001404c801b2592112c266805105a60b3c05380bf063602ae00886a504c1029e292817501121494102409980c219ac02e84cd090e511c96284f900d5022608380ff030d018626d84a117fe3a5408580ad065100be0e995b0800b001403d802f0086136c33584530ad603649e480a701562ffc0e98060805f00bc01c406781c20374284809900ce2cba017c0fb00f600140178bff1d1e0142017c089005e001409b803f807e0aca07dc613005e01ec002821b008219b407d84d50a762ffc36780d90036042c0e98271020a499207dc00500f652f400080890d36018e03182b28113000403d95c30b76553a017c039000a022406b80fb057200ba07dc30d017d022603d82630009021e35f820680d3177c0b3405da7e200e2002c039000a012602482b2800b01741288069000a5314002801b00ba021c0b08111024a11cc044400580d202bc002408780d2001404380af8a7600e2043c00500ba01a4128866d04e2021a034c05d000a052c057806901f607f401c40fb84a24b241649367041901a6057806909ae02b400240af800a01a402e80fb015e006a07dc273057204942388089830a0a9407a406981124d4c02e827301f6043c00d82b900d211c4092c233054a089208dcbff0d45043e00280ad0217180c01c40fb80ba4c34128408980ba0944986800080bb001402e80fb00020514172930d011104160de820b08e6090a07dc05d0d6e001401c853b0a72006c367808b0cd609ac3838110815f1824056d3ef0071017633086b7000a01740a280878d9e017e29c8038800b02fc082807b000a017635b80af053d001605f81050236042c03d8087021e134426280390c2614d42958251024a18840b2866d001a02b40f380fb00ba001402f82312a860a4a0b2c03901ab122415940958c120592043c0bf020a021c13d80af012a00e2043c0bf020a035412886b705ca021c00889330d9d042e0e5810b048d035633686cf0d6600e4986860301aa15fc0cf411b861a046a0c1c089024f093c03d41118236060c0d2410f821e04440c7810d024d0446088810b030d043e08d8175021e06120c6c11308e608ba0c4c0f302c6094c084418388e608720bec1ff040611cc0fd416b82a6083c23982408003125c000801a82b7034c960815b027204c409a8497003605ac0b88471210d05c6069815b027204d4847416b81a6056c09881351c61056e069815b1c2204ec766415b82d63c1c167815b1ded05ae122807125820a5c060880f1c2205c47aa849702d505c606981411d9905ae183801a82d33ad41a58f3482b73cd412e801081db11cc00d40bf82b602fca1d80ed02b71e1c010414989f215d4970413385da0b84128412383b204c40f041158002064c060846f08ea05c47444003800625aa077c003026503b60018188817f000c05f40e3800606c2070c00303d50376001844881a7000c19040b180060842050c0030411026e0018c828133000c647408990d60a3c008407781a611cc0c6406981a6046c37c81fe80b7175c2f48206805f4a0c00d4021800600bc02d8099140e06d458981c30566031404486032876020461983e108122dcc1d9818328da1f5c989856300d201c4295802100ed016e001802f00b50266001802f056602642028c33018a02c45b98b13036a180c99f83b5152d02660018089012f0314049c2b30103122406e8048805f000c033809314820acc06281b50112180c244943b00921c5c3348afd05fe05f41ca8acb0626026400d80630fae1f642d892990f82068497580ef02b626dc008831b010201a4038819b005d0206001801b0c0612bc33180810b6a253ca0040938006019c15980c5036a58d456586032876071499f8afd136e0c543d3895c80ef000c5988067192101a600180e2805f019c941802f1596006c03485390a5626dc38a8b3080d3019c0cc86010c46162403480a1076101a6300928302921c144198196805f00bc06240638e8a0954ab3402f8912012433481148037000c1148787000600bc00180c50c062544a1d848904fa08a46268c2d0cd20bfc70a82948023031400180110ed200ba008c0030022006c15f806717722edcaba86a500c601a423b807080d3000c5d68baf0a2e2ecc21b848904de1c5c92780770a662ec2031c003057e)))) (q (q (ReplayFast.packedGroup 6 0x99a012c017004a004e29780c4801f005c0078012803f443c1608f5480270b4c16882cf05aa185402685030b16004c03681568027004c16982d5003e005c84d850308b6005400d802128be1a44140401f802600e400ec0e30001005e00b852b0189005e06280170565003602e801b001a149405f40178dca570c3cc83ac80270b5416984fe801b004c006805d0036013400b804f0cd2035200bc6cf0d6a13e428280570a2e143400f84ff09f604a4a744013801a017400d8017008e4b2c00e802d002604c4015402da97600b2023c01b03c2048c000817308e211d414c87f3016d0076142828300270004009825f003a11c41589190802f0b54006805d00e6006c28685170a0a001c00b80b5008e007e1e5809a801b0174282806f034601d4006809505aa01ec00f829d0501007e00d8505026a04c408f80cf0002571400f81790cde018203dc50500de068c0068095261a19c45fb84e6801b01d4282806f00ba006c028800d050601ec09a930d0bc101ee028801b261a0452006c05125824b5c07b800c80eb141403781a300e6014414294cb025501ce026808680df01b403786cb050e0324159406f809a08ea036c745056501ae9f780c480cf116c026928709fa13e42f486690475016616982d5250d009622d861501a601641418285004a1624995405d818a14149f8400f801e016a01ac03500ba036c10e404b8096036c052824480bf03340bb817e80bb00d406d82c7239d01660698283050a125a02bc50509f2019ca2d804f803601fc28b80dc809b180c0624039827e0a0c0694019826a006201acf171ea60af411940339e9e383c7aa849701d900c63488020805704ec01340299d1a494200fc01f08ea11bc72282c31d11007e00e82c30dda445a00ece9108e2494a009c47508de3a241588e5e801b125c08a801a800b472c23991d08003004c0008005003a0034a658072802700340028013003a532c00f400180260014006801d2996000403d866d09aa13e200ec005003a0b6c002800d003a0b54014802b051204d4002800d003a0b54151402b8cc20172014c00d0026060c000401d801a004c014800103060014167801c8053003400e80a9005200ac0ed80df069e50140e3402b800a00a400e800d0026034c13f82d3024e02fc054940500f61adc33086cf095e00c40838109005607da018c17b012206fa015c22f006a058a014c00d056e001200ec00d0026001400e807b005607fc1018031005204d40f940298cbe00a406980d7049a09fc25784d503ea07c4100804f08e2013421c4031802601ec006801f000900ae015800d0546003400281350dea028a015c07b001a093c002401d83da01ec006801d0009007e1278000803b1bd4127817a801b004c00f802b00f6015c00e800d021203fc04e803300620004133866100b2092402e81210106093401c4059802600c403d80011cee0012018c00d005600cc02b801f003a042407f80bf00620012019c057003e0074015800d021203fc05f800500f600cc35b831b059e0044130805f25c100ce02b801f003a00ac006810901fe02fc00981e302f611c408580ad003500360198011001a0c6c002400d80f6016435b801d00ae007c0158005017e034c08680ff059e01ac0db811901d60a44970810b098a0d4408b958f001900ce03d80590d6e007402b801f002600ac7288005049a094c11380d3059e0b541308189041e07c4970809d095e017c019818a80b3015c155801f00b209a407c405980ae007c00e802b037203fc05f82ab0026089432f8e51000a02141338031828209e200ec057003e004c015800505a60b6409982dd02420074018812d017e034c036806f06a206ac1a7833700b2222412c406d849a02f41098e5103c607a412484290d5e013c33d93b50fca1fbc3c7829b029a0ee40f7806d10ca1c2c199406d8cba4b0c0c84031805601ec00282d300ae007c009800104ce043401880be80af00ac0f2805701c9017602884f880af0d441a78337047e075c44481d0809b20a441792d30f4a152c11a4031863600e2015c07b00260014015805700ba0002015c0050606088c03d86c5009a0b343fb885f003e00c4125804f042a004c119802b085219b4069824d050a09140728257104e11cc33c8655095e1f943f487eb0d9e20ac3d188670d52023403a814f0d3221942fc8719079d015e03d804d003e004c119807d048a11cc057801a809b001400f803100f6015c50f8013000a0004044816b009a04b40c6404d8026001405f806d017a02640268113032e040417082dd02fa1abc9da87e50fde0a6c150952f257a05b41a9819c8133004c0028473045e0b84378817c81130224069824d017e031c05e8099041e058c12081590caa0b8416982dd25be07c40818239105220b433b86af0fda221414d869907721cec0af92bd04790266069824d009e0264089819705c207ec9da87e90f46053ca97816c8133013c069824d017e031c4138f7b0fd208b43d1814f2a5e0752044c0fd025a08bc08981b302c5015e00f80ff00ae02fa03ec0050cda0a14057805f02350176142803981ce00e202bc07b000a0c6ca46405386360042026c0bf01fe0b4c0894031800a09dc16780d3006201340a08288809b001400980010cce01747b3403180620012019c4710f5e0132018c2772919007e00f81470062) (q (ReplayFast.packedGroup 5 0xc028909b0519000e008800d000e000c00c81c9000204c400b4003801a0024005800f000e004c0088003003637dc00b8131261a00a200cc00d0012002c00780070026000c00d82b11b32005c34a8052802f002c0038011009a035c0aa930d02dd004e8ca9255056206b2003c0110006002c00381390092150a008c00b001200340c98003000e01240098542801f002c004800d0d1e003c00881e1050a0092008d4cb00a2426a001c00b0012005c0698003050a0ab2001c0170016001c00c800300921502001c01701a60024005801103c20a0c00c8535003e16fc0018a6b0029007e058802680230064008909a8033005c0058009001a01340c9828d0302035c068802300d201b493240178016002400680170032064a00bc00b001204e4009c141004d003e0c994cb0519002e004800b001e0142008c5350189002e005800f901e0072005c009009a0034a948bff001e002c069400f818a0c6c9f7801100364d0c34a802d0239002e0048007001a013418d80d704ce150429f93a10566020420480a1011e0072004c2d1043e025a003c00b00120c6c008800f000e005c00681310272010400982cf00b2007c0324013801e010400481390636004400b800d051a2ffc015934300361a54016400b80120c6c00880170016004c5ff802b2686002418d80110016004c00680170056006c34a800f023a056c01d8001008e0abc0a09046805703c42988066802700340c9853100361a54012400b80120c6c00880f1001e001c00b800d05aa0b3caa5801b0d2a007c0058171011600ec00082c7229e488412e8e908017005c007800700120c6c07882d52a96007c008801b0d2a0b3c0068013027e002a00fc2a725c201ca009c01f0359002e0a088f28013031400b80d3001e00240058007001a0084009802b05a2024a015c0d701a60024005800700560bbc297869d0292064a015c0d701a600ac142827125c20782015c0d701a60474141804500020f5c077816880271a3c17786910035003e00b800d001e004c00d802b01a6035c027819303c200e4142800100620302027c017001e004c01580d7001a013c13385452a520acc372808109124a9c16e898b0191013e009804f0062006a027c017001e004c01580d30042035c14282830cda13e413b824d09d2013c7838e111dee3d7433d93b50fd621a43bd8c02809f1e1c07740479eaa0abc8ca402b8036003418d80110d2a00ac5ff9343005a123408e402d849e52f405d402b801a009405c8139051a00b40ad4025801a064c0f08039005a03040004013801e005c006801301e214c4074806701b2064a009c00f002e003406b80250026) (ReplayFast.packedGroup 3 0x2c001941b092e006c00080050012003c2388e6b056a3922007c2212399001624b801b0002003c008847503f20012008c2190001003e23784731c450036001800d04d6008439e81cc801b031403c8011018a002c001800d0a72022c0078160801b006c001936700424b24348800c8023096c005400f8002006c965808b00ed0036000800f057647440068e6a801f00cc1838e10801b11c48e6400b809a01ac001800b04ea0034003801b259600d4007804b29660072007c46f08e6030c09e805f00010036005805b000609d4026930d09c9002e003812f0039002688782b523a1001e01f80c480070034004800b0022))) (q (ReplayFast.packedGroup 2 0x1c0e640098002000c128800784b60072002c00100060074a5980068003007400080050152069a002c01d000a096c028400784a209b402a804d00da2d42002c0d70003000402680c527de018a000c00b000e003409b812f0002128426d80430cd61f8401e859108ba15ac026802e8003001c006812f026e) (q (ReplayFast.packedGroup 1 0x2430980050002000c010800b000e01b435b829f01664afc5a881df0576343a005c04d00120084309800504ca19a43a7814316a1001e39e80030002) (ReplayFast.packedGroup 0 0x71003a000c0008037009a081c00a874914d2032a000c0c5009a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34389 : (runProg 6 (evenMask 217) (s34389,get4 s34389 0) p34389).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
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
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 51] [40] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [40] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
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
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6704 := (m.poolC false [54, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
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
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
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
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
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
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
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
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h16 h26 h56 h64 h78 h86 h87 h90 h92 h93 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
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
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s34389 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3569,Z7262,(R u1 Z3 1)⟩,⟨Z820,Z4860,Z7727,Z820⟩,⟨Z1608,(R Z5475 u86 86),Z1608,Z1608⟩,⟨(R u109 Z2357 109),Z6714,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z177,Z3793,(R Z7368 u16 16),Z177⟩,⟨Z1025,Z4997,Z1025,Z1025⟩,⟨Z1863,Z5760,Z1863,Z1863⟩,⟨(R u113 Z2603 113),Z6851,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z356,(R Z4244 u124 124),Z7458,Z356⟩,⟨(R u87 Z1200 87),(R (R Z5138 u78 78) u93 93),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2047,(R Z6064 u92 92),Z2047,Z2047⟩,⟨(R u64 (R u56 Z2854 56) 64),Z6963,(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨(R u43 Z530 43),(R Z4698 u124 124),Z7599,(R u43 Z530 43)⟩,⟨(R Z1408 u92 92),Z5298,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2226 107),Z6350,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u64 (R u56 Z3272 56) 64),Z7138,(R u64 (R u56 Z3272 56) 64),(R u64 (R u56 Z3272 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3615,(R Z7300 u16 16),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4891 u124 124),(R Z7759 u92 92),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1674 u92 92) u128 128),(R Z5654 u93 93),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨Z2479,Z6755,Z2479,Z2479⟩⟩,⟨⟨(R u1 Z201 1),Z3866,Z7399,(R u1 Z201 1)⟩,⟨Z1096,Z5028,Z1096,Z1096⟩,⟨Z1913,Z5789,Z1913,Z1913⟩,⟨(R (R Z2676 u120 120) u124 124),Z6899,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z383,(R (R Z4358 u86 86) u124 124),Z7490,Z383⟩,⟨(R (R Z1253 u86 86) u120 120),(R Z5164 u78 78),(R (R Z1253 u86 86) u120 120),(R (R Z1253 u86 86) u120 120)⟩,⟨(R u56 Z2066 56),Z6176,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R (R Z2996 u90 90) u124 124),Z6980,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4748 u124 124),(R Z7633 u92 92),(R Z588 u16 16)⟩,⟨(R u26 Z1426 26),Z5358,(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u43 Z2243 43),Z6442,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3353,(R Z7184 u16 16),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3671,(R Z7323 u16 16),(R u65 Z67 65)⟩,⟨(R u87 Z969 87),(R (R Z4918 u78 78) u124 124),Z7788,(R u87 Z969 87)⟩,⟨Z1770,Z5693,Z1770,Z1770⟩,⟨(R u113 Z2515 113),Z6784,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z258,(R Z4038 u124 124),Z7421,Z258⟩,⟨Z1112,(R Z5063 u78 78),Z1112,Z1112⟩,⟨Z1967,Z5838,Z1967,Z1967⟩,⟨(R u113 Z2726 113),(R Z6920 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z399,(R Z4528 u93 93),Z7532,Z399⟩,⟨(R u26 Z1314 26),(R Z5193 u86 86),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R Z2099 u120 120),(R Z6246 u16 16),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨Z3105,Z7003,Z3105,Z3105⟩⟩,⟨⟨(R u45 Z622 45),(R Z4773 u93 93),Z7656,(R u45 Z622 45)⟩,⟨Z1488,Z5392,Z1488,Z1488⟩,⟨(R u45 Z2297 45),Z6498,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3434,(R Z7217 u92 92),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3715,(R Z7347 u16 16),(R u65 Z130 65)⟩,⟨Z999,Z4951,Z999,Z999⟩,⟨(R u107 Z1827 107),(R Z5727 u93 93),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2549 113),Z6813,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z305,(R Z4150 u78 78),Z7440,Z305⟩,⟨(R u87 Z1184 87),(R (R Z5090 u78 78) u86 86),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1991,Z5996,Z1991,Z1991⟩,⟨Z2830,Z6938,Z2830,Z2830⟩⟩,⟨⟨Z472,Z4572,Z7574,Z472⟩,⟨(R u26 Z1330 26),Z5253,(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨Z2201,Z6304,Z2201,Z2201⟩,⟨(R (R u126 Z3207 126) u128 128),Z7031,(R (R u126 Z3207 126) u128 128),(R (R u126 Z3207 126) u128 128)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4810 u86 86) u124 124),(R Z7689 u92 92),(R Z748 u16 16)⟩,⟨Z1572,(R Z5449 u86 86),Z1572,Z1572⟩,⟨(R u109 Z2320 109),Z6580,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3491,Z7243,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3575,Z7273,(R u65 Z21 65)⟩,⟨(R Z824 u78 78),Z4867,(R Z7735 u92 92),(R Z824 u78 78)⟩,⟨(R u87 Z1618 87),(R (R Z5485 u86 86) u124 124),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z6719,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z184,Z3817,(R Z7379 u16 16),Z184⟩,⟨Z1034,(R Z5004 u93 93),Z1034,Z1034⟩,⟨Z1876,(R Z5765 u124 124),Z1876,Z1876⟩,⟨(R u113 Z2616 113),Z6865,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z363,Z4294,Z7468,Z363⟩,⟨Z1215,(R (R (R Z5145 u78 78) u93 93) u124 124),Z1215,Z1215⟩,⟨(R u56 Z2052 56),Z6072,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u64 (R u56 Z2860 56) 64),Z6967,(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4727 u124 124),Z7603,(R u107 Z547 107)⟩,⟨Z1412,Z5306,Z1412,Z1412⟩,⟨(R u107 Z2230 107),Z6404,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u64 Z3283 64),Z7142,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3632,(R Z7304 u16 16),(R u1 Z38 1)⟩,⟨Z906,(R Z4902 u124 124),Z7771,Z906⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5660 u93 93) u124 124),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2485 u128 128),(R Z6766 u16 16),(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨(R u65 Z226 65),Z3881,Z7405,(R u65 Z226 65)⟩,⟨Z1100,Z5036,Z1100,Z1100⟩,⟨(R u109 Z1930 109),Z5797,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2681,Z6905,Z2681,Z2681⟩⟩,⟨⟨Z387,Z4474,(R Z7502 u92 92),Z387⟩,⟨Z1267,(R (R Z5169 u78 78) u124 124),Z1267,Z1267⟩,⟨Z2076,Z6188,Z2076,Z2076⟩,⟨(R u43 Z3018 43),Z6986,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z592,(R (R Z4753 u78 78) u86 86),Z7639,Z592⟩,⟨Z1430,(R (R Z5370 u93 93) u124 124),Z1430,Z1430⟩,⟨(R u43 Z2247 43),(R Z6454 u92 92),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3373,Z7190,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3677,(R Z7328 u16 16),(R u65 Z71 65)⟩,⟨Z982,Z4925,Z7810,Z982⟩,⟨Z1774,Z5701,Z1774,Z1774⟩,⟨(R u113 Z2519 113),Z6788,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z267,Z4074,Z7426,Z267⟩,⟨Z1116,(R Z5068 u78 78),Z1116,Z1116⟩,⟨Z1976,(R Z5851 u124 124),Z1976,Z1976⟩,⟨(R Z2759 u62 62),(R Z6924 u16 16),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z404,(R (R Z4542 u93 93) u124 124),Z7536,Z404⟩,⟨(R u26 Z1318 26),Z5199,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6266 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u126 (R u109 Z3139 109) 126),Z7007,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4781 u124 124),Z7665,(R u109 Z659 109)⟩,⟨Z1519,(R Z5400 u124 124),Z1519,Z1519⟩,⟨(R u45 Z2306 45),Z6520,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3451,Z7225,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z158,Z3733,(R (R Z7353 u16 16) u92 92),Z158⟩,⟨Z1003,(R Z4958 u86 86),Z1003,Z1003⟩,⟨Z1840,(R (R Z5735 u93 93) u124 124),Z1840,Z1840⟩,⟨(R u113 Z2553 113),Z6822,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z330,(R (R Z4178 u78 78) u124 124),(R Z7445 u92 92),Z330⟩,⟨(R u87 Z1188 87),(R (R Z5094 u78 78) u86 86),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1996,Z6032,Z1996,Z1996⟩,⟨(R u56 Z2841 56),Z6942,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z489,Z4588,Z7580,Z489⟩,⟨Z1362,(R Z5263 u93 93),Z1362,Z1362⟩,⟨Z2205,(R Z6312 u92 92),Z2205,Z2205⟩,⟨Z3211,(R Z7056 u16 16),Z3211,Z3211⟩⟩,⟨⟨Z753,Z4841,(R Z7695 u92 92),Z753⟩,⟨Z1578,(R (R Z5458 u86 86) u93 93),Z1578,Z1578⟩,⟨(R u109 Z2325 109),Z6614,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3505,(R Z7248 u92 92),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3591,Z7290,(R u65 Z25 65)⟩,⟨(R Z829 u78 78),(R Z4873 u124 124),(R Z7739 u92 92),(R Z829 u78 78)⟩,⟨(R u64 Z1638 64),(R Z5493 u86 86),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6726,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z188,Z3854,(R Z7384 u16 16),Z188⟩,⟨(R Z1039 u92 92),(R Z5011 u93 93),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1883,(R Z5771 u124 124),Z1883,Z1883⟩,⟨(R u56 Z2645 56),Z6874,(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨Z372,(R (R Z4326 u86 86) u93 93),Z7475,Z372⟩,⟨(R u56 Z1219 56),(R Z5152 u78 78),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u56 Z2057 56),Z6086,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u113 Z2934 113),(R Z6972 u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u107 Z556 107),Z4735,Z7613,(R u107 Z556 107)⟩,⟨(R u26 Z1417 26),(R Z5317 u86 86),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u107 Z2235 107),(R Z6412 u92 92),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3325,(R Z7173 u16 16),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3645,(R (R Z7310 u16 16) u92 92),(R u1 Z42 1)⟩,⟨(R Z932 u86 86),(R Z4909 u78 78),Z7777,(R Z932 u86 86)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5667,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2507 113),(R Z6774 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3886,(R Z7413 u92 92),(R u65 Z233 65)⟩,⟨Z1104,Z5046,Z1104,Z1104⟩,⟨Z1950,(R Z5808 u124 124),Z1950,Z1950⟩,⟨(R u113 Z2708 113),Z6909,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z391,Z4494,Z7513,Z391⟩,⟨(R Z1304 u90 90),(R (R Z5175 u78 78) u124 124),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2082,Z6214,Z2082,Z2082⟩,⟨(R u107 Z3044 107),(R Z6992 u92 92),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z609,(R Z4759 u78 78),(R Z7644 u92 92),Z609⟩,⟨Z1438,Z5375,Z1438,Z1438⟩,⟨(R u43 Z2251 43),Z6462,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3388,Z7194,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3683,(R Z7335 u16 16),(R u1 Z92 1)⟩,⟨Z991,(R Z4934 u124 124),Z7819,Z991⟩,⟨Z1781,(R Z5710 u93 93),Z1781,Z1781⟩,⟨(R u49 Z2523 49),(R Z6796 u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4084,Z7430,(R (R Z294 u78 78) u86 86)⟩,⟨(R u87 Z1176 87),(R Z5076 u78 78),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1983,(R Z5867 u124 124),Z1983,Z1983⟩,⟨Z2787,(R Z6929 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z434 65),Z4554,Z7559,(R u65 Z434 65)⟩,⟨(R u26 Z1322 26),(R (R Z5211 u86 86) u93 93),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2155,(R Z6278 u16 16),Z2155,Z2155⟩,⟨(R u126 Z3191 126),Z7017,(R u126 Z3191 126),(R u126 Z3191 126)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4788 u93 93),Z7673,(R Z693 u16 16)⟩,⟨(R u26 Z1524 26),Z5411,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u45 Z2312 45),(R Z6542 u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3456,Z7230,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z163,Z3758,(R (R Z7357 u16 16) u92 92),Z163⟩,⟨Z1007,(R (R Z4963 u86 86) u124 124),Z1007,Z1007⟩,⟨Z1850,(R (R Z5744 u93 93) u124 124),Z1850,Z1850⟩,⟨(R u113 Z2557 113),Z6831,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u87 Z336 87),(R Z4193 u86 86),(R Z7449 u92 92),(R u87 Z336 87)⟩,⟨(R u87 Z1192 87),(R (R (R Z5099 u78 78) u86 86) u124 124),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2018,Z6042,Z2018,Z2018⟩,⟨(R u64 (R u56 Z2845 56) 64),(R Z6949 u92 92),(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R Z4640 u124 124),Z7586,(R (R Z508 u78 78) u90 90)⟩,⟨Z1381,Z5271,Z1381,Z1381⟩,⟨(R u43 Z2213 43),Z6320,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z3258 u128 128),Z7098,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z775,Z4848,Z7703,Z775⟩,⟨Z1588,(R Z5464 u86 86),Z1588,Z1588⟩,⟨Z2329,Z6638,Z2329,Z2329⟩,⟨Z3522,(R Z7253 u92 92),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3608,(R Z7296 u16 16),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4882,(R Z7746 u92 92),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1654,(R (R Z5500 u86 86) u124 124),Z1654,Z1654⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6739,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z193,Z3861,(R Z7390 u16 16),Z193⟩,⟨(R Z1065 u23 23),Z5020,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1887,Z5778,Z1887,Z1887⟩,⟨Z2652,Z6888,Z2652,Z2652⟩⟩,⟨⟨(R Z379 u16 16),(R Z4334 u86 86),Z7481,(R Z379 u16 16)⟩,⟨(R u87 Z1232 87),(R Z5158 u78 78),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2062,Z6134,Z2062,Z2062⟩,⟨Z2949,Z6976,Z2949,Z2949⟩⟩,⟨⟨Z565,Z4741,Z7623,Z565⟩,⟨Z1422,(R (R Z5324 u86 86) u124 124),Z1422,Z1422⟩,⟨(R u107 Z2239 107),Z6428,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3337,(R (R Z7178 u16 16) u92 92),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3656,(R Z7316 u16 16),(R u65 Z63 65)⟩,⟨(R Z959 u23 23),(R Z4913 u78 78),Z7783,(R Z959 u23 23)⟩,⟨Z1754,Z5682,Z1754,Z1754⟩,⟨(R u113 Z2511 113),Z6780,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z247,Z4004,Z7417,Z247⟩,⟨Z1108,(R Z5057 u78 78),Z1108,Z1108⟩,⟨Z1962,Z5827,Z1962,Z1962⟩,⟨(R u113 Z2718 113),Z6915,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z395,Z4510,(R Z7526 u92 92),Z395⟩,⟨(R u26 Z1310 26),(R Z5182 u78 78),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2090,(R Z6236 u16 16),Z2090,Z2090⟩,⟨(R u64 Z3065 64),(R Z6998 u92 92),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R Z615 u92 92),(R Z4767 u78 78),(R Z7650 u92 92),(R Z615 u92 92)⟩,⟨Z1477,Z5381,Z1477,Z1477⟩,⟨(R u107 Z2272 107),Z6486,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3395,Z7200,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3708,(R Z7341 u16 16),(R u65 Z117 65)⟩,⟨Z995,Z4942,Z7844,Z995⟩,⟨Z1807,(R Z5719 u93 93),Z1807,Z1807⟩,⟨(R u49 Z2528 49),Z6806,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R Z4130 u78 78) u86 86),Z7435,(R (R Z298 u78 78) u86 86)⟩,⟨(R u87 Z1180 87),(R Z5080 u78 78),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1987,Z5978,Z1987,Z1987⟩,⟨(R Z2813 u23 23),Z6934,(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R u65 Z449 65),Z4564,Z7570,(R u65 Z449 65)⟩,⟨(R u26 Z1326 26),(R (R Z5219 u86 86) u124 124),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2178,Z6296,Z2178,Z2178⟩,⟨(R u126 Z3203 126),Z7024,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z697 u16 16),Z4798,Z7680,(R Z697 u16 16)⟩,⟨(R u26 Z1531 26),(R Z5445 u86 86),(R u26 Z1531 26),(R u26 Z1531 26)⟩,⟨(R u109 Z2316 109),(R Z6556 u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3463,(R Z7238 u92 92),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z167,Z3763,(R Z7364 u16 16),Z167⟩,⟨Z1018,Z4993,Z1018,Z1018⟩,⟨Z1859,Z5754,Z1859,Z1859⟩,⟨(R u49 Z2579 49),(R Z6843 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u87 Z346 87),(R Z4210 u93 93),Z7454,(R u87 Z346 87)⟩,⟨(R u87 Z1196 87),(R Z5132 u78 78),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2038,Z6056,Z2038,Z2038⟩,⟨(R u56 Z2850 56),Z6959,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z512,(R Z4664 u124 124),(R Z7593 u92 92),Z512⟩,⟨Z1397,Z5286,Z1397,Z1397⟩,⟨(R u43 Z2222 43),Z6338,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3263,(R Z7128 u92 92),Z3263,Z3263⟩⟩,⟨⟨Z810,(R Z4854 u93 93),Z7718,Z810⟩,⟨Z1604,(R Z5468 u86 86),Z1604,Z1604⟩,⟨(R u45 Z2334 45),Z6674,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3534,Z7258,Z3534,Z3534⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3570,Z7263,(R u1 Z18 1)⟩,⟨Z821,Z4862,Z7728,Z821⟩,⟨(R u87 Z1615 87),(R (R Z5478 u86 86) u124 124),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z6715 u16 16),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z178,Z3794,(R Z7373 u16 16),Z178⟩,⟨Z1027,(R Z4999 u124 124),Z1027,Z1027⟩,⟨Z1869,Z5761,Z1869,Z1869⟩,⟨(R u113 Z2604 113),Z6852,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z357,Z4252,Z7459,Z357⟩,⟨Z1201,(R (R Z5140 u78 78) u93 93),Z1201,Z1201⟩,⟨Z2048,Z6066,Z2048,Z2048⟩,⟨(R u64 (R u56 Z2855 56) 64),Z6964,(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4700 u124 124),Z7600,(R u43 Z531 43)⟩,⟨(R Z1409 u92 92),(R Z5300 u124 124),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2227 107),Z6356,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u64 (R u56 Z3273 56) 64),Z7139,(R u64 (R u56 Z3273 56) 64),(R u64 (R u56 Z3273 56) 64)⟩⟩⟩,⟨⟨⟨Z35,Z3616,(R Z7301 u16 16),Z35⟩,⟨Z883,Z4893,(R Z7763 u92 92),Z883⟩,⟨(R Z1675 u128 128),(R Z5655 u93 93),(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R Z2482 u128 128),Z6758,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R u1 Z206 1),Z3868,Z7400,(R u1 Z206 1)⟩,⟨Z1097,Z5031,Z1097,Z1097⟩,⟨(R u109 Z1918 109),Z5791,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2677 u120 120),(R Z6901 u16 16),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z384,(R (R Z4360 u86 86) u124 124),(R Z7491 u92 92),Z384⟩,⟨Z1254,(R Z5165 u78 78),Z1254,Z1254⟩,⟨Z2067,Z6178,Z2067,Z2067⟩,⟨Z2999,(R Z6982 u92 92),Z2999,Z2999⟩⟩,⟨⟨Z589,Z4750,Z7634,Z589⟩,⟨(R u26 Z1427 26),(R Z5360 u124 124),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u43 Z2244 43),Z6444,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3357,(R Z7185 u16 16),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3672,(R Z7325 u16 16),(R u65 Z68 65)⟩,⟨Z970,(R Z4920 u78 78),Z7789,Z970⟩,⟨Z1771,(R Z5695 u124 124),Z1771,Z1771⟩,⟨(R u113 Z2516 113),Z6785,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z261,(R Z4040 u124 124),Z7423,Z261⟩,⟨Z1113,(R Z5064 u78 78),Z1113,Z1113⟩,⟨Z1969,(R Z5840 u124 124),Z1969,Z1969⟩,⟨Z2731,(R Z6921 u16 16),Z2731,Z2731⟩⟩,⟨⟨Z400,(R Z4532 u93 93),Z7533,Z400⟩,⟨(R u26 Z1315 26),Z5196,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R Z2100 u120 120),(R Z6248 u16 16),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u45 Z3121 45),Z7004,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u45 Z628 45),Z4774,Z7657,(R u45 Z628 45)⟩,⟨Z1489,(R Z5394 u124 124),Z1489,Z1489⟩,⟨(R u45 Z2299 45),Z6506,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3436,Z7218,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z139,Z3716,(R Z7348 u16 16),Z139⟩,⟨Z1000,(R Z4954 u86 86),Z1000,Z1000⟩,⟨(R u107 Z1828 107),(R (R Z5729 u93 93) u124 124),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2550 113),Z6814,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z309,(R Z4152 u78 78),Z7441,Z309⟩,⟨(R u87 Z1185 87),(R (R (R Z5091 u78 78) u86 86) u93 93),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1993,Z6009,Z1993,Z1993⟩,⟨(R u87 Z2831 87),Z6939,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u26 Z475 26),(R Z4578 u124 124),Z7576,(R u26 Z475 26)⟩,⟨(R u26 Z1333 26),(R Z5255 u124 124),(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨Z2202,Z6306,Z2202,Z2202⟩,⟨(R (R u126 Z3208 126) u128 128),Z7032,(R (R u126 Z3208 126) u128 128),(R (R u126 Z3208 126) u128 128)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4812 u86 86),(R Z7691 u92 92),(R Z749 u16 16)⟩,⟨Z1573,(R (R Z5451 u86 86) u124 124),Z1573,Z1573⟩,⟨(R u109 Z2322 109),Z6582,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3498,Z7244,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3578,Z7285,(R u65 Z22 65)⟩,⟨(R Z825 u78 78),Z4868,(R Z7736 u92 92),(R Z825 u78 78)⟩,⟨Z1625,(R Z5487 u86 86),Z1625,Z1625⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6722,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z185,Z3823,(R Z7380 u16 16),Z185⟩,⟨(R Z1036 u92 92),(R Z5006 u93 93),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1879,Z5767,Z1879,Z1879⟩,⟨(R u113 Z2617 113),Z6869,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z365,Z4310,Z7469,Z365⟩,⟨(R u56 Z1216 56),(R (R Z5147 u78 78) u93 93),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2053,Z6074,Z2053,Z2053⟩,⟨Z2893,Z6968,Z2893,Z2893⟩⟩,⟨⟨(R u107 Z548 107),(R Z4728 u124 124),Z7607,(R u107 Z548 107)⟩,⟨(R u26 Z1414 26),(R Z5311 u124 124),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u107 Z2232 107),Z6406,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u64 (R u56 Z3284 56) 64),Z7143,(R u64 (R u56 Z3284 56) 64),(R u64 (R u56 Z3284 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3633,(R Z7305 u16 16),(R u1 Z39 1)⟩,⟨Z925,(R Z4904 u78 78),Z7772,Z925⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5662 u93 93),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R Z2486 u128 128),(R Z6767 u16 16),(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨(R u65 Z227 65),Z3882,Z7406,(R u65 Z227 65)⟩,⟨Z1101,(R Z5039 u124 124),Z1101,Z1101⟩,⟨(R u109 Z1931 109),(R Z5799 u124 124),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2688 49),Z6906,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z388,Z4476,Z7503,Z388⟩,⟨Z1296,(R Z5171 u78 78),Z1296,Z1296⟩,⟨Z2077,(R Z6194 u92 92),Z2077,Z2077⟩,⟨(R u107 Z3037 107),Z6987,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z596,(R Z4756 u78 78),Z7640,Z596⟩,⟨Z1431,(R Z5372 u93 93),Z1431,Z1431⟩,⟨(R u43 Z2248 43),(R Z6456 u92 92),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3375,Z7191,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z87,Z3679,(R Z7330 u16 16),Z87⟩,⟨Z986,(R Z4926 u93 93),Z7812,Z986⟩,⟨Z1778,(R Z5706 u124 124),Z1778,Z1778⟩,⟨(R u113 Z2520 113),Z6789,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z270,Z4076,Z7427,Z270⟩,⟨Z1117,(R (R Z5070 u78 78) u124 124),Z1117,Z1117⟩,⟨Z1979,(R Z5854 u124 124),Z1979,Z1979⟩,⟨(R u126 Z2768 126),(R Z6925 u16 16),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z405,(R (R Z4544 u93 93) u124 124),Z7537,Z405⟩,⟨(R u26 Z1319 26),(R Z5205 u124 124),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6270 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u109 Z3143 109),Z7012,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4783,Z7667,(R (R Z665 u78 78) u93 93)⟩,⟨(R u26 Z1520 26),(R Z5405 u124 124),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u45 Z2309 45),Z6526,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3452,Z7227,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z159,Z3737,(R (R Z7354 u16 16) u92 92),Z159⟩,⟨Z1004,(R Z4959 u86 86),Z1004,Z1004⟩,⟨Z1841,(R Z5738 u93 93),Z1841,Z1841⟩,⟨(R u113 Z2554 113),Z6824,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z333,(R (R Z4180 u78 78) u124 124),(R Z7446 u92 92),Z333⟩,⟨(R u87 Z1189 87),(R (R Z5095 u78 78) u86 86),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2006,Z6034,Z2006,Z2006⟩,⟨(R u64 (R u56 Z2842 56) 64),Z6943,(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨Z500,Z4590,Z7581,Z500⟩,⟨Z1365,(R (R Z5265 u93 93) u124 124),Z1365,Z1365⟩,⟨Z2206,Z6314,Z2206,Z2206⟩,⟨(R u64 Z3220 64),Z7070,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z772,Z4843,Z7697,Z772⟩,⟨Z1579,(R (R Z5459 u86 86) u93 93),Z1579,Z1579⟩,⟨(R u109 Z2326 109),Z6616,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3506,(R Z7249 u92 92),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3594,(R Z7293 u16 16),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4876,(R Z7741 u92 92),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u64 Z1643 64),(R Z5494 u86 86),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6727,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z189,Z3858,(R Z7385 u16 16),Z189⟩,⟨(R Z1040 u92 92),Z5012,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1884,Z5773,Z1884,Z1884⟩,⟨(R u56 Z2646 56),Z6876,(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4328 u86 86) u93 93),Z7476,(R Z375 u16 16)⟩,⟨(R u56 Z1220 56),(R (R Z5154 u78 78) u124 124),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2058,Z6088,Z2058,Z2058⟩,⟨(R u113 Z2937 113),Z6973,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4736 u86 86),Z7614,(R u107 Z557 107)⟩,⟨Z1418,(R Z5320 u86 86),Z1418,Z1418⟩,⟨(R u107 Z2236 107),Z6414,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3327,(R Z7175 u16 16),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3652,(R Z7311 u16 16),(R u1 Z44 1)⟩,⟨(R (R Z934 u86 86) u90 90),(R (R Z4910 u78 78) u93 93),Z7778,(R (R Z934 u86 86) u90 90)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5669 u124 124),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2508 113),(R Z6775 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z3980 u78 78),Z7414,(R u65 Z237 65)⟩,⟨Z1105,(R Z5048 u124 124),Z1105,Z1105⟩,⟨Z1955,(R Z5815 u124 124),Z1955,Z1955⟩,⟨(R u113 Z2712 113),Z6910,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z392,Z4496,Z7516,Z392⟩,⟨(R (R Z1305 u90 90) u93 93),(R Z5177 u78 78),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨Z2084,Z6218,Z2084,Z2084⟩,⟨(R u107 Z3045 107),(R Z6993 u92 92),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z612 u92 92),(R Z4762 u78 78),(R Z7647 u92 92),(R Z612 u92 92)⟩,⟨Z1467,Z5376,Z1467,Z1467⟩,⟨(R u43 Z2252 43),Z6466,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3392,Z7196,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3684,(R Z7336 u16 16),(R u1 Z100 1)⟩,⟨Z992,Z4936,Z7823,Z992⟩,⟨Z1782,(R Z5711 u93 93),Z1782,Z1782⟩,⟨(R u49 Z2524 49),Z6797,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z295 u78 78),Z4102,Z7431,(R Z295 u78 78)⟩,⟨(R u87 Z1177 87),(R (R Z5077 u78 78) u93 93),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1984,Z5956,Z1984,Z1984⟩,⟨(R u56 Z2789 56),(R Z6930 u16 16),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R u65 Z437 65),Z4556,Z7567,(R u65 Z437 65)⟩,⟨(R u26 Z1323 26),(R Z5212 u86 86),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2175,(R Z6280 u16 16),Z2175,Z2175⟩,⟨(R u126 Z3193 126),Z7018,(R u126 Z3193 126),(R u126 Z3193 126)⟩⟩,⟨⟨(R Z694 u16 16),Z4789,Z7674,(R Z694 u16 16)⟩,⟨(R u26 Z1525 26),(R Z5416 u124 124),(R u26 Z1525 26),(R u26 Z1525 26)⟩,⟨(R u109 Z2313 109),(R Z6550 u92 92),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3458,Z7234,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z164,Z3759,(R (R Z7358 u16 16) u92 92),Z164⟩,⟨Z1008,(R Z4965 u86 86),Z1008,Z1008⟩,⟨Z1853,(R Z5746 u93 93),Z1853,Z1853⟩,⟨(R u113 Z2558 113),Z6833,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u87 Z340 87),(R Z4195 u86 86),(R Z7450 u92 92),(R u87 Z340 87)⟩,⟨(R u87 Z1193 87),(R (R Z5101 u78 78) u86 86),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2020,Z6044,Z2020,Z2020⟩,⟨(R u56 Z2846 56),Z6950,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R Z509 u90 90),Z4648,(R Z7588 u92 92),(R Z509 u90 90)⟩,⟨Z1382,(R Z5274 u124 124),Z1382,Z1382⟩,⟨(R u43 Z2214 43),Z6332,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z3260 u128 128),(R Z7108 u92 92),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z776,(R Z4849 u93 93),Z7707,Z776⟩,⟨Z1591,(R Z5465 u86 86),Z1591,Z1591⟩,⟨(R u45 Z2330 45),Z6654,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3524,(R Z7254 u92 92),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3610,(R (R Z7297 u16 16) u92 92),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4884,(R Z7754 u92 92),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1659,(R Z5502 u86 86),Z1659,Z1659⟩,⟨Z2435,(R Z6748 u16 16),Z2435,Z2435⟩⟩,⟨⟨Z194,Z3862,(R Z7392 u16 16),Z194⟩,⟨(R Z1068 u23 23),Z5021,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1888,(R Z5780 u124 124),Z1888,Z1888⟩,⟨Z2664,Z6889,Z2664,Z2664⟩⟩,⟨⟨Z380,(R Z4338 u86 86),Z7483,Z380⟩,⟨(R u87 Z1233 87),(R Z5159 u78 78),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R u56 Z2063 56),Z6136,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u26 Z2962 26),Z6977,(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨Z579,Z4743,Z7625,Z579⟩,⟨Z1423,(R Z5326 u86 86),Z1423,Z1423⟩,⟨(R u107 Z2240 107),Z6430,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3339,(R Z7179 u16 16),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3660,(R Z7320 u16 16),(R u65 Z64 65)⟩,⟨Z960,(R Z4914 u78 78),Z7784,Z960⟩,⟨Z1755,(R Z5684 u124 124),Z1755,Z1755⟩,⟨(R u113 Z2512 113),Z6781,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z249,(R Z4006 u93 93),Z7418,Z249⟩,⟨Z1109,(R (R Z5058 u78 78) u86 86),Z1109,Z1109⟩,⟨Z1964,(R Z5829 u124 124),Z1964,Z1964⟩,⟨(R u113 Z2719 113),(R Z6917 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z396,Z4512,(R Z7527 u92 92),Z396⟩,⟨(R u26 Z1311 26),(R (R Z5184 u78 78) u124 124),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2093,(R Z6238 u16 16),Z2093,Z2093⟩,⟨Z3067,(R Z6999 u92 92),Z3067,Z3067⟩⟩,⟨⟨(R Z616 u92 92),Z4768,Z7653,(R Z616 u92 92)⟩,⟨Z1479,Z5382,Z1479,Z1479⟩,⟨(R u107 Z2273 107),Z6488,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3399,(R Z7205 u92 92),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3710,(R (R Z7343 u16 16) u92 92),(R u65 Z118 65)⟩,⟨Z996,Z4946,Z7846,Z996⟩,⟨(R u107 Z1815 107),(R Z5720 u93 93),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2529 49),Z6807,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),(R Z4142 u78 78),Z7436,(R (R Z299 u78 78) u86 86)⟩,⟨(R u87 Z1181 87),(R Z5083 u78 78),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1988,Z5986,Z1988,Z1988⟩,⟨Z2827,Z6935,Z2827,Z2827⟩⟩,⟨⟨Z459,Z4566,Z7571,Z459⟩,⟨(R u26 Z1327 26),(R Z5221 u86 86),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2179,Z6298,Z2179,Z2179⟩,⟨(R u126 Z3204 126),Z7027,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z724,(R Z4801 u86 86),Z7682,Z724⟩,⟨Z1533,(R Z5446 u86 86),Z1533,Z1533⟩,⟨(R u109 Z2317 109),(R Z6562 u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3464,Z7239,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z172,Z3764,(R Z7365 u16 16),Z172⟩,⟨Z1019,Z4994,Z1019,Z1019⟩,⟨Z1860,Z5755,Z1860,Z1860⟩,⟨(R u49 Z2588 49),Z6848,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z348,(R Z4212 u93 93),Z7455,Z348⟩,⟨(R u87 Z1197 87),(R Z5133 u78 78),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2043,Z6058,Z2043,Z2043⟩,⟨(R u64 (R u56 Z2851 56) 64),Z6960,(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨(R u43 Z519 43),Z4672,(R Z7595 u92 92),(R u43 Z519 43)⟩,⟨Z1401,(R Z5289 u124 124),Z1401,Z1401⟩,⟨(R u43 Z2223 43),Z6340,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u64 (R u56 Z3269 56) 64),(R Z7132 u92 92),(R u64 (R u56 Z3269 56) 64),(R u64 (R u56 Z3269 56) 64)⟩⟩,⟨⟨Z811,(R (R Z4856 u93 93) u124 124),Z7719,Z811⟩,⟨Z1605,(R (R Z5470 u86 86) u124 124),Z1605,Z1605⟩,⟨(R u45 Z2336 45),Z6694,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3546,Z7259,Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3572,Z7268,(R u65 Z19 65)⟩,⟨Z822,Z4863,(R Z7733 u92 92),Z822⟩,⟨(R u87 Z1616 87),(R Z5480 u86 86),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 Z2360 109),Z6716,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z181,Z3799,(R Z7375 u16 16),Z181⟩,⟨Z1028,Z5001,Z1028,Z1028⟩,⟨Z1873,Z5762,Z1873,Z1873⟩,⟨(R u113 Z2605 113),Z6853,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z359,(R Z4270 u93 93),Z7464,Z359⟩,⟨Z1213,(R (R Z5142 u78 78) u93 93),Z1213,Z1213⟩,⟨Z2049,Z6068,Z2049,Z2049⟩,⟨(R u64 (R u56 Z2857 56) 64),Z6965,(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨(R u107 Z542 107),Z4708,Z7601,(R u107 Z542 107)⟩,⟨(R Z1410 u92 92),Z5302,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2228 107),(R Z6364 u92 92),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u64 (R u56 Z3281 56) 64),Z7140,(R u64 (R u56 Z3281 56) 64),(R u64 (R u56 Z3281 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3618,(R Z7302 u16 16),(R u1 Z36 1)⟩,⟨(R u26 Z894 26),(R Z4895 u124 124),(R Z7764 u92 92),(R u26 Z894 26)⟩,⟨(R (R Z1676 u92 92) u128 128),(R Z5656 u93 93),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨Z2483,Z6759,Z2483,Z2483⟩⟩,⟨⟨(R u65 Z221 65),Z3875,(R Z7401 u92 92),(R u65 Z221 65)⟩,⟨Z1098,(R Z5033 u124 124),Z1098,Z1098⟩,⟨(R u109 Z1924 109),(R Z5793 u124 124),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R (R Z2679 u120 120) u124 124),Z6902,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z385,(R Z4470 u93 93),Z7492,Z385⟩,⟨(R u26 Z1255 26),(R Z5166 u78 78),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u56 Z2068 56),Z6182,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u43 Z3005 43),Z6983,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4751 u78 78),Z7635,(R Z590 u16 16)⟩,⟨(R u26 Z1428 26),(R Z5363 u93 93),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u43 Z2245 43),Z6450,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3359,(R Z7186 u16 16),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3674,(R Z7326 u16 16),(R u65 Z69 65)⟩,⟨Z971,Z4921,Z7791,Z971⟩,⟨Z1772,Z5697,Z1772,Z1772⟩,⟨(R u113 Z2517 113),Z6786,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z262,Z4048,(R Z7424 u92 92),Z262⟩,⟨Z1114,(R Z5065 u78 78),Z1114,Z1114⟩,⟨Z1972,Z5842,Z1972,Z1972⟩,⟨Z2734,(R (R Z6922 u16 16) u92 92),Z2734,Z2734⟩⟩,⟨⟨Z402,(R Z4534 u93 93),Z7534,Z402⟩,⟨(R u26 Z1316 26),(R Z5197 u93 93),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R Z2101 u120 120),(R (R Z6254 u16 16) u92 92),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u126 (R u109 Z3134 109) 126),Z7005,(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨(R u45 Z634 45),Z4776,Z7658,(R u45 Z634 45)⟩,⟨Z1490,Z5396,Z1490,Z1490⟩,⟨(R u45 Z2300 45),Z6514,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3437,Z7219,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z141,Z3719,(R Z7349 u16 16),Z141⟩,⟨Z1001,(R Z4956 u86 86),Z1001,Z1001⟩,⟨Z1833,(R Z5731 u93 93),Z1833,Z1833⟩,⟨(R u113 Z2551 113),(R Z6819 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z321 u23 23),(R Z4158 u78 78),Z7442,(R Z321 u23 23)⟩,⟨(R u87 Z1186 87),(R (R Z5092 u78 78) u86 86),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1994,Z6014,Z1994,Z1994⟩,⟨(R u87 Z2833 87),Z6940,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u26 Z476 26),(R Z4580 u124 124),(R Z7578 u92 92),(R u26 Z476 26)⟩,⟨Z1360,(R Z5258 u93 93),Z1360,Z1360⟩,⟨Z2203,Z6308,Z2203,Z2203⟩,⟨(R u126 Z3209 126),(R Z7053 u16 16),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z750,(R Z4838 u93 93),(R Z7692 u92 92),Z750⟩,⟨Z1575,(R Z5453 u86 86),Z1575,Z1575⟩,⟨(R u109 Z2323 109),Z6588,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3500,Z7245,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3585,Z7287,(R u65 Z23 65)⟩,⟨(R Z826 u78 78),Z4869,(R Z7737 u92 92),(R Z826 u78 78)⟩,⟨(R u64 Z1632 64),(R Z5488 u86 86),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6724,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z186,Z3825,(R Z7381 u16 16),Z186⟩,⟨(R Z1037 u92 92),(R Z5007 u93 93),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1880,Z5768,Z1880,Z1880⟩,⟨Z2626,Z6870,Z2626,Z2626⟩⟩,⟨⟨Z366,(R Z4322 u86 86),Z7470,Z366⟩,⟨(R u56 Z1217 56),(R Z5149 u78 78),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u56 Z2055 56),Z6078,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u113 Z2921 113),Z6969,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4733 u78 78),Z7608,(R u107 Z551 107)⟩,⟨(R u26 Z1415 26),(R Z5315 u86 86),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u107 Z2233 107),Z6408,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3317,Z7163,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3639,(R Z7307 u16 16),(R u1 Z40 1)⟩,⟨(R (R Z930 u86 86) u90 90),(R Z4905 u78 78),Z7774,(R (R Z930 u86 86) u90 90)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5663,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2505 49),(R (R Z6769 u16 16) u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3883,Z7411,(R u65 Z231 65)⟩,⟨Z1102,Z5042,Z1102,Z1102⟩,⟨Z1939,(R Z5804 u124 124),Z1939,Z1939⟩,⟨(R u49 Z2693 49),(R Z6907 u92 92),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z389,Z4486,Z7507,Z389⟩,⟨(R (R Z1301 u90 90) u93 93),(R Z5172 u78 78),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨Z2079,Z6198,Z2079,Z2079⟩,⟨(R u107 Z3041 107),Z6988,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z602,(R (R Z4757 u78 78) u93 93),Z7641,Z602⟩,⟨Z1432,Z5373,Z1432,Z1432⟩,⟨(R u43 Z2249 43),Z6458,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3380,(R Z7192 u92 92),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3680,(R (R Z7333 u16 16) u92 92),(R u1 Z89 1)⟩,⟨Z989,Z4931,Z7813,Z989⟩,⟨Z1779,(R Z5708 u93 93),Z1779,Z1779⟩,⟨(R u113 Z2521 113),Z6791,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z277,(R Z4080 u93 93),Z7428,Z277⟩,⟨Z1121,(R Z5072 u78 78),Z1121,Z1121⟩,⟨Z1981,Z5856,Z1981,Z1981⟩,⟨(R u126 Z2777 126),(R Z6927 u16 16),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z406,(R Z4550 u93 93),Z7552,Z406⟩,⟨(R u26 Z1320 26),Z5207,(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6272 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u109 Z3145 109),Z7014,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z688,(R Z4784 u86 86),Z7668,Z688⟩,⟨Z1521,Z5407,Z1521,Z1521⟩,⟨(R u45 Z2310 45),Z6528,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3454,(R Z7228 u92 92),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z160,Z3741,(R (R Z7355 u16 16) u92 92),Z160⟩,⟨Z1005,(R Z4960 u86 86),Z1005,Z1005⟩,⟨Z1847,(R (R Z5740 u93 93) u124 124),Z1847,Z1847⟩,⟨(R u113 Z2555 113),Z6825,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u87 Z334 87),(R Z4186 u78 78),(R Z7447 u92 92),(R u87 Z334 87)⟩,⟨(R u87 Z1190 87),(R (R Z5096 u78 78) u86 86),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2012,Z6036,Z2012,Z2012⟩,⟨(R u56 Z2843 56),Z6944,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R Z4612 u124 124),Z7583,(R (R Z506 u78 78) u90 90)⟩,⟨Z1371,(R Z5267 u93 93),Z1371,Z1371⟩,⟨(R u43 Z2211 43),Z6316,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z3237,Z7073,Z3237,Z3237⟩⟩,⟨⟨Z773,Z4844,Z7700,Z773⟩,⟨Z1584,(R (R (R Z5461 u86 86) u93 93) u124 124),Z1584,Z1584⟩,⟨(R u109 Z2327 109),Z6624,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3517,(R Z7251 u92 92),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3595,(R Z7294 u16 16),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4878,(R Z7743 u92 92),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1646 u16 16),(R (R Z5496 u86 86) u124 124),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6732 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z190,Z3859,(R Z7388 u16 16),Z190⟩,⟨(R Z1041 u92 92),Z5015,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1885,Z5774,Z1885,Z1885⟩,⟨(R u56 Z2647 56),(R Z6885 u16 16),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4330 u86 86),Z7479,(R Z377 u16 16)⟩,⟨(R u56 Z1221 56),(R Z5156 u78 78),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u56 Z2059 56),Z6094,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨Z2942,Z6974,Z2942,Z2942⟩⟩,⟨⟨(R u107 Z558 107),Z4739,Z7618,(R u107 Z558 107)⟩,⟨Z1419,(R Z5321 u86 86),Z1419,Z1419⟩,⟨(R u107 Z2237 107),Z6416,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3328,(R Z7176 u16 16),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3653,(R Z7312 u16 16),(R u1 Z45 1)⟩,⟨(R Z957 u23 23),(R Z4911 u78 78),Z7779,(R Z957 u23 23)⟩,⟨Z1731,Z5672,Z1731,Z1731⟩,⟨(R u113 Z2509 113),(R Z6776 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z3990 u86 86),Z7415,(R u65 Z239 65)⟩,⟨Z1106,Z5050,Z1106,Z1106⟩,⟨Z1956,Z5818,Z1956,Z1956⟩,⟨(R u113 Z2713 113),Z6912,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z393,(R Z4502 u124 124),Z7517,Z393⟩,⟨(R u26 Z1308 26),(R Z5178 u78 78),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2086,Z6226,Z2086,Z2086⟩,⟨(R Z3047 u124 124),(R Z6996 u92 92),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z613,(R Z4763 u78 78),(R Z7648 u92 92),Z613⟩,⟨Z1468,Z5377,Z1468,Z1468⟩,⟨(R u107 Z2269 107),Z6474,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3393,Z7198,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3688,(R Z7338 u16 16),(R u1 Z104 1)⟩,⟨Z993,(R Z4937 u86 86),Z7833,Z993⟩,⟨Z1784,(R (R Z5714 u93 93) u124 124),Z1784,Z1784⟩,⟨(R u49 Z2525 49),Z6800,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z296 u86 86),(R Z4112 u124 124),Z7432,(R Z296 u86 86)⟩,⟨(R u87 Z1178 87),(R Z5078 u78 78),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1985,Z5962,Z1985,Z1985⟩,⟨(R u56 Z2792 56),Z6932,(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R u65 Z440 65),Z4558,(R Z7568 u92 92),(R u65 Z440 65)⟩,⟨(R u26 Z1324 26),(R Z5216 u86 86),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2176,(R Z6282 u16 16),Z2176,Z2176⟩,⟨(R u126 Z3201 126),Z7022,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z695 u16 16),Z4794,Z7678,(R Z695 u16 16)⟩,⟨Z1527,(R (R Z5443 u86 86) u93 93),Z1527,Z1527⟩,⟨(R u109 Z2314 109),(R Z6552 u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3460,Z7235,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z165,Z3760,(R (R Z7360 u16 16) u92 92),Z165⟩,⟨Z1009,(R Z4991 u93 93),Z1009,Z1009⟩,⟨Z1856,(R (R Z5751 u93 93) u124 124),Z1856,Z1856⟩,⟨Z2574,(R Z6839 u92 92),Z2574,Z2574⟩⟩,⟨⟨(R u87 Z342 87),Z4206,(R Z7451 u92 92),(R u87 Z342 87)⟩,⟨(R u87 Z1194 87),(R (R Z5127 u78 78) u93 93),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2021,Z6050,Z2021,Z2021⟩,⟨(R u64 (R u56 Z2848 56) 64),Z6951,(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4652,(R Z7589 u92 92),(R (R Z510 u78 78) u90 90)⟩,⟨Z1383,Z5276,Z1383,Z1383⟩,⟨(R u43 Z2216 43),Z6334,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z3261 u128 128),Z7109,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z808,(R Z4851 u93 93),Z7708,Z808⟩,⟨(R Z1594 u23 23),(R Z5466 u86 86),(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u45 Z2331 45),Z6658,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3531,(R Z7255 u92 92),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3613,(R Z7298 u16 16),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4886 u124 124),(R Z7755 u92 92),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1665,(R (R Z5507 u86 86) u124 124),Z1665,Z1665⟩,⟨(R Z2457 u16 16),Z6749,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u1 Z195 1),Z3863,(R Z7393 u16 16),(R u1 Z195 1)⟩,⟨(R u87 Z1084 87),Z5023,(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z1889,Z5782,Z1889,Z1889⟩,⟨Z2670,Z6892,Z2670,Z2670⟩⟩,⟨⟨Z381,(R Z4350 u86 86),Z7484,Z381⟩,⟨(R u87 Z1235 87),(R Z5160 u78 78),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2064,(R Z6170 u16 16),Z2064,Z2064⟩,⟨(R u126 Z2978 126),Z6978,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R Z586 u16 16),Z4745,Z7627,(R Z586 u16 16)⟩,⟨(R u26 Z1424 26),(R Z5352 u93 93),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u107 Z2241 107),Z6434,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3351,(R Z7181 u16 16),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3665,(R Z7321 u16 16),(R u65 Z65 65)⟩,⟨(R u87 Z967 87),(R Z4915 u78 78),Z7785,(R u87 Z967 87)⟩,⟨Z1756,Z5686,Z1756,Z1756⟩,⟨(R u113 Z2513 113),Z6782,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z250,Z4010,Z7419,Z250⟩,⟨Z1110,(R Z5061 u78 78),Z1110,Z1110⟩,⟨Z1965,Z5831,Z1965,Z1965⟩,⟨(R u113 Z2720 113),(R Z6918 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z397,(R Z4514 u93 93),(R Z7529 u92 92),Z397⟩,⟨(R u26 Z1312 26),(R Z5186 u78 78),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R Z2096 u120 120),(R Z6242 u16 16),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u64 Z3070 64),Z7001,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R Z617 u92 92),(R Z4769 u86 86),Z7654,(R Z617 u92 92)⟩,⟨Z1481,Z5385,Z1481,Z1481⟩,⟨(R u107 Z2275 107),(R Z6494 u92 92),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3432,Z7215,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3712,(R Z7344 u16 16),(R u65 Z125 65)⟩,⟨Z997,Z4947,Z7849,Z997⟩,⟨(R u107 Z1818 107),(R (R Z5722 u93 93) u124 124),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2530 49),Z6809,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z300,(R (R Z4146 u78 78) u93 93),Z7438,Z300⟩,⟨(R u87 Z1182 87),(R (R Z5085 u78 78) u124 124),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1989,(R Z5990 u92 92),Z1989,Z1989⟩,⟨(R u87 Z2828 87),(R Z6936 u92 92),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u26 Z469 26),Z4568,Z7572,(R u26 Z469 26)⟩,⟨(R u26 Z1328 26),(R Z5247 u93 93),(R u26 Z1328 26),(R u26 Z1328 26)⟩,⟨Z2197,Z6300,Z2197,Z2197⟩,⟨(R (R u126 Z3205 126) u128 128),Z7028,(R (R u126 Z3205 126) u128 128),(R (R u126 Z3205 126) u128 128)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4803 u86 86),Z7683,(R Z746 u16 16)⟩,⟨(R u26 Z1536 26),(R Z5447 u86 86),(R u26 Z1536 26),(R u26 Z1536 26)⟩,⟨(R u109 Z2318 109),(R Z6564 u92 92),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3465,Z7240,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z175,Z3767,(R Z7366 u16 16),Z175⟩,⟨Z1021,Z4995,Z1021,Z1021⟩,⟨Z1861,Z5756,Z1861,Z1861⟩,⟨(R u49 Z2591 49),Z6849,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z353,Z4214,Z7456,Z353⟩,⟨(R u87 Z1198 87),(R (R Z5135 u78 78) u124 124),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2044,(R Z6061 u92 92),Z2044,Z2044⟩,⟨(R u56 Z2852 56),(R Z6961 u92 92),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4684 u124 124),Z7597,(R u43 Z522 43)⟩,⟨Z1404,Z5291,Z1404,Z1404⟩,⟨(R u43 Z2224 43),Z6342,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u64 Z3270 64),(R Z7135 u92 92),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨Z812,(R Z4858 u93 93),Z7723,Z812⟩,⟨(R u87 Z1606 87),(R Z5472 u86 86),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2338 45),Z6704,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3564,Z7260,Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3574,Z7270,(R u65 Z20 65)⟩,⟨Z823,(R Z4865 u124 124),(R Z7734 u92 92),Z823⟩,⟨Z1617,(R Z5482 u86 86),Z1617,Z1617⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6718,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨Z183,Z3800,(R Z7378 u16 16),Z183⟩,⟨Z1031,(R Z5003 u93 93),Z1031,Z1031⟩,⟨Z1875,Z5763,Z1875,Z1875⟩,⟨(R u113 Z2614 113),Z6854,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z360,(R Z4272 u93 93),Z7466,Z360⟩,⟨(R u56 Z1214 56),(R (R Z5143 u78 78) u93 93),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2050,Z6070,Z2050,Z2050⟩,⟨(R u64 (R u56 Z2858 56) 64),Z6966,(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4725 u124 124),Z7602,(R u107 Z545 107)⟩,⟨(R Z1411 u92 92),(R Z5304 u124 124),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2229 107),Z6366,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u64 (R u56 Z3282 56) 64),Z7141,(R u64 (R u56 Z3282 56) 64),(R u64 (R u56 Z3282 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3620,(R Z7303 u16 16),(R u1 Z37 1)⟩,⟨Z896,Z4897,Z7770,Z896⟩,⟨(R (R Z1677 u92 92) u128 128),(R Z5658 u93 93),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R Z2484 u128 128),(R Z6764 u16 16),(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨(R u65 Z225 65),Z3880,Z7402,(R u65 Z225 65)⟩,⟨Z1099,Z5035,Z1099,Z1099⟩,⟨(R u109 Z1925 109),Z5796,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R (R Z2680 u120 120) u124 124),Z6904,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z386,(R Z4472 u93 93),Z7501,Z386⟩,⟨Z1266,(R Z5167 u78 78),Z1266,Z1266⟩,⟨(R u56 Z2069 56),Z6186,(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u43 Z3009 43),Z6984,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4752 u78 78),Z7638,(R Z591 u16 16)⟩,⟨(R u26 Z1429 26),(R Z5368 u93 93),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R u43 Z2246 43),Z6452,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3372,Z7189,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3675,(R Z7327 u16 16),(R u65 Z70 65)⟩,⟨(R u87 Z980 87),(R Z4922 u86 86),Z7794,(R u87 Z980 87)⟩,⟨Z1773,(R Z5699 u124 124),Z1773,Z1773⟩,⟨(R u113 Z2518 113),Z6787,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z263,(R Z4052 u78 78),Z7425,Z263⟩,⟨Z1115,(R Z5067 u78 78),Z1115,Z1115⟩,⟨Z1973,(R Z5844 u124 124),Z1973,Z1973⟩,⟨(R u56 Z2750 56),(R Z6923 u16 16),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z403,(R Z4536 u93 93),Z7535,Z403⟩,⟨(R u26 Z1317 26),Z5198,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6258 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u126 (R u109 Z3137 109) 126),Z7006,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R u109 Z657 109),Z4778,Z7663,(R u109 Z657 109)⟩,⟨Z1491,Z5398,Z1491,Z1491⟩,⟨(R u45 Z2301 45),Z6518,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3439,Z7223,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z154,Z3721,(R Z7351 u16 16),Z154⟩,⟨Z1002,(R Z4957 u86 86),Z1002,Z1002⟩,⟨Z1837,(R Z5733 u93 93),Z1837,Z1837⟩,⟨(R u113 Z2552 113),Z6820,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z323 u23 23),(R Z4164 u78 78),(R Z7444 u92 92),(R Z323 u23 23)⟩,⟨(R u87 Z1187 87),(R (R Z5093 u78 78) u86 86),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1995,Z6018,Z1995,Z1995⟩,⟨(R Z2834 u120 120),Z6941,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u26 Z478 26),Z4586,Z7579,(R u26 Z478 26)⟩,⟨Z1361,(R Z5262 u93 93),Z1361,Z1361⟩,⟨Z2204,(R Z6310 u92 92),Z2204,Z2204⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z7055 u16 16),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z752,Z4839,(R Z7693 u92 92),Z752⟩,⟨Z1576,(R (R Z5454 u86 86) u93 93),Z1576,Z1576⟩,⟨(R u109 Z2324 109),Z6594,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3503,Z7246,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3589,Z7288,(R u65 Z24 65)⟩,⟨(R Z827 u78 78),Z4871,(R Z7738 u92 92),(R Z827 u78 78)⟩,⟨(R u64 Z1634 64),(R (R Z5491 u86 86) u124 124),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6725,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z187,Z3830,(R Z7383 u16 16),Z187⟩,⟨Z1038,(R (R Z5009 u93 93) u124 124),Z1038,Z1038⟩,⟨Z1882,Z5769,Z1882,Z1882⟩,⟨Z2628,Z6872,Z2628,Z2628⟩⟩,⟨⟨Z369,(R Z4324 u86 86),Z7474,Z369⟩,⟨Z1218,(R Z5151 u78 78),Z1218,Z1218⟩,⟨Z2056,Z6082,Z2056,Z2056⟩,⟨(R u113 Z2928 113),Z6971,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u107 Z554 107),Z4734,Z7610,(R u107 Z554 107)⟩,⟨(R u26 Z1416 26),(R (R Z5316 u86 86) u93 93),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u107 Z2234 107),(R Z6410 u92 92),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3319,Z7165,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3641,(R Z7308 u16 16),(R u1 Z41 1)⟩,⟨(R (R Z931 u86 86) u90 90),(R (R Z4906 u78 78) u86 86),Z7776,(R (R Z931 u86 86) u90 90)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5666,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2506 113),(R Z6770 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3885,Z7412,(R u65 Z232 65)⟩,⟨Z1103,(R Z5044 u124 124),Z1103,Z1103⟩,⟨Z1943,Z5806,Z1943,Z1943⟩,⟨(R u49 Z2694 49),Z6908,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z390,Z4488,(R Z7512 u92 92),Z390⟩,⟨(R (R Z1302 u90 90) u93 93),(R Z5173 u78 78),(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨Z2080,Z6206,Z2080,Z2080⟩,⟨(R u107 Z3042 107),Z6990,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z606,(R Z4758 u78 78),(R Z7643 u92 92),Z606⟩,⟨Z1433,Z5374,Z1433,Z1433⟩,⟨(R u43 Z2250 43),Z6460,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3384,Z7193,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3682,(R Z7334 u16 16),(R u1 Z91 1)⟩,⟨Z990,Z4932,Z7818,Z990⟩,⟨Z1780,(R Z5709 u93 93),Z1780,Z1780⟩,⟨Z2522,Z6794,Z2522,Z2522⟩⟩,⟨⟨Z286,Z4082,Z7429,Z286⟩,⟨(R u87 Z1175 87),(R (R Z5073 u78 78) u86 86),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1982,(R Z5861 u124 124),Z1982,Z1982⟩,⟨(R (R Z2783 u86 86) u120 120),(R Z6928 u16 16),(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4552 u93 93),Z7557,(R u1 Z414 1)⟩,⟨(R u26 Z1321 26),(R Z5210 u86 86),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6274 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u126 Z3189 126),Z7016,(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨(R Z692 u16 16),Z4787,Z7669,(R Z692 u16 16)⟩,⟨Z1522,(R Z5409 u124 124),Z1522,Z1522⟩,⟨(R u45 Z2311 45),(R Z6534 u92 92),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3455,Z7229,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z161,Z3756,(R (R Z7356 u16 16) u92 92),Z161⟩,⟨Z1006,(R Z4961 u86 86),Z1006,Z1006⟩,⟨Z1849,(R Z5742 u93 93),Z1849,Z1849⟩,⟨(R u113 Z2556 113),Z6830,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z335,(R Z4188 u78 78),(R Z7448 u92 92),Z335⟩,⟨(R u87 Z1191 87),(R (R Z5097 u78 78) u86 86),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2017,(R Z6038 u16 16),Z2017,Z2017⟩,⟨(R u56 Z2844 56),Z6948,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R Z507 u78 78),Z4620,Z7584,(R Z507 u78 78)⟩,⟨Z1372,Z5268,Z1372,Z1372⟩,⟨(R u43 Z2212 43),Z6318,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3255,Z7086,Z3255,Z3255⟩⟩,⟨⟨Z774,(R Z4846 u124 124),Z7701,Z774⟩,⟨Z1585,(R (R Z5463 u86 86) u93 93),Z1585,Z1585⟩,⟨(R u109 Z2328 109),Z6630,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3519,(R Z7252 u92 92),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3596,(R Z7295 u16 16),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4880 u124 124),(R Z7744 u92 92),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1653,(R Z5498 u86 86),Z1653,Z1653⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6736,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z192,Z3860,(R Z7389 u16 16),Z192⟩,⟨Z1042,(R Z5018 u124 124),Z1042,Z1042⟩,⟨Z1886,(R Z5776 u124 124),Z1886,Z1886⟩,⟨Z2648,Z6886,Z2648,Z2648⟩⟩,⟨⟨(R Z378 u16 16),(R Z4332 u86 86),Z7480,(R Z378 u16 16)⟩,⟨(R Z1222 u23 23),(R Z5157 u78 78),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u56 Z2061 56),Z6118,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨Z2946,Z6975,Z2946,Z2946⟩⟩,⟨⟨Z559,(R Z4740 u93 93),Z7619,Z559⟩,⟨Z1421,(R Z5322 u86 86),Z1421,Z1421⟩,⟨(R u107 Z2238 107),Z6422,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3335,(R Z7177 u16 16),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3654,(R Z7315 u16 16),(R u65 Z62 65)⟩,⟨(R Z958 u23 23),(R Z4912 u78 78),Z7782,(R Z958 u23 23)⟩,⟨Z1742,(R Z5677 u124 124),Z1742,Z1742⟩,⟨(R u113 Z2510 113),Z6779,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z244,Z4002,Z7416,Z244⟩,⟨Z1107,(R Z5055 u124 124),Z1107,Z1107⟩,⟨Z1959,(R Z5825 u124 124),Z1959,Z1959⟩,⟨(R u113 Z2714 113),Z6913,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z394,(R Z4504 u124 124),(R Z7522 u92 92),Z394⟩,⟨(R u26 Z1309 26),(R (R Z5180 u78 78) u124 124),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2088,(R Z6234 u16 16),Z2088,Z2088⟩,⟨(R u64 Z3063 64),(R Z6997 u92 92),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R Z614 u92 92),(R (R Z4765 u78 78) u124 124),(R Z7649 u92 92),(R Z614 u92 92)⟩,⟨Z1471,(R Z5379 u124 124),Z1471,Z1471⟩,⟨(R u107 Z2270 107),Z6476,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3394,Z7199,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3707,(R Z7339 u16 16),(R u65 Z115 65)⟩,⟨Z994,(R Z4941 u93 93),Z7843,Z994⟩,⟨(R u43 Z1789 43),(R Z5716 u93 93),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2527 49),Z6801,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z4120,(R Z7434 u92 92),(R (R Z297 u78 78) u86 86)⟩,⟨(R u87 Z1179 87),(R Z5079 u78 78),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1986,(R Z5966 u16 16),Z1986,Z1986⟩,⟨(R u56 Z2795 56),Z6933,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u65 Z446 65),Z4560,Z7569,(R u65 Z446 65)⟩,⟨(R u26 Z1325 26),(R Z5217 u86 86),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2177,(R Z6286 u16 16),Z2177,Z2177⟩,⟨(R u126 Z3202 126),Z7023,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z696,(R Z4796 u124 124),Z7679,Z696⟩,⟨(R u26 Z1530 26),(R Z5444 u86 86),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u109 Z2315 109),(R Z6554 u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3462,Z7236,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z166,Z3762,(R Z7363 u16 16),Z166⟩,⟨Z1016,Z4992,Z1016,Z1016⟩,⟨Z1858,Z5753,Z1858,Z1858⟩,⟨(R u49 Z2576 49),(R Z6842 u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u87 Z343 87),Z4208,Z7453,(R u87 Z343 87)⟩,⟨(R u87 Z1195 87),(R Z5130 u78 78),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2032,Z6054,Z2032,Z2032⟩,⟨(R u64 (R u56 Z2849 56) 64),Z6954,(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z4656,(R Z7592 u92 92),(R (R Z511 u78 78) u90 90)⟩,⟨Z1385,(R Z5282 u124 124),Z1385,Z1385⟩,⟨(R u43 Z2218 43),Z6336,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R Z3262 u128 128),Z7112,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z809,(R Z4853 u93 93),Z7710,Z809⟩,⟨(R u87 Z1603 87),(R Z5467 u86 86),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u45 Z2333 45),Z6660,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3533,Z7257,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3614,(R Z7299 u16 16),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4889,(R Z7757 u92 92),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1673 u92 92) u128 128),(R Z5653 u93 93),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨Z2476,Z6753,Z2476,Z2476⟩⟩,⟨⟨(R u1 Z200 1),Z3864,Z7398,(R u1 Z200 1)⟩,⟨(R (R Z1093 u86 86) u93 93),(R Z5026 u124 124),(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨(R u45 Z1892 45),(R Z5787 u124 124),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R (R Z2675 u120 120) u124 124),Z6895,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z382,(R Z4352 u86 86),Z7486,Z382⟩,⟨Z1244,(R (R Z5162 u78 78) u124 124),Z1244,Z1244⟩,⟨(R u56 Z2065 56),Z6174,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u126 Z2989 126),Z6979,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R Z587 u16 16),Z4746,Z7628,(R Z587 u16 16)⟩,⟨(R u26 Z1425 26),Z5353,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨Z2242,Z6438,Z2242,Z2242⟩,⟨Z3352,(R Z7183 u16 16),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3670,(R (R Z7322 u16 16) u92 92),(R u65 Z66 65)⟩,⟨(R u87 Z968 87),(R Z4916 u78 78),Z7787,(R u87 Z968 87)⟩,⟨Z1768,(R Z5690 u124 124),Z1768,Z1768⟩,⟨(R u113 Z2514 113),(R Z6783 u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z255,Z4012,Z7420,Z255⟩,⟨Z1111,(R (R Z5062 u78 78) u93 93),Z1111,Z1111⟩,⟨Z1966,(R Z5836 u124 124),Z1966,Z1966⟩,⟨(R u113 Z2725 113),(R Z6919 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z398,(R Z4516 u93 93),Z7531,Z398⟩,⟨(R u26 Z1313 26),(R (R Z5191 u78 78) u124 124),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R Z2098 u120 120),(R Z6244 u16 16),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨Z3076,Z7002,Z3076,Z3076⟩⟩,⟨⟨Z618,Z4772,Z7655,Z618⟩,⟨Z1487,(R Z5387 u124 124),Z1487,Z1487⟩,⟨(R u107 Z2277 107),(R Z6496 u92 92),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3433,Z7216,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3713,(R Z7345 u16 16),(R u65 Z126 65)⟩,⟨Z998,(R Z4949 u124 124),Z998,Z998⟩,⟨(R u107 Z1819 107),(R Z5724 u93 93),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2532 49),Z6811,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z302,(R (R Z4148 u78 78) u93 93),Z7439,Z302⟩,⟨(R u87 Z1183 87),(R Z5087 u78 78),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1990,Z5994,Z1990,Z1990⟩,⟨(R u87 Z2829 87),Z6937,(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u26 Z471 26),Z4570,Z7573,(R u26 Z471 26)⟩,⟨(R u26 Z1329 26),Z5252,(R u26 Z1329 26),(R u26 Z1329 26)⟩,⟨Z2200,Z6302,Z2200,Z2200⟩,⟨(R (R u126 Z3206 126) u128 128),Z7029,(R (R u126 Z3206 126) u128 128),(R (R u126 Z3206 126) u128 128)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4807 u86 86),(R Z7688 u92 92),(R Z747 u16 16)⟩,⟨(R (R (R (R Z1566 u78 78) u86 86) u90 90) u93 93),(R Z5448 u86 86),(R (R (R (R Z1566 u78 78) u86 86) u90 90) u93 93),(R (R (R (R Z1566 u78 78) u86 86) u90 90) u93 93)⟩,⟨(R u109 Z2319 109),Z6574,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3467,Z7242,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z176,Z3773,(R Z7367 u16 16),Z176⟩,⟨Z1022,Z4996,Z1022,Z1022⟩,⟨Z1862,(R Z5758 u124 124),Z1862,Z1862⟩,⟨(R u113 Z2602 113),Z6850,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z354,Z4228,Z7457,Z354⟩,⟨(R u87 Z1199 87),(R Z5137 u78 78),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2046,(R Z6062 u92 92),Z2046,Z2046⟩,⟨(R u56 Z2853 56),Z6962,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u43 Z525 43),Z4692,Z7598,(R u43 Z525 43)⟩,⟨(R Z1407 u92 92),(R Z5295 u124 124),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2225 43),Z6344,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u64 Z3271 64),Z7137,(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨Z813,Z4859,Z7725,Z813⟩,⟨(R u87 Z1607 87),(R Z5473 u86 86),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2356 109),Z6713,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3566,Z7261,Z3566,Z3566⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34389 ok34389)
