import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s29952 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 211285) (lf 8601369972890704) (lf 3589)) (node (lf 24607806119) (lf 6767377853209630) (lf 24607806119) (lf 24607806119)) (node (lf 17070651) (lf 15349182394404) (lf 17070651) (lf 17070651)) (node (lf 118501) (lf 8385997225615396) (lf 118501) (lf 118501))) (node (node (lf 27017941639) (lf 51199006) (lf 27017941639) (lf 27017941639)) (node (lf 31590276779) (lf 7471891276133416) (lf 31590276779) (lf 31590276779)) (node (lf 14595424355460) (lf 31733897276) (lf 14595424355460) (lf 14595424355460)) (node (lf 62248651) (lf 16240104994854) (lf 62248651) (lf 62248651))) (node (node (lf 74257) (lf 11564219387920) (lf 74257) (lf 74257)) (node (lf 12869161) (lf 14182002491444) (lf 12869161) (lf 12869161)) (node (lf 28105873039) (lf 12662653087752) (lf 28105873039) (lf 28105873039)) (node (lf 31780407) (lf 7331017421516848) (lf 31780407) (lf 31780407))) (node (node (lf 29173822101) (lf 6767377047903256) (lf 29173822101) (lf 29173822101)) (node (lf 24878343831) (lf 14182002497600) (lf 24878343831) (lf 24878343831)) (node (lf 126681) (lf 6203739358644244) (lf 126681) (lf 126681)) (node (lf 220441) (lf 8175855748545592) (lf 220441) (lf 220441)))) (node (node (node (lf 68101) (lf 220075) (lf 68101) (lf 68101)) (node (lf 5513169417) (lf 6767927609027614) (lf 5513169417) (lf 5513169417)) (node (lf 25954186935) (lf 15348110221354) (lf 25954186935) (lf 25954186935)) (node (lf 28625477) (lf 8386546981433380) (lf 28625477) (lf 28625477))) (node (node (lf 7048439728771716) (lf 51213370) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 89647) (lf 14178792283176) (lf 89647) (lf 89647)) (node (lf 14114132549) (lf 9776435043336) (lf 14114132549) (lf 14114132549)) (node (lf 32138698415) (lf 8385998030921770) (lf 32138698415) (lf 32138698415))) (node (node (lf 46473865) (lf 7471613176998928) (lf 46473865) (lf 46473865)) (node (lf 13217941770384) (lf 15421642156084) (lf 13217941770384) (lf 13217941770384)) (node (lf 13040393801) (lf 9020274242518024) (lf 13040393801) (lf 13040393801)) (node (lf 128699) (lf 8598067143015472) (lf 128699) (lf 128699))) (node (node (lf 49100435) (lf 6767926803721240) (lf 49100435) (lf 49100435)) (node (lf 94777) (lf 7895482428857416) (lf 94777) (lf 94777)) (node (lf 23374361) (lf 6486176410133524) (lf 23374361) (lf 23374361)) (node (lf 204071) (lf 15968447265852) (lf 204071) (lf 204071)))) (node (node (node (lf 51726981) (lf 219505) (lf 51726981) (lf 51726981)) (node (lf 14105727497) (lf 25811255326) (lf 14105727497) (lf 14105727497)) (node (lf 98881) (lf 16795916888106) (lf 98881) (lf 98881)) (node (lf 118375) (lf 7331840444631076) (lf 118375) (lf 118375))) (node (node (lf 10611335695) (lf 15421668114516) (lf 10611335695) (lf 10611335695)) (node (lf 14914706983) (lf 6556823522405422) (lf 14914706983) (lf 14914706983)) (node (lf 31329718981) (lf 8174062599686152) (lf 31329718981) (lf 31329718981)) (node (lf 33872489) (lf 16240641865770) (lf 33872489) (lf 33872489))) (node (node (lf 9716666117399556) (lf 26881331216) (lf 9716666117399556) (lf 9716666117399556)) (node (lf 7664330261) (lf 7895067696074806) (lf 7664330261) (lf 7664330261)) (node (lf 30253879953) (lf 11289068849166) (lf 30253879953) (lf 30253879953)) (node (lf 67486401) (lf 7331017689952306) (lf 67486401) (lf 67486401))) (node (node (lf 17055257) (lf 13214572118040) (lf 17055257) (lf 17055257)) (node (lf 5622748059043647512) (lf 54063182) (lf 5622748059043647512) (lf 5622748059043647512)) (node (lf 42571) (lf 16787446986772) (lf 42571) (lf 42571)) (node (lf 220471) (lf 16248963387452) (lf 220471) (lf 220471)))) (node (node (node (lf 70153) (lf 211867) (lf 70153) (lf 70153)) (node (lf 24874666633) (lf 7893279110618152) (lf 24874666633) (lf 24874666633)) (node (lf 17618139967664) (lf 29978818616) (lf 17618139967664) (lf 17618139967664)) (node (lf 27562537) (lf 11704606938150) (lf 27562537) (lf 27562537))) (node (node (lf 23529857679) (lf 10464719286288) (lf 23529857679) (lf 23529857679)) (node (lf 25681548943) (lf 15416548180014) (lf 25681548943) (lf 25681548943)) (node (lf 16108059722890) (lf 6907837511914504) (lf 16108059722890) (lf 16108059722890)) (node (lf 64875251) (lf 9021515756511274) (lf 64875251) (lf 64875251))) (node (node (lf 41758355) (lf 6555171302161432) (lf 41758355) (lf 41758355)) (node (lf 15719492117) (lf 13768891338810) (lf 15719492117) (lf 15719492117)) (node (lf 6128982939130169364) (lf 12663458394126) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 204041) (lf 8599304362041394) (lf 204041) (lf 204041))) (node (node (lf 84517) (lf 28494047256) (lf 84517) (lf 84517)) (node (lf 8471737907) (lf 14521858541582) (lf 8471737907) (lf 8471737907)) (node (lf 48719) (lf 6696735035905060) (lf 48719) (lf 48719)) (node (lf 202053) (lf 9023167708319806) (lf 202053) (lf 202053))))) (node (node (node (node (lf 4650039322884967428) (lf 210263) (lf 9023448223373416) (lf 4650039322884967428)) (node (lf 31052354215) (lf 23395327006) (lf 31052354215) (lf 31052354215)) (node (lf 8740697655) (lf 14527769911332) (lf 8740697655) (lf 8740697655)) (node (lf 120551) (lf 12254094320676) (lf 120551) (lf 120551))) (node (node (lf 22722974341) (lf 15419379335208) (lf 22722974341) (lf 22722974341)) (node (lf 31455794826) (lf 13216708067368) (lf 31455794826) (lf 31455794826)) (node (lf 101959) (lf 34418262076) (lf 101959) (lf 101959)) (node (lf 62772907) (lf 8316590822030374) (lf 62772907) (lf 62772907))) (node (node (lf 12853775) (lf 7259957187075088) (lf 12853775) (lf 12853775)) (node (lf 33329) (lf 50364468) (lf 33329) (lf 33329)) (node (lf 32132404935) (lf 9019861925654536) (lf 32132404935) (lf 32132404935)) (node (lf 17345866297) (lf 9019867294363696) (lf 17345866297) (lf 17345866297))) (node (node (lf 14868143221908) (lf 11977621527576) (lf 14868143221908) (lf 14868143221908)) (node (lf 33201943223) (lf 50370624) (lf 33201943223) (lf 33201943223)) (node (lf 108183) (lf 6696320571557908) (lf 108183) (lf 108183)) (node (lf 203041) (lf 8177092699136056) (lf 203041) (lf 203041)))) (node (node (node (lf 9710085) (lf 199017) (lf 9710085) (lf 9710085)) (node (lf 14105727527) (lf 7893827524258846) (lf 14105727527) (lf 14105727527)) (node (lf 25954184863) (lf 29975148586) (lf 25954184863) (lf 25954184863)) (node (lf 26511909) (lf 13491047004196) (lf 26511909) (lf 26511909))) (node (node (lf 79499) (lf 51216448) (lf 79499) (lf 79499)) (node (lf 8468586023) (lf 15415742873640) (lf 8468586023) (lf 8468586023)) (node (lf 14112033289) (lf 8383657005292552) (lf 14112033289) (lf 14112033289)) (node (lf 32138435758) (lf 7330604299346986) (lf 32138435758) (lf 32138435758))) (node (node (lf 14317311564936) (lf 7471888054907920) (lf 14317311564936) (lf 14317311564936)) (node (lf 7933290003) (lf 58769460) (lf 7933290003) (lf 7933290003)) (node (lf 21274129) (lf 9020686559381512) (lf 21274129) (lf 21274129)) (node (lf 67499757) (lf 8317829114798128) (lf 67499757) (lf 67499757))) (node (node (lf 81439) (lf 12527377345560) (lf 81439) (lf 81439)) (node (lf 16255315509) (lf 15420037840968) (lf 16255315509) (lf 16255315509)) (node (lf 31765065) (lf 8315763772384276) (lf 31765065) (lf 31765065)) (node (lf 197931) (lf 17617720998972) (lf 197931) (lf 197931)))) (node (node (node (lf 10231303) (lf 207221) (lf 10231303) (lf 10231303)) (node (lf 24874667685) (lf 15414394394654) (lf 24874667685) (lf 24874667685)) (node (lf 17071665) (lf 28366108720) (lf 17071665) (lf 17071665)) (node (lf 27037223) (lf 8317827504185380) (lf 27037223) (lf 27037223))) (node (node (lf 10615537167) (lf 30115950688) (lf 10615537167) (lf 10615537167)) (node (lf 25682075307) (lf 6768204634420270) (lf 25682075307) (lf 25682075307)) (node (lf 31327621769) (lf 9018487536109576) (lf 31327621769) (lf 31327621769)) (node (lf 33872433) (lf 7331428933073962) (lf 33872433) (lf 33872433))) (node (node (lf 40184453) (lf 37787664) (lf 40184453) (lf 40184453)) (node (lf 15719492147) (lf 47749174) (lf 15719492147) (lf 15719492147)) (node (lf 30119661712) (lf 9018488341415950) (lf 30119661712) (lf 30119661712)) (node (lf 201607) (lf 13080607619122) (lf 201607) (lf 201607))) (node (node (lf 25461279) (lf 7895063669542936) (lf 25461279) (lf 25461279)) (node (lf 5624718865319612440) (lf 58781792) (lf 5624718865319612440) (lf 5624718865319612440)) (node (lf 114331) (lf 5992772710976548) (lf 114331) (lf 114331)) (node (lf 210235) (lf 16386939738172) (lf 210235) (lf 210235)))) (node (node (node (lf 9808650761) (lf 26210244624) (lf 9808650761) (lf 9808650761)) (node (lf 31321318057) (lf 13216704915496) (lf 31321318057) (lf 31321318057)) (node (lf 35395) (lf 15972897443896) (lf 35395) (lf 35395)) (node (lf 31332864681) (lf 7330466323521574) (lf 31332864681) (lf 31332864681))) (node (node (lf 27824823947) (lf 10877018323984) (lf 27824823947) (lf 27824823947)) (node (lf 32128196263) (lf 13218583964724) (lf 32128196263) (lf 32128196263)) (node (lf 11688643994620996) (lf 8385581150655496) (lf 11688643994620996) (lf 11688643994620996)) (node (lf 125557) (lf 8601227433662506) (lf 125557) (lf 125557))) (node (node (lf 48049799) (lf 7469964983286808) (lf 48049799) (lf 48049799)) (node (lf 93751) (lf 15418152491066) (lf 93751) (lf 93751)) (node (lf 14872050501780) (lf 13488094214158) (lf 14872050501780) (lf 14872050501780)) (node (lf 200975) (lf 9023440975616050) (lf 200975) (lf 200975))) (node (node (lf 44124804) (lf 11566092144670) (lf 44124804) (lf 44124804)) (node (lf 8471209515) (lf 28357195790) (lf 8471209515) (lf 8471209515)) (node (lf 114335) (lf 8315216164049956) (lf 114335) (lf 114335)) (node (lf 213321) (lf 8317831799152708) (lf 213321) (lf 213321))))) (node (node (node (node (lf 99973) (lf 221527) (lf 99973) (lf 99973)) (node (lf 12530342776454) (lf 13765120649246) (lf 12530342776454) (lf 12530342776454)) (node (lf 8740695583) (lf 16246159497252) (lf 8740695583) (lf 8740695583)) (node (lf 120515) (lf 8386134664569892) (lf 120515) (lf 120515))) (node (node (lf 27017945737) (lf 26222821428) (lf 27017945737) (lf 27017945737)) (node (lf 28598827) (lf 13216719601704) (lf 28598827) (lf 28598827)) (node (lf 52792967) (lf 16385220598864) (lf 52792967) (lf 52792967)) (node (lf 55885) (lf 6274935689863210) (lf 55885) (lf 55885))) (node (node (lf 21242377) (lf 12526286301200) (lf 21242377) (lf 21242377)) (node (lf 17064465) (lf 52465716) (lf 17064465) (lf 17064465)) (node (lf 7825252091006094) (lf 15961199507464) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 6777925770117435448) (lf 15966568216624) (lf 6777925770117435448) (lf 6777925770117435448))) (node (node (lf 15482395) (lf 13764315342872) (lf 15482395) (lf 15482395)) (node (lf 33199842983) (lf 28504533056) (lf 33199842983) (lf 33199842983)) (node (lf 126663) (lf 9018489146722324) (lf 126663) (lf 126663)) (node (lf 199973) (lf 8319479455993912) (lf 199973) (lf 199973)))) (node (node (node (lf 39129733) (lf 209257) (lf 39129733) (lf 39129733)) (node (lf 7663276581) (lf 12803049026590) (lf 7663276581) (lf 7663276581)) (node (lf 25684696735) (lf 14527771484202) (lf 25684696735) (lf 25684696735)) (node (lf 61196965) (lf 16377276037156) (lf 61196965) (lf 61196965))) (node (node (lf 44899979) (lf 52528712) (lf 44899979) (lf 44899979)) (node (lf 14911036943) (lf 12805191788590) (lf 14911036943) (lf 14911036943)) (node (lf 5912387943877872648) (lf 5992631513925640) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 29153873) (lf 8175441552633898) (lf 29153873) (lf 29153873))) (node (node (lf 39660179) (lf 13213486841872) (lf 39660179) (lf 39660179)) (node (lf 32664022707) (lf 7471893155181622) (lf 32664022707) (lf 32664022707)) (node (lf 25469517) (lf 8599298724896776) (lf 25469517) (lf 25469517)) (node (lf 67237100) (lf 8319478382252080) (lf 67237100) (lf 67237100))) (node (node (lf 25677346447) (lf 7471889128649752) (lf 25677346447) (lf 25677346447)) (node (lf 16255315481) (lf 54041676) (lf 16255315481) (lf 16255315481)) (node (lf 56994505) (lf 7331013663420436) (lf 56994505) (lf 56994505)) (node (lf 207147) (lf 16381571008572) (lf 207147) (lf 207147)))) (node (node (node (lf 43848327) (lf 214393) (lf 43848327) (lf 43848327)) (node (lf 23800925833) (lf 7895889108576286) (lf 23800925833) (lf 23800925833)) (node (lf 33849917) (lf 15971284734000) (lf 33849917) (lf 33849917)) (node (lf 61197991) (lf 8319476771639332) (lf 61197991) (lf 61197991))) (node (node (lf 4866635143709728262) (lf 5921439209238544) (lf 4866635143709728262) (lf 4866635143709728262)) (node (lf 23802498703) (lf 7894516866514990) (lf 23802498703) (lf 23802498703)) (node (lf 8177095005538440) (lf 11425702497288) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 27566641) (lf 7331841249937450) (lf 27566641) (lf 27566641))) (node (node (lf 77335) (lf 14587887921168) (lf 77335) (lf 77335)) (node (lf 8202250789) (lf 15417621921846) (lf 8202250789) (lf 8202250789)) (node (lf 108227) (lf 6204150870201358) (lf 108227) (lf 108227)) (node (lf 207763) (lf 16241715607602) (lf 207763) (lf 207763))) (node (node (lf 25461265) (lf 14588952221720) (lf 25461265) (lf 25461265)) (node (lf 25952604825) (lf 15349175054344) (lf 25952604825) (lf 25952604825)) (node (lf 128715) (lf 7329778860313636) (lf 128715) (lf 128715)) (node (lf 209815) (lf 17624163474492) (lf 209815) (lf 209815)))) (node (node (node (lf 4758337232222555140) (lf 51195928) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 8175442375036068) (lf 14591099693096) (lf 8175442375036068) (lf 8175442375036068)) (node (lf 100933) (lf 28369779772) (lf 100933) (lf 100933)) (node (lf 16042568028328) (lf 8175028698899494) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 27829018247) (lf 7258857675439120) (lf 27829018247) (lf 27829018247)) (node (lf 8386960926004390) (lf 24459111476) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 14919441935) (lf 6697143594672136) (lf 14919441935) (lf 14919441935)) (node (lf 16271059509) (lf 6908392636441648) (lf 16271059509) (lf 16271059509))) (node (node (lf 14955029) (lf 11565286838296) (lf 14955029) (lf 14955029)) (node (lf 7664848407) (lf 14593525065786) (lf 7664848407) (lf 7664848407)) (node (lf 45639) (lf 16374323247118) (lf 45639) (lf 45639)) (node (lf 210195) (lf 13493731358776) (lf 210195) (lf 210195))) (node (node (lf 59853444) (lf 7259546749259806) (lf 59853444) (lf 59853444)) (node (lf 33738815147) (lf 14522665423892) (lf 33738815147) (lf 33738815147)) (node (lf 30257295568) (lf 6274934884556836) (lf 30257295568) (lf 30257295568)) (node (lf 212301) (lf 8601230923323460) (lf 212301) (lf 212301))))) (node (node (node (node (lf 75403) (lf 213345) (lf 75403) (lf 75403)) (node (lf 15829952974470) (lf 15414394382366) (lf 15829952974470) (lf 15829952974470)) (node (lf 8471207455) (lf 15348109172774) (lf 8471207455) (lf 8471207455)) (node (lf 28627557) (lf 6697697108586532) (lf 28627557) (lf 28627557))) (node (node (lf 7047339141565572) (lf 99892) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 16015909) (lf 7895065817026600) (lf 16015909) (lf 16015909)) (node (lf 8106588688450694) (lf 17623383081064) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 29150799) (lf 6908254392180778) (lf 29150799) (lf 29150799))) (node (node (lf 54862479) (lf 14587878467600) (lf 54862479) (lf 54862479)) (node (lf 25950507665) (lf 38964) (lf 25950507665) (lf 25950507665)) (node (lf 107089) (lf 17610473240584) (lf 107089) (lf 107089)) (node (lf 6777925769845846072) (lf 17615841949744) (lf 6777925769845846072) (lf 6777925769845846072))) (node (node (lf 95899) (lf 15413589075992) (lf 95899) (lf 95899)) (node (lf 8668436978558118) (lf 14183076239432) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 111193) (lf 11702191019028) (lf 111193) (lf 111193)) (node (lf 208165) (lf 9023441780922424) (lf 208165) (lf 208165)))) (node (node (node (lf 84613) (lf 213361) (lf 84613) (lf 84613)) (node (lf 14107824677) (lf 25005945886) (lf 14107824677) (lf 14107824677)) (node (lf 13219823971486) (lf 16246161070122) (lf 13219823971486) (lf 13219823971486)) (node (lf 64342725) (lf 8175853064191012) (lf 64342725) (lf 64342725))) (node (node (lf 74373) (lf 51179596) (lf 74373) (lf 74373)) (node (lf 8468059663) (lf 14179586566190) (lf 8468059663) (lf 8468059663)) (node (lf 28104298121) (lf 11288263542792) (lf 28104298121) (lf 28104298121)) (node (lf 29151793) (lf 13079533877290) (lf 29151793) (lf 29151793))) (node (node (lf 11422413333) (lf 13763242659856) (lf 11422413333) (lf 11422413333)) (node (lf 32529540754) (lf 7472305472045110) (lf 32529540754) (lf 32529540754)) (node (lf 25469457) (lf 10189557213198) (lf 25469457) (lf 25469457)) (node (lf 33878625) (lf 8390122004863024) (lf 33878625) (lf 33878625))) (node (node (lf 15281266963598) (lf 13214560583704) (lf 15281266963598) (lf 15281266963598)) (node (lf 16255314457) (lf 58769484) (lf 16255314457) (lf 16255314457)) (node (lf 56988313) (lf 14313536387092) (lf 56988313) (lf 56988313)) (node (lf 212277) (lf 16245742149692) (lf 212277) (lf 212277)))) (node (node (node (lf 52240007) (lf 221561) (lf 52240007) (lf 52240007)) (node (lf 31317118601) (lf 30106239006) (lf 31317118601) (lf 31317118601)) (node (lf 34544647865) (lf 16247773255728) (lf 34544647865) (lf 34544647865)) (node (lf 60657319) (lf 8601226628356132) (lf 60657319) (lf 60657319))) (node (node (lf 27821153931) (lf 7047339124469776) (lf 27821153931) (lf 27821153931)) (node (lf 32124526223) (lf 15416541878318) (lf 32124526223) (lf 32124526223)) (node (lf 104011) (lf 8385306272746504) (lf 104011) (lf 104011)) (node (lf 12956659812966448) (lf 8177090820087850) (lf 12956659812966448) (lf 12956659812966448))) (node (node (lf 40185491) (lf 37810192) (lf 40185491) (lf 40185491)) (node (lf 15718443557) (lf 13219123986490) (lf 15718443557) (lf 15718443557)) (node (lf 15725791765) (lf 8174888038719502) (lf 15725791765) (lf 15725791765)) (node (lf 222127) (lf 8316592432643122) (lf 222127) (lf 222127))) (node (node (lf 18979) (lf 7895475986406424) (lf 18979) (lf 18979)) (node (lf 24878076056) (lf 14527762571272) (lf 24878076056) (lf 24878076056)) (node (lf 25475669) (lf 6204153822991396) (lf 25475669) (lf 25475669)) (node (lf 220481) (lf 8317830993846334) (lf 220481) (lf 220481)))) (node (node (node (lf 20573393543) (lf 13770109259806) (lf 20573393543) (lf 20573393543)) (node (lf 8175442375035016) (lf 7471616398224424) (lf 8175442375035016) (lf 8175442375035016)) (node (lf 5840189336935760900) (lf 29985120316) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 28628523) (lf 13078997006374) (lf 28628523) (lf 28628523))) (node (node (lf 7259957204161670) (lf 21244165136) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 8386960790473870) (lf 15418152481844) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 6020685853485732878) (lf 12250336224264) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 64349909) (lf 9019454977500208) (lf 64349909) (lf 64349909))) (node (node (lf 20574972553) (lf 7892864646271000) (lf 20574972553) (lf 20574972553)) (node (lf 5588619561984091158) (lf 48820282) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 6165082517612825622) (lf 8317824551395342) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 211225) (lf 16379960391736) (lf 211225) (lf 211225))) (node (node (lf 5299825684777029154) (lf 22590017566) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 17205419664538) (lf 14523474927652) (lf 17205419664538) (lf 17205419664538)) (node (lf 52837) (lf 6908253586874404) (lf 52837) (lf 52837)) (node (lf 215375) (lf 9023170124238928) (lf 215375) (lf 215375)))))) (node (node (node (node (node (lf 5637) (lf 212309) (lf 9023582441102416) (lf 5637)) (node (lf 23532490375) (lf 7048852832017438) (lf 23532490375) (lf 23532490375)) (node (lf 16021045) (lf 28362962980) (lf 16021045) (lf 16021045)) (node (lf 120549) (lf 8597103459721252) (lf 120549) (lf 120549))) (node (node (lf 27022135943) (lf 26216523816) (lf 27022135943) (lf 27022135943)) (node (lf 25010198154) (lf 7894103744345128) (lf 25010198154) (lf 25010198154)) (node (lf 15694935983236) (lf 31999188028) (lf 15694935983236) (lf 15694935983236)) (node (lf 62248619) (lf 16377544472614) (lf 62248619) (lf 62248619))) (node (node (lf 4464137) (lf 7892863572529168) (lf 4464137) (lf 4464137)) (node (lf 17064495) (lf 14594320924724) (lf 17064495) (lf 17064495)) (node (lf 32132931271) (lf 7331012052807688) (lf 32132931271) (lf 32132931271)) (node (lf 64874167) (lf 8175442357940272) (lf 64874167) (lf 64874167))) (node (node (lf 29173822089) (lf 7048852026711064) (lf 29173822089) (lf 29173822089)) (node (lf 33200369331) (lf 14594320930880) (lf 33200369331) (lf 33200369331)) (node (lf 111255) (lf 6274108103346196) (lf 111255) (lf 111255)) (node (lf 210207) (lf 8316593237949496) (lf 210207) (lf 210207)))) (node (node (node (lf 5509637) (lf 200035) (lf 5509637) (lf 5509637)) (node (lf 14103629349) (lf 7049402587835422) (lf 14103629349) (lf 14103629349)) (node (lf 25954186927) (lf 14523744937002) (lf 25954186927) (lf 25954186927)) (node (lf 28625445) (lf 8597653215539236) (lf 28625445) (lf 28625445))) (node (node (lf 71179) (lf 15419385626688) (lf 71179) (lf 71179)) (node (lf 6589011495) (lf 27692932136) (lf 6589011495) (lf 6589011495)) (node (lf 10890807817) (lf 6694807132445704) (lf 10890807817) (lf 10890807817)) (node (lf 32139496654) (lf 8597104265027626) (lf 32139496654) (lf 32139496654))) (node (node (lf 54862473) (lf 7893825645210640) (lf 54862473) (lf 54862473)) (node (lf 25816289424) (lf 28485658676) (lf 25816289424) (lf 25816289424)) (node (lf 21274185) (lf 7331836686534664) (lf 21274185) (lf 21274185)) (node (lf 65922747) (lf 7331842055243824) (lf 65922747) (lf 65922747))) (node (node (lf 49100427) (lf 7049401782529048) (lf 49100427) (lf 49100427)) (node (lf 8739122741) (lf 27701320776) (lf 8739122741) (lf 8739122741)) (node (lf 25473609) (lf 12251946837012) (lf 25473609) (lf 25473609)) (node (lf 207143) (lf 16243326221372) (lf 207143) (lf 207143)))) (node (node (node (lf 69127) (lf 199029) (lf 69127) (lf 69127)) (node (lf 14107824649) (lf 7472852006637598) (lf 14107824649) (lf 14107824649)) (node (lf 8740698681) (lf 17620550615082) (lf 8740698681) (lf 8740698681)) (node (lf 29151847) (lf 8176265381054500) (lf 29151847) (lf 29151847))) (node (node (lf 10615529999) (lf 55617571) (lf 10615529999) (lf 10615529999)) (node (lf 14910508559) (lf 6767929756511278) (lf 14910508559) (lf 14910508559)) (node (lf 31325522569) (lf 8314800089090056) (lf 31325522569) (lf 31325522569)) (node (lf 28627537) (lf 16378081343530) (lf 28627537) (lf 28627537))) (node (node (lf 9716666118187524) (lf 14175560046608) (lf 9716666118187524) (lf 9716666118187524)) (node (lf 15718443571) (lf 26891292726) (lf 15718443571) (lf 15718443571)) (node (lf 30119664840) (lf 7329638468569102) (lf 30119664840) (lf 30119664840)) (node (lf 67485888) (lf 8316180115779634) (lf 67485888) (lf 67485888))) (node (node (lf 25443865) (lf 25809682456) (lf 25443865) (lf 25443865)) (node (lf 5624718865320142888) (lf 15421648453716) (lf 5624718865320142888) (lf 5624718865320142888)) (node (lf 6237280849675981850) (lf 17612083853332) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 198969) (lf 16386402865212) (lf 198969) (lf 198969)))) (node (node (node (lf 9808646661) (lf 13420736819216) (lf 9808646661) (lf 9808646661)) (node (lf 31321313957) (lf 11979769011240) (lf 31321313957) (lf 31321313957)) (node (lf 34410429624) (lf 13081418431544) (lf 34410429624) (lf 34410429624)) (node (lf 16267907625) (lf 8315216432485414) (lf 16267907625) (lf 16267907625))) (node (node (lf 27824824975) (lf 20438855696) (lf 27824824975) (lf 27824824975)) (node (lf 32128196267) (lf 30110433326) (lf 32128196267) (lf 32128196267)) (node (lf 14651005509) (lf 7330049980126216) (lf 14651005509) (lf 14651005509)) (node (lf 64349875) (lf 8319477576945706) (lf 64349875) (lf 64349875))) (node (node (lf 48049811) (lf 6766277536267288) (lf 48049811) (lf 48049811)) (node (lf 15717386773) (lf 26892341306) (lf 15717386773) (lf 15717386773)) (node (lf 32940337813) (lf 8316175283941390) (lf 32940337813) (lf 32940337813)) (node (lf 206089) (lf 9021516830253106) (lf 206089) (lf 206089))) (node (node (lf 13914661) (lf 15413595389976) (lf 13914661) (lf 13914661)) (node (lf 8471737899) (lf 14522663851022) (lf 8471737899) (lf 8471737899)) (node (lf 48671) (lf 6907841270010916) (lf 48671) (lf 48671)) (node (lf 204101) (lf 8601230118017086) (lf 204101) (lf 204101))))) (node (node (node (node (lf 69253) (lf 214359) (lf 9023997979191400) (lf 69253)) (node (lf 31048683143) (lf 12528165349406) (lf 31048683143) (lf 31048683143)) (node (lf 8740697647) (lf 15352403632164) (lf 8740697647) (lf 8740697647)) (node (lf 124647) (lf 6697284791723044) (lf 124647) (lf 124647))) (node (node (lf 27017941637) (lf 15419380908078) (lf 27017941637) (lf 27017941637)) (node (lf 16105367754378) (lf 7261197358891048) (lf 16105367754378) (lf 16105367754378)) (node (lf 20746823) (lf 16383605267518) (lf 20746823) (lf 20746823)) (node (lf 65918635) (lf 8177090283216934) (lf 65918635) (lf 65918635))) (node (node (lf 21242383) (lf 7893275889392656) (lf 21242383) (lf 21242383)) (node (lf 25105) (lf 26863505460) (lf 25105) (lf 25105)) (node (lf 27836386959) (lf 13074970474504) (lf 27836386959) (lf 27836386959)) (node (lf 16271069753) (lf 13080339183664) (lf 16271069753) (lf 16271069753))) (node (node (lf 7612489329617032) (lf 23393754136) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 24878337687) (lf 7895481355115584) (lf 24878337687) (lf 24878337687)) (node (lf 114375) (lf 7329639273875476) (lf 114375) (lf 114375)) (node (lf 205089) (lf 8317830188539960) (lf 205089) (lf 205089)))) (node (node (node (lf 18098693) (lf 201065) (lf 18098693) (lf 18098693)) (node (lf 7661178377) (lf 12528182651934) (lf 7661178377) (lf 7661178377)) (node (lf 25954180767) (lf 14525355555882) (lf 25954180767) (lf 25954180767)) (node (lf 62247653) (lf 14315683870756) (lf 62247653) (lf 62247653))) (node (node (lf 87691) (lf 26894702664) (lf 87691) (lf 87691)) (node (lf 6589009423) (lf 30108860456) (lf 6589009423) (lf 6589009423)) (node (lf 14114132489) (lf 10188751906824) (lf 14114132489) (lf 14114132489)) (node (lf 16455422287022) (lf 8315766725174314) (lf 16455422287022) (lf 16455422287022))) (node (node (lf 75283) (lf 7894100523119632) (lf 75283) (lf 75283)) (node (lf 5516420955310679586) (lf 61492) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 13040392777) (lf 8177086256685064) (lf 13040392777) (lf 13040392777)) (node (lf 65923821) (lf 8388197859500080) (lf 65923821) (lf 65923821))) (node (node (lf 8138255) (lf 24467500056) (lf 8138255) (lf 8138255)) (node (lf 8739122713) (lf 30117249096) (lf 8739122713) (lf 8739122713)) (node (lf 23368217) (lf 8597238751192084) (lf 23368217) (lf 23368217)) (node (lf 199979) (lf 14319978842172) (lf 199979) (lf 199979)))) (node (node (node (lf 18632199) (lf 203659) (lf 18632199) (lf 18632199)) (node (lf 22726658697) (lf 21237897246) (lf 22726658697) (lf 22726658697)) (node (lf 8740172337) (lf 29976721456) (lf 8740172337) (lf 8740172337)) (node (lf 62771943) (lf 8388196248887332) (lf 62771943) (lf 62771943))) (node (node (lf 4865508142411944966) (lf 58820192) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 23802500751) (lf 7894104549651502) (lf 23802500751) (lf 23802500751)) (node (lf 31329718921) (lf 6203875186985992) (lf 31329718921) (lf 31329718921)) (node (lf 28615217) (lf 8175853869497386) (lf 28615217) (lf 28615217))) (node (node (lf 55915157) (lf 7895474912664592) (lf 55915157) (lf 55915157)) (node (lf 7126927893) (lf 27696602166) (lf 7126927893) (lf 7126927893)) (node (lf 43603) (lf 11426507803662) (lf 43603) (lf 43603)) (node (lf 203659) (lf 13492926052402) (lf 203659) (lf 203659))) (node (node (lf 17052177) (lf 13764327936024) (lf 17052177) (lf 17052177)) (node (lf 25952612009) (lf 14521856968712) (lf 25952612009) (lf 25952612009)) (node (lf 108235) (lf 6203878945082404) (lf 108235) (lf 108235)) (node (lf 203071) (lf 16799258171452) (lf 203071) (lf 203071)))) (node (node (node (lf 9808654857) (lf 15419373043728) (lf 9808654857) (lf 9808654857)) (node (lf 31319216777) (lf 13766462826536) (lf 31319216777) (lf 31319216777)) (node (lf 101059) (lf 16247775352888) (lf 101059) (lf 101059)) (node (lf 31333140680) (lf 8174891259944998) (lf 31333140680) (lf 31333140680))) (node (node (lf 27829018251) (lf 6555170228419600) (lf 27829018251) (lf 27829018251)) (node (lf 32123997839) (lf 24447577140) (lf 32123997839) (lf 32123997839)) (node (lf 11688645606021706) (lf 9018899852973064) (lf 11688645606021706) (lf 11688645606021706)) (node (lf 16271074869) (lf 9023439901874218) (lf 16271074869) (lf 16271074869))) (node (node (lf 6414433838244998) (lf 7892177451498520) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 8470687283) (lf 24995993658) (lf 8470687283) (lf 8470687283)) (node (lf 16796599297172) (lf 14312731080718) (lf 16796599297172) (lf 16796599297172)) (node (lf 203023) (lf 8601365946358834) (lf 203023) (lf 203023))) (node (node (lf 59855013) (lf 6766965536346142) (lf 59855013) (lf 59855013)) (node (lf 5660817894048289818) (lf 14525348215822) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 115297) (lf 8385584908751908) (lf 115297) (lf 115297)) (node (lf 214345) (lf 9021519246172228) (lf 214345) (lf 214345))))) (node (node (node (node (lf 71303) (lf 210267) (lf 71303) (lf 71303)) (node (lf 15829952975015) (lf 21226350622) (lf 15829952975015) (lf 15829952975015)) (node (lf 8740691487) (lf 16247770109988) (lf 8740691487) (lf 8740691487)) (node (lf 124611) (lf 8597240898675748) (lf 124611) (lf 124611))) (node (node (lf 27022140041) (lf 26894700596) (lf 27022140041) (lf 27022140041)) (node (lf 16012837) (lf 25813876776) (lf 16012837) (lf 16012837)) (node (lf 60661447) (lf 17622171189328) (lf 60661447) (lf 60661447)) (node (lf 62248164) (lf 6486041923969066) (lf 62248164) (lf 62248164))) (node (node (lf 21258769) (lf 12801165256720) (lf 21258769) (lf 21258769)) (node (lf 25950510761) (lf 27669338164) (lf 25950510761) (lf 25950510761)) (node (lf 8389164252632206) (lf 16236078462984) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 6777925770117427256) (lf 16241447172144) (lf 6777925770117427256) (lf 6777925770117427256))) (node (node (lf 81563) (lf 20421044248) (lf 81563) (lf 81563)) (node (lf 25683644055) (lf 15418964099136) (lf 25683644055) (lf 25683644055)) (node (lf 102039) (lf 11427313110036) (lf 102039) (lf 102039)) (node (lf 202021) (lf 9023166903013432) (lf 202021) (lf 202021)))) (node (node (node (lf 43324037) (lf 197999) (lf 43324037) (lf 43324037)) (node (lf 6587435529) (lf 7471889933956126) (lf 6587435529) (lf 6587435529)) (node (lf 25683648159) (lf 15352405205034) (lf 25683648159) (lf 25683648159)) (node (lf 64346853) (lf 16789594470436) (lf 64346853) (lf 64346853))) (node (node (lf 44906123) (lf 27700010060) (lf 44906123) (lf 44906123)) (node (lf 8468059687) (lf 13217510221870) (lf 8468059687) (lf 8468059687)) (node (lf 5912387943877871624) (lf 6203737748031496) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 29153841) (lf 8316179042037802) (lf 29153841) (lf 29153841))) (node (node (lf 47000211) (lf 7894512839983120) (lf 47000211) (lf 47000211)) (node (lf 25012299410) (lf 7894105623393334) (lf 25012299410) (lf 25012299410)) (node (lf 21273105) (lf 8319473013542920) (lf 21273105) (lf 21273105)) (node (lf 65661164) (lf 8389847126954032) (lf 65661164) (lf 65661164))) (node (node (lf 25677344399) (lf 7894101596861464) (lf 25677344399) (lf 25677344399)) (node (lf 8739121689) (lf 15421642156108) (lf 8739121689) (lf 8739121689)) (node (lf 56994457) (lf 8597651068055572) (lf 56994457) (lf 56994457)) (node (lf 199987) (lf 16793889441852) (lf 199987) (lf 199987)))) (node (node (node (lf 52236935) (lf 215971) (lf 52236935) (lf 52236935)) (node (lf 31319216807) (lf 14589766969374) (lf 31319216807) (lf 31319216807)) (node (lf 17068593) (lf 15972895346736) (lf 17068593) (lf 17068593)) (node (lf 64872167) (lf 8389845516341284) (lf 64872167) (lf 64872167))) (node (node (lf 4866635143709463558) (lf 10464701460496) (lf 4866635143709463558) (lf 4866635143709463558)) (node (lf 32124526247) (lf 13217524908078) (lf 32124526247) (lf 32124526247)) (node (lf 8177644761352328) (lf 7329775102217224) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 33858097) (lf 8176266186360874) (lf 33858097) (lf 33858097))) (node (node (lf 8139287) (lf 28491950096) (lf 8139287) (lf 8139287)) (node (lf 8202250773) (lf 30112530486) (lf 8202250773) (lf 8202250773)) (node (lf 124627) (lf 11701385712654) (lf 124627) (lf 124627)) (node (lf 215971) (lf 16379155085362) (lf 215971) (lf 215971))) (node (node (lf 19799807111184) (lf 15413589088280) (lf 19799807111184) (lf 19799807111184)) (node (lf 13219017609368) (lf 28355622920) (lf 13219017609368) (lf 13219017609368)) (node (lf 104091) (lf 8174203796737060) (lf 104091) (lf 104091)) (node (lf 211265) (lf 17624968783932) (lf 211265) (lf 211265)))) (node (node (node (lf 4758337233296296964) (lf 26213902366) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 8174891678910600) (lf 15415736559656) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 11428729413) (lf 28371355708) (lf 11428729413) (lf 11428729413)) (node (lf 31333126312) (lf 12666679619622) (lf 31333126312) (lf 31333126312))) (node (node (lf 27829026447) (lf 7469963909544976) (lf 27829026447) (lf 27829026447)) (node (lf 8385998717799566) (lf 47737908) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 14918913551) (lf 7330462296989704) (lf 14918913551) (lf 14918913551)) (node (lf 13096848487663668) (lf 7330605104653360) (lf 13096848487663668) (lf 13096848487663668))) (node (node (lf 7656974857) (lf 6766964731039768) (lf 7656974857) (lf 7656974857)) (node (lf 15986880039) (lf 28502960186) (lf 15986880039) (lf 15986880039)) (node (lf 61017) (lf 17611278546958) (lf 61017) (lf 61017)) (node (lf 198933) (lf 14318368225336) (lf 198933) (lf 198933))) (node (node (lf 85543) (lf 7470652983365662) (lf 85543) (lf 85543)) (node (lf 33737762475) (lf 15346766466084) (lf 33737762475) (lf 33737762475)) (node (lf 34418834648) (lf 6486041118662692) (lf 34418834648) (lf 34418834648)) (node (lf 216397) (lf 8319482677219408) (lf 216397) (lf 216397))))) (node (node (node (node (lf 99979) (lf 215393) (lf 99979) (lf 99979)) (node (lf 86569) (lf 21237884958) (lf 86569) (lf 86569)) (node (lf 8470158879) (lf 29974100006) (lf 8470158879) (lf 8470158879)) (node (lf 30724709) (lf 7331015810904100) (lf 30724709) (lf 30724709))) (node (node (lf 7048438653193348) (lf 14594749278262) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 28598821) (lf 26887622696) (lf 28598821) (lf 28598821)) (node (lf 102985) (lf 17624188387438) (lf 102985) (lf 102985)) (node (lf 29138479) (lf 7330466860392490) (lf 29138479) (lf 29138479))) (node (node (lf 23794622089) (lf 15412515334160) (lf 23794622089) (lf 23794622089)) (node (lf 25816292520) (lf 15420836846644) (lf 25816292520) (lf 25816292520)) (node (lf 10892384841) (lf 7331424369671176) (lf 10892384841) (lf 10892384841)) (node (lf 128635) (lf 6909217270168624) (lf 128635) (lf 128635))) (node (node (lf 41760403) (lf 20432578584) (lf 41760403) (lf 41760403)) (node (lf 8668436978558102) (lf 15420031539272) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 25473621) (lf 7330051590738964) (lf 25473621) (lf 25473621)) (node (lf 197927) (lf 9023579219876920) (lf 197927) (lf 197927)))) (node (node (node (lf 100997) (lf 215409) (lf 100997) (lf 100997)) (node (lf 14103628297) (lf 13215365890078) (lf 14103628297) (lf 14103628297)) (node (lf 13219823967390) (lf 16240641883690) (lf 13219823967390) (lf 13219823967390)) (node (lf 64342693) (lf 8316590553594916) (lf 64342693) (lf 64342693))) (node (node (lf 37819524) (lf 99916) (lf 37819524) (lf 37819524)) (node (lf 14914706987) (lf 14591904999470) (lf 14914706987) (lf 14914706987)) (node (lf 31325523593) (lf 6696318960945160) (lf 31325523593) (lf 31325523593)) (node (lf 33873489) (lf 13491852310570) (lf 33873489) (lf 33873489))) (node (node (lf 11422411269) (lf 7261743893483536) (lf 11422411269) (lf 11422411269)) (node (lf 16655125669522) (lf 13218598649910) (lf 16655125669522) (lf 16655125669522)) (node (lf 30253883081) (lf 5992632319232014) (lf 30253883081) (lf 30253883081)) (node (lf 33878593) (lf 8601228238968880) (lf 33878593) (lf 33878593))) (node (node (lf 15281266961550) (lf 7261195211407384) (lf 15281266961550) (lf 15281266961550)) (node (lf 16257413673) (lf 61516) (lf 16257413673) (lf 16257413673)) (node (lf 15422343712920) (lf 15962810120212) (lf 15422343712920) (lf 15422343712920)) (node (lf 210231) (lf 16383181627452) (lf 210231) (lf 210231)))) (node (node (node (lf 43855495) (lf 199555) (lf 43855495) (lf 43855495)) (node (lf 24876765861) (lf 41480222) (lf 24876765861) (lf 24876765861)) (node (lf 34544647857) (lf 29977245746) (lf 34544647857) (lf 34544647857)) (node (lf 119401) (lf 9023439096567844) (lf 119401) (lf 119401))) (node (node (lf 21378702983) (lf 10464707751952) (lf 21378702983) (lf 21378702983)) (node (lf 25681548967) (lf 45652014) (lf 25681548967) (lf 25681548967)) (node (lf 20748875) (lf 6204150064894984) (lf 20748875) (lf 20748875)) (node (lf 12956659544530992) (lf 8317828309491754) (lf 12956659544530992) (lf 12956659544530992))) (node (node (lf 41759383) (lf 5921852599843864) (lf 41759383) (lf 41759383)) (node (lf 15718443541) (lf 7472306008916026) (lf 15718443541) (lf 15718443541)) (node (lf 6128983214411523140) (lf 8315625528123406) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 198921) (lf 8598067411450930) (lf 198921) (lf 198921))) (node (node (lf 20003) (lf 27688737816) (lf 20003) (lf 20003)) (node (lf 13219017609368) (lf 14311929716744) (lf 13219017609368) (lf 13219017609368)) (node (lf 25475661) (lf 6274522567693348) (lf 25475661) (lf 25475661)) (node (lf 222127) (lf 9021518440865854) (lf 222127) (lf 222127)))) (node (node (node (lf 22720877191) (lf 26213914654) (lf 22720877191) (lf 22720877191)) (node (lf 15490603) (lf 7893828866436136) (lf 15490603) (lf 15490603)) (node (lf 30791799493) (lf 31193878588) (lf 30791799493) (lf 30791799493)) (node (lf 29152811) (lf 13491315439654) (lf 29152811) (lf 29152811))) (node (node (lf 7259959083474570) (lf 11564213096464) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 90673) (lf 48788532) (lf 90673) (lf 90673)) (node (lf 6020685853485730830) (lf 7330599735944200) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 64342741) (lf 12668021796912) (lf 64342741) (lf 64342741))) (node (node (lf 24870465173) (lf 11565304664088) (lf 24870465173) (lf 24870465173)) (node (lf 5588619561984085014) (lf 7472856570040384) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 111315) (lf 9021511998414862) (lf 111315) (lf 111315)) (node (lf 213273) (lf 16792278825016) (lf 213273) (lf 213273))) (node (node (lf 5299825134215644166) (lf 11978409008158) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 17205419660442) (lf 15348108648484) (lf 17205419660442) (lf 17205419660442)) (node (lf 54887) (lf 7330466055086116) (lf 54887) (lf 54887)) (node (lf 216399) (lf 8390126299830352) (lf 216399) (lf 216399)))))) (node (node (node (node (node (lf 5639) (lf 217429) (lf 9023994757965904) (lf 5639)) (node (lf 31050257063) (lf 7893277768440862) (lf 31050257063) (lf 31050257063)) (node (lf 17070645) (lf 29973575716) (lf 17070645) (lf 17070645)) (node (lf 124645) (lf 9019315927932964) (lf 124645) (lf 124645))) (node (node (lf 20573393541) (lf 13424769657896) (lf 20573393541) (lf 20573393541)) (node (lf 31455796395) (lf 25008567336) (lf 31455796395) (lf 31455796395)) (node (lf 8036632260609156) (lf 32807643196) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 65920747) (lf 16789862905894) (lf 65920747) (lf 65920747))) (node (node (lf 6581132809) (lf 22586347536) (lf 6581132809) (lf 6581132809)) (node (lf 12869137) (lf 15418957791284) (lf 12869137) (lf 12869137)) (node (lf 28105870991) (lf 8175436989231112) (lf 28105870991) (lf 28105870991)) (node (lf 64868023) (lf 8316179847344176) (lf 64868023) (lf 64868023))) (node (node (lf 12664958429320) (lf 11977609993240) (lf 12664958429320) (lf 12664958429320)) (node (lf 25684176551) (lf 15418957797440) (lf 25684176551) (lf 25684176551)) (node (lf 108231) (lf 6485214337452052) (lf 108231) (lf 108231)) (node (lf 217375) (lf 8598068216757304) (lf 217375) (lf 217375)))) (node (node (node (lf 9703941) (lf 202083) (lf 9703941) (lf 9703941)) (node (lf 7663276583) (lf 12528171117598) (lf 7663276583) (lf 7663276583)) (node (lf 25954186911) (lf 14524550246442) (lf 25954186911) (lf 25954186911)) (node (lf 30722629) (lf 9019865683750948) (lf 30722629) (lf 30722629))) (node (node (lf 11279883) (lf 50364451) (lf 11279883) (lf 11279883)) (node (lf 6589011471) (lf 7895890450753576) (lf 6589011471) (lf 6589011471)) (node (lf 14116229701) (lf 6905913366551560) (lf 14116229701) (lf 14116229701)) (node (lf 32139496622) (lf 9019316733239338) (lf 32139496622) (lf 32139496622))) (node (node (lf 54878865) (lf 12526303603728) (lf 54878865) (lf 54878865)) (node (lf 7933291059) (lf 55617588) (lf 7933291059) (lf 7933291059)) (node (lf 25469519) (lf 8316999112361992) (lf 25469519) (lf 25469519)) (node (lf 65918651) (lf 8317004481071152) (lf 65918651) (lf 65918651))) (node (node (lf 79509) (lf 7471614250740760) (lf 79509) (lf 79509)) (node (lf 7664855593) (lf 7895894745720904) (lf 7664855593) (lf 7664855593)) (node (lf 31769177) (lf 6697282644239380) (lf 31769177) (lf 31769177)) (node (lf 208167) (lf 16380765699132) (lf 208167) (lf 208167)))) (node (node (node (lf 3936775) (lf 200053) (lf 3936775) (lf 3936775)) (node (lf 5335924988247821320) (lf 13765133242398) (lf 5335924988247821320) (lf 5335924988247821320)) (node (lf 17071677) (lf 12255710962736) (lf 17071677) (lf 17071677)) (node (lf 27577895) (lf 8317002870458404) (lf 27577895) (lf 27577895))) (node (node (lf 10611334667) (lf 55617603) (lf 10611334667) (lf 10611334667)) (node (lf 14914706959) (lf 7893829671742510) (lf 14914706959) (lf 14914706959)) (node (lf 31329723081) (lf 8385168833792008) (lf 31329723081) (lf 31329723081)) (node (lf 28627505) (lf 16790399776810) (lf 28627505) (lf 28627505))) (node (node (lf 40184467) (lf 15412515346448) (lf 40184467) (lf 40184467)) (node (lf 8201201189) (lf 15417615620150) (lf 8201201189) (lf 8201201189)) (node (lf 28105609360) (lf 8174063404992526) (lf 28105609360) (lf 28105609360)) (node (lf 197891) (lf 8386548860481586) (lf 197891) (lf 197891))) (node (node (lf 17055249) (lf 13764316401688) (lf 17055249) (lf 17055249)) (node (lf 5624718383880622104) (lf 30120394836) (lf 5624718383880622104) (lf 5624718383880622104)) (node (lf 114379) (lf 8598063384919060) (lf 114379) (lf 114379)) (node (lf 201017) (lf 16798721298492) (lf 201017) (lf 201017)))) (node (node (node (lf 5509489161) (lf 13421542128656) (lf 5509489161) (lf 5509489161)) (node (lf 31317117577) (lf 23397948456) (lf 31317117577) (lf 31317117577)) (node (lf 34410429616) (lf 15349992946744) (lf 34410429616) (lf 34410429616)) (node (lf 6489412817325690920) (lf 6486041387098150) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 27829019279) (lf 5921851526102032) (lf 27829019279) (lf 27829019279)) (node (lf 32123999887) (lf 45674542) (lf 32123999887) (lf 32123999887)) (node (lf 5984586550283113540) (lf 8174474916549640) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 64874163) (lf 9023165023965226) (lf 64874163) (lf 64874163))) (node (node (lf 41758343) (lf 7047752515075096) (lf 41758343) (lf 41758343)) (node (lf 5552520258781471780) (lf 14181197191226) (lf 5552520258781471780) (lf 5552520258781471780)) (node (lf 32939281045) (lf 8597650262749198) (lf 32939281045) (lf 32939281045)) (node (lf 208137) (lf 8600953629495346) (lf 208137) (lf 208137))) (node (node (lf 26503717) (lf 30104666136) (lf 26503717) (lf 26503717)) (node (lf 8202774059) (lf 15347297571854) (lf 8202774059) (lf 8202774059)) (node (lf 115423) (lf 7330053738222628) (lf 115423) (lf 115423)) (node (lf 206149) (lf 9023580025183294) (lf 206149) (lf 206149))))) (node (node (node (node (lf 71301) (lf 217431) (lf 71301) (lf 71301)) (node (lf 24607805063) (lf 12803044304926) (lf 24607805063) (lf 24607805063)) (node (lf 8740697631) (lf 15971281588260) (lf 8740697631) (lf 8740697631)) (node (lf 118467) (lf 7330603494040612) (lf 118467) (lf 118467))) (node (node (lf 27022135941) (lf 51207214) (lf 27022135941) (lf 27022135941)) (node (lf 12867109) (lf 7472303592996904) (lf 12867109) (lf 12867109)) (node (lf 54366919) (lf 16385215880254) (lf 54366919) (lf 54366919)) (node (lf 61707947) (lf 8319477040074790) (lf 61707947) (lf 61707947))) (node (node (lf 10884489743) (lf 11976547785744) (lf 10884489743) (lf 10884489743)) (node (lf 17064489) (lf 15420031537204) (lf 17064489) (lf 17064489)) (node (lf 32132402831) (lf 13487288907784) (lf 32132402831) (lf 32132402831)) (node (lf 17345860153) (lf 13492657616944) (lf 17345860153) (lf 17345860153))) (node (node (lf 14868143221896) (lf 12527360043032) (lf 14868143221896) (lf 14868143221896)) (node (lf 33200369319) (lf 27699223616) (lf 33200369319) (lf 33200369319)) (node (lf 126687) (lf 8385170444404756) (lf 126687) (lf 126687)) (node (lf 206113) (lf 8599305167347768) (lf 206113) (lf 206113)))) (node (node (node (lf 18106885) (lf 204137) (lf 18106885) (lf 18106885)) (node (lf 14107824679) (lf 24469072926) (lf 14107824679) (lf 14107824679)) (node (lf 25684700847) (lf 15349989276714) (lf 25684700847) (lf 25684700847)) (node (lf 64344805) (lf 15964957603876) (lf 64344805) (lf 64344805))) (node (node (lf 104075) (lf 14183106911304) (lf 104075) (lf 104075)) (node (lf 14911036967) (lf 44101672) (lf 14911036967) (lf 14911036967)) (node (lf 5912387943877872708) (lf 7328538151626760) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 29153897) (lf 12667216490538) (lf 29153897) (lf 29153897))) (node (node (lf 13380115) (lf 12801181512720) (lf 13380115) (lf 13380115)) (node (lf 5516420955041973266) (lf 6768205708162102) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 21273161) (lf 8317823746088968) (lf 21273161) (lf 21273161)) (node (lf 67496685) (lf 8599304093605936) (lf 67496685) (lf 67496685))) (node (node (lf 16530959) (lf 7049676660438040) (lf 16530959) (lf 16530959)) (node (lf 16257413687) (lf 52490312) (lf 16257413687) (lf 16257413687)) (node (lf 31765017) (lf 9019451219403796) (lf 31765017) (lf 31765017)) (node (lf 203051) (lf 15969252575292) (lf 203051) (lf 203051)))) (node (node (node (lf 37556871) (lf 211321) (lf 37556871) (lf 37556871)) (node (lf 31317118629) (lf 41457694) (lf 31317118629) (lf 31317118629)) (node (lf 17070649) (lf 14527773057072) (lf 17070649) (lf 17070649)) (node (lf 64869095) (lf 8599302482993188) (lf 64869095) (lf 64869095))) (node (node (lf 4866635141830415366) (lf 99960) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 32124526251) (lf 12805208044590) (lf 32124526251) (lf 32124526251)) (node (lf 8177645701663940) (lf 6274243931687944) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 33870417) (lf 8316591358901290) (lf 33870417) (lf 33870417))) (node (node (lf 55913093) (lf 27686640656) (lf 55913093) (lf 55913093)) (node (lf 15717393957) (lf 7895892329801782) (lf 15717393957) (lf 15717393957)) (node (lf 42515) (lf 7329775907523598) (lf 42515) (lf 42515)) (node (lf 205711) (lf 14317562918962) (lf 205711) (lf 205711))) (node (node (lf 25440785) (lf 26883428376) (lf 25440785) (lf 25440785)) (node (lf 25952611993) (lf 15346490689544) (lf 25952611993) (lf 25952611993)) (node (lf 128723) (lf 6485353923890212) (lf 128723) (lf 128723)) (node (lf 205119) (lf 17623895038012) (lf 205119) (lf 205119)))) (node (node (node (lf 4757210232804084740) (lf 51191824) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 31321313929) (lf 22568527912) (lf 31321313929) (lf 31321313929)) (node (lf 102083) (lf 16385214307384) (lf 102083) (lf 102083)) (node (lf 31333140648) (lf 8315628749348902) (lf 31333140648) (lf 31333140648))) (node (node (lf 23529856647) (lf 6766276462525456) (lf 23529856647) (lf 23529856647)) (node (lf 32128196239) (lf 14592978742324) (lf 32128196239) (lf 32128196239)) (node (lf 11688645606021700) (lf 6486037360566280) (lf 11688645606021700) (lf 11688645606021700)) (node (lf 15733664309) (lf 6486180168229936) (lf 15733664309) (lf 15733664309))) (node (node (lf 78361) (lf 10878109891608) (lf 78361) (lf 78361)) (node (lf 7664854567) (lf 48797754) (lf 7664854567) (lf 7664854567)) (node (lf 16796195850388) (lf 15962004813838) (lf 16796195850388) (lf 16796195850388)) (node (lf 204047) (lf 9023990731434034) (lf 204047) (lf 204047))) (node (node (lf 30645766788) (lf 7048440515153950) (lf 30645766788) (lf 30645766788)) (node (lf 25684698795) (lf 15349981936654) (lf 25684698795) (lf 25684698795)) (node (lf 6345578553394901072) (lf 8596691142857764) (lf 6345578553394901072) (lf 6345578553394901072)) (node (lf 216393) (lf 8319481066606660) (lf 216393) (lf 216393))))) (node (node (node (node (lf 75399) (lf 207763) (lf 75399) (lf 75399)) (node (lf 15828877659782) (lf 14177439082526) (lf 15828877659782) (lf 15828877659782)) (node (lf 8471211567) (lf 16797525927972) (lf 8471211567) (lf 8471211567)) (node (lf 16661580728514) (lf 9019453366887460) (lf 16661580728514) (lf 16661580728514))) (node (node (lf 27022144137) (lf 30115938356) (lf 27022144137) (lf 27022144137)) (node (lf 28595749) (lf 13766463885352) (lf 28595749) (lf 28595749)) (node (lf 54365831) (lf 17623358165075) (lf 54365831) (lf 54365831)) (node (lf 122479) (lf 12117460672554) (lf 122479) (lf 122479))) (node (node (lf 38084233) (lf 13213483690000) (lf 38084233) (lf 38084233)) (node (lf 23802499729) (lf 30089975860) (lf 23802499729) (lf 23802499729)) (node (lf 8389164252630158) (lf 16373517940744) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 6777679273082794040) (lf 16378886649904) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 79507) (lf 14176633776152) (lf 79507) (lf 79507)) (node (lf 33201942183) (lf 30115151936) (lf 33201942183) (lf 33201942183)) (node (lf 126615) (lf 6204151675507732) (lf 126615) (lf 126615)) (node (lf 204069) (lf 8390123078604856) (lf 204069) (lf 204069)))) (node (node (node (lf 51712645) (lf 205711) (lf 51712645) (lf 51712645)) (node (lf 14105727525) (lf 7894102402167838) (lf 14105727525) (lf 14105727525)) (node (lf 6768549873409182) (lf 15971283161130) (lf 6768549873409182) (lf 6768549873409182)) (node (lf 62245573) (lf 17614231336996) (lf 62245573) (lf 62245573))) (node (node (lf 53302923) (lf 28505319500) (lf 53302923) (lf 53302923)) (node (lf 6319525391) (lf 13767268132910) (lf 6319525391) (lf 6319525391)) (node (lf 31325523653) (lf 6274106492733448) (lf 31325523653) (lf 31325523653)) (node (lf 33873513) (lf 8597654020845610) (lf 33873513) (lf 33873513))) (node (node (lf 47003283) (lf 13213498376208) (lf 47003283) (lf 47003283)) (node (lf 32529542323) (lf 25012237366) (lf 32529542323) (lf 32529542323)) (node (lf 25469513) (lf 8389841758244872) (lf 25469513) (lf 25469513)) (node (lf 67234028) (lf 8600953361059888) (lf 67234028) (lf 67234028))) (node (node (lf 15277104901262) (lf 12802255254552) (lf 15277104901262) (lf 15277104901262)) (node (lf 16257413685) (lf 55617612) (lf 16257413685) (lf 16257413685)) (node (lf 59093705) (lf 13076581087252) (lf 59093705) (lf 59093705)) (node (lf 202035) (lf 17618526308412) (lf 202035) (lf 202035)))) (node (node (node (lf 39657095) (lf 217465) (lf 39657095) (lf 39657095)) (node (lf 24874667657) (lf 28495620126) (lf 24874667657) (lf 24874667657)) (node (lf 5769115597764849712) (lf 16241447183920) (lf 5769115597764849712) (lf 5769115597764849712)) (node (lf 62770855) (lf 9023164218658852) (lf 62770855) (lf 62770855))) (node (node (lf 21378702987) (lf 6554757911556112) (lf 21378702987) (lf 21378702987)) (node (lf 25682075279) (lf 25815449646) (lf 25682075279) (lf 25682075279)) (node (lf 8177645701663880) (lf 8174200038640648) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 12956659814027344) (lf 8317003675764778) (lf 12956659814027344) (lf 12956659814027344))) (node (node (lf 14430743) (lf 15412521648144) (lf 14430743) (lf 14430743)) (node (lf 15719494197) (lf 47771702) (lf 15719494197) (lf 15719494197)) (node (lf 108179) (lf 8315213211259918) (lf 108179) (lf 108179)) (node (lf 218023) (lf 16791473518642) (lf 218023) (lf 218023))) (node (node (lf 19804110994448) (lf 20432590872) (lf 19804110994448) (lf 19804110994448)) (node (lf 25818393768) (lf 29966235656) (lf 25818393768) (lf 25818393768)) (node (lf 128667) (lf 8314941286140964) (lf 128667) (lf 128667)) (node (lf 215361) (lf 7331843934292030) (lf 215361) (lf 215361)))) (node (node (node (lf 4758337233298133510) (lf 13424767036446) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 8175441434724488) (lf 22580062248) (lf 8175441434724488) (lf 8175441434724488)) (node (lf 5840188786643076100) (lf 29981968444) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 31332602024) (lf 8175441015762982) (lf 31332602024) (lf 31332602024))) (node (node (lf 6132957785691270) (lf 7892176377756688) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 8386960926004366) (lf 13768878748724) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 6020685853485732934) (lf 8174887233413128) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 13096641922902068) (lf 8315767530480688) (lf 13096641922902068) (lf 13096641922902068))) (node (node (lf 14955017) (lf 7048439709847576) (lf 14955017) (lf 14955017)) (node (lf 8470160935) (lf 15418158792762) (lf 8470160935) (lf 8470160935)) (node (lf 60999) (lf 7331837491841038) (lf 60999) (lf 60999)) (node (lf 205077) (lf 15967641958456) (lf 205077) (lf 205077))) (node (node (lf 7394316839) (lf 7892865451577374) (lf 7394316839) (lf 7394316839)) (node (lf 13081846043802) (lf 14522669618212) (lf 13081846043802) (lf 13081846043802)) (node (lf 34418834640) (lf 12116655366180) (lf 34418834640) (lf 34418834640)) (node (lf 218445) (lf 8389851421921360) (lf 218445) (lf 218445))))) (node (node (node (node (lf 99987) (lf 217441) (lf 99987) (lf 99987)) (node (lf 6587436581) (lf 41445406) (lf 6587436581) (lf 6587436581)) (node (lf 5730834862954798110) (lf 15972892725286) (lf 5730834862954798110) (lf 5730834862954798110)) (node (lf 27576901) (lf 8175440747327524) (lf 27576901) (lf 27576901))) (node (node (lf 7048439726935172) (lf 15419384053818) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 28604977) (lf 15415736571944) (lf 28604977) (lf 28604977)) (node (lf 14112034373) (lf 5780013451320328) (lf 14112034373) (lf 14112034373)) (node (lf 12885122300288046) (lf 8174891796815914) (lf 12885122300288046) (lf 12885122300288046))) (node (node (lf 28089589385) (lf 19358836752) (lf 28089589385) (lf 28089589385)) (node (lf 23802237072) (lf 27680349236) (lf 23802237072) (lf 23802237072)) (node (lf 13040393805) (lf 8175849306094600) (lf 13040393805) (lf 13040393805)) (node (lf 128755) (lf 8175854674803760) (lf 128755) (lf 128755))) (node (node (lf 41760395) (lf 39872536) (lf 41760395) (lf 41760395)) (node (lf 8668024526163094) (lf 26875041864) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 23374409) (lf 8385582761268244) (lf 23374409) (lf 23374409)) (node (lf 200999) (lf 13494536666172) (lf 200999) (lf 200999)))) (node (node (node (lf 43330181) (lf 216433) (lf 43330181) (lf 43330181)) (node (lf 7663276553) (lf 7894514719031326) (lf 7663276553) (lf 7663276553)) (node (lf 13219822918814) (lf 16383600024618) (lf 13219822918814) (lf 13219822918814)) (node (lf 60132005) (lf 8598065532402724) (lf 60132005) (lf 60132005))) (node (node (lf 73231) (lf 15420862808142) (lf 73231) (lf 73231)) (node (lf 14910510607) (lf 15416541866030) (lf 14910510607) (lf 14910510607)) (node (lf 31327621829) (lf 6907425195051016) (lf 31327621829) (lf 31327621829)) (node (lf 33873457) (lf 14316489177130) (lf 33873457) (lf 33873457))) (node (node (lf 9714463336047620) (lf 7895062595801104) (lf 9714463336047620) (lf 9714463336047620)) (node (lf 8202250803) (lf 25817546806) (lf 8202250803) (lf 8202250803)) (node (lf 28105872017) (lf 6203738553337870) (lf 28105872017) (lf 28105872017)) (node (lf 17345856065) (lf 9023440707180592) (lf 17345856065) (lf 17345856065))) (node (node (lf 7824008685366414) (lf 7472301445513240) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 16257413657) (lf 28508203086) (lf 16257413657) (lf 16257413657)) (node (lf 48733) (lf 16237689075732) (lf 48733) (lf 48733)) (node (lf 213303) (lf 16795500060732) (lf 213303) (lf 213303)))) (node (node (node (lf 52252295) (lf 201607) (lf 52252295) (lf 52252295)) (node (lf 23800924809) (lf 11979751185448) (lf 23800924809) (lf 23800924809)) (node (lf 34544644785) (lf 16797529598002) (lf 34544644785) (lf 34544644785)) (node (lf 31773257) (lf 9023988852385828) (lf 31773257) (lf 31773257))) (node (node (lf 23526186631) (lf 7469551592681488) (lf 23526186631) (lf 23526186631)) (node (lf 23533014671) (lf 27694505006) (lf 23533014671) (lf 23533014671)) (node (lf 61710027) (lf 11700580406280) (lf 61710027) (lf 61710027)) (node (lf 124531) (lf 8388197054193706) (lf 124531) (lf 124531))) (node (node (lf 40185479) (lf 6132958833949720) (lf 40185479) (lf 40185479)) (node (lf 8201194005) (lf 25818595386) (lf 8201194005) (lf 8201194005)) (node (lf 6128138514200037396) (lf 7330600541250574) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 200969) (lf 9020279879662642) (lf 200969) (lf 200969))) (node (node (lf 22051) (lf 7895888303269912) (lf 22051) (lf 22051)) (node (lf 25818386584) (lf 15352396292104) (lf 25818386584) (lf 25818386584)) (node (lf 24422989) (lf 6485628801799204) (lf 24422989) (lf 24422989)) (node (lf 198981) (lf 8319480261300286) (lf 198981) (lf 198981)))) (node (node (node (lf 27015844487) (lf 15419376713758) (lf 27015844487) (lf 27015844487)) (node (lf 5372024291182003210) (lf 24471694376) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 28641168005) (lf 31197024316) (lf 28641168005) (lf 28641168005)) (node (lf 62773995) (lf 14315952306214) (lf 62773995) (lf 62773995))) (node (node (lf 7259959083474566) (lf 6766963657297936) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 17064495) (lf 13769684058164) (lf 17064495) (lf 17064495)) (node (lf 28105873095) (lf 8175024672367624) (lf 28105873095) (lf 28105873095)) (node (lf 32946899156) (lf 6697698719199280) (lf 32946899156) (lf 32946899156))) (node (node (lf 24870465161) (lf 22588444696) (lf 24870465161) (lf 24870465161)) (node (lf 25684176563) (lf 13769696645184) (lf 25684176563) (lf 25684176563)) (node (lf 114393) (lf 8600948797657102) (lf 114393) (lf 114393)) (node (lf 217369) (lf 17616915691576) (lf 217369) (lf 217369))) (node (node (lf 5299825683971458054) (lf 6415534129699870) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 17205014647962) (lf 14523743364132) (lf 17205014647962) (lf 17205014647962)) (node (lf 58987) (lf 8174890991509540) (lf 58987) (lf 58987)) (node (lf 218447) (lf 8601232533936208) (lf 218447) (lf 218447)))))) (node (node (node (node (node (lf 34323) (lf 221525) (lf 8390129521055848) (lf 34323)) (node (lf 24606232199) (lf 11978426833950) (lf 24606232199) (lf 24606232199)) (node (lf 97855) (lf 14525353983012) (lf 97855) (lf 97855)) (node (lf 117443) (lf 6486178557617188) (lf 117443) (lf 117443))) (node (node (lf 22720877189) (lf 13425306530856) (lf 22720877189) (lf 22720877189)) (node (lf 31452649098) (lf 7050091124785192) (lf 31452649098) (lf 31452649098)) (node (lf 15696546595972) (lf 34415116348) (lf 15696546595972) (lf 15696546595972)) (node (lf 62772939) (lf 17614499772454) (lf 62772939) (lf 62772939))) (node (node (lf 10876100105) (lf 11976529959952) (lf 10876100105) (lf 10876100105)) (node (lf 25129) (lf 25801293876) (lf 25129) (lf 25129)) (node (lf 32132931215) (lf 8316174478635016) (lf 32132931215) (lf 32132931215)) (node (lf 33215335606) (lf 8597654826151984) (lf 33215335606) (lf 33215335606))) (node (node (lf 14863981684872) (lf 7893276963134488) (lf 14863981684872) (lf 14863981684872)) (node (lf 25684176535) (lf 25801300032) (lf 25684176535) (lf 25684176535)) (node (lf 126675) (lf 11289874155540) (lf 126675) (lf 126675)) (node (lf 218399) (lf 9020693001832504) (lf 218399) (lf 218399)))) (node (node (node (lf 18092549) (lf 207203) (lf 18092549) (lf 18092549)) (node (lf 6587436553) (lf 7471615056047134) (lf 6587436553) (lf 6587436553)) (node (lf 25954184879) (lf 28364535850) (lf 25954184879) (lf 25954184879)) (node (lf 30722597) (lf 13078728570916) (lf 30722597) (lf 30722597))) (node (node (lf 73355) (lf 50366016) (lf 73355) (lf 73355)) (node (lf 14911036971) (lf 28498241576) (lf 14911036971) (lf 14911036971)) (node (lf 11964549641) (lf 7328125834763272) (lf 11964549641) (lf 11964549641)) (node (lf 32139484334) (lf 12254899627050) (lf 32139484334) (lf 32139484334))) (node (node (lf 28097979017) (lf 24465402896) (lf 28097979017) (lf 28097979017)) (node (lf 7932765715) (lf 30096277556) (lf 7932765715) (lf 7932765715)) (node (lf 13040393745) (lf 8387367857063944) (lf 13040393745) (lf 13040393745)) (node (lf 67499765) (lf 8177091625394224) (lf 67499765) (lf 67499765))) (node (node (lf 78996) (lf 7893826718952472) (lf 78996) (lf 78996)) (node (lf 7664855577) (lf 28506630216) (lf 7664855577) (lf 7664855577)) (node (lf 25473561) (lf 7330601346556948) (lf 25473561) (lf 25473561)) (node (lf 216361) (lf 16793084132412) (lf 216361) (lf 216361)))) (node (node (node (lf 10228231) (lf 205173) (lf 10228231) (lf 10228231)) (node (lf 23800925861) (lf 26885001246) (lf 23800925861) (lf 23800925861)) (node (lf 17071673) (lf 15349185540144) (lf 17071673) (lf 17071673)) (node (lf 29150759) (lf 8177090014781476) (lf 29150759) (lf 29150759))) (node (node (lf 10611334663) (lf 55674452) (lf 10611334663) (lf 10611334663)) (node (lf 23802500775) (lf 24473267246) (lf 23802500775) (lf 23802500775)) (node (lf 29180138121) (lf 8596275067897864) (lf 29180138121) (lf 29180138121)) (node (lf 33872465) (lf 17615036643370) (lf 33872465) (lf 33872465))) (node (node (lf 55913107) (lf 19358849040) (lf 55913107) (lf 55913107)) (node (lf 8201201173) (lf 24459122742) (lf 8201201173) (lf 8201201173)) (node (lf 30119664784) (lf 8314800894396430) (lf 30119664784) (lf 30119664784)) (node (lf 199555) (lf 8597655094587442) (lf 199555) (lf 199555))) (node (node (lf 25443857) (lf 7472851201331224) (lf 25443857) (lf 25443857)) (node (lf 5624718865320136728) (lf 55636052) (lf 5624718865320136728) (lf 5624718865320136728)) (node (lf 128735) (lf 9023162071175188) (lf 128735) (lf 128735)) (node (lf 205113) (lf 17623358165052) (lf 205113) (lf 205113)))) (node (node (node (lf 9804456457) (lf 13426105548816) (lf 9804456457) (lf 9804456457)) (node (lf 24876765833) (lf 12529507526696) (lf 24876765833) (lf 24876765833)) (node (lf 34410426544) (lf 14527775154232) (lf 34410426544) (lf 34410426544)) (node (lf 31333388969) (lf 12116923801638) (lf 31333388969) (lf 31333388969))) (node (node (lf 23529856651) (lf 6132957760207888) (lf 23529856651) (lf 23529856651)) (node (lf 25681546895) (lf 12806265531444) (lf 25681546895) (lf 25681546895)) (node (lf 11687544482993220) (lf 8315212405953544) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 65922739) (lf 8390121199556650) (lf 65922739) (lf 65922739))) (node (node (lf 48053911) (lf 10878098357272) (lf 48053911) (lf 48053911)) (node (lf 5552520258781471764) (lf 14593515624506) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 16796599297220) (lf 13075775780878) (lf 16796599297220) (lf 16796599297220)) (node (lf 197903) (lf 9023166097707058) (lf 197903) (lf 197903))) (node (node (lf 5263726380768838660) (lf 39907352) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 16524801579) (lf 15349176627214) (lf 16524801579) (lf 16524801579)) (node (lf 114383) (lf 8174478674646052) (lf 114383) (lf 114383)) (node (lf 209221) (lf 9023992342046782) (lf 209221) (lf 209221))))) (node (node (node (node (lf 75397) (lf 218455) (lf 75397) (lf 75397)) (node (lf 31052357287) (lf 13215362738206) (lf 31052357287) (lf 31052357287)) (node (lf 8740695599) (lf 15972892200996) (lf 8740695599) (lf 8740695599)) (node (lf 124651) (lf 8315765919867940) (lf 124651) (lf 124651))) (node (node (lf 22722978441) (lf 26220194868) (lf 22722978441) (lf 22722978441)) (node (lf 16015915) (lf 7894516061208616) (lf 16015915) (lf 16015915)) (node (lf 60658375) (lf 15972903735376) (lf 60658375) (lf 60658375)) (node (lf 121453) (lf 8389845784776742) (lf 121453) (lf 121453))) (node (node (lf 12853769) (lf 23391656976) (lf 12853769) (lf 12853769)) (node (lf 12866065) (lf 26875039796) (lf 12866065) (lf 12866065)) (node (lf 8389164252632262) (lf 14311925774344) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 6777925770117435480) (lf 14317294483504) (lf 6777925770117435480) (lf 6777925770117435480))) (node (node (lf 14868143220872) (lf 13214557431832) (lf 14868143220872) (lf 14868143220872)) (node (lf 25683650215) (lf 14594330372160) (lf 25683650215) (lf 25683650215)) (node (lf 114327) (lf 8596276678510612) (lf 114327) (lf 114327)) (node (lf 198949) (lf 9021517635559480) (lf 198949) (lf 198949)))) (node (node (node (lf 70277) (lf 207209) (lf 70277) (lf 70277)) (node (lf 14103629321) (lf 6768202486936606) (lf 14103629321) (lf 14103629321)) (node (lf 25684700831) (lf 14526160865322) (lf 25684700831) (lf 25684700831)) (node (lf 61196997) (lf 16239836559396) (lf 61196997) (lf 61196997))) (node (node (lf 40705675) (lf 15420057501768) (lf 40705675) (lf 40705675)) (node (lf 8468585999) (lf 12530312833070) (lf 8468585999) (lf 8468585999)) (node (lf 5911824443228325896) (lf 5851894024521736) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 33873517) (lf 6697697913892906) (lf 33873517) (lf 33873517))) (node (node (lf 4938833749578622995) (lf 25002275856) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 5516420955310408722) (lf 12806270252086) (lf 5516420955310408722) (lf 5516420955310408722)) (node (lf 10891858449) (lf 8388192490790920) (lf 10891858449) (lf 10891858449)) (node (lf 67237108) (lf 9021516561817648) (lf 67237108) (lf 67237108))) (node (node (lf 5155429569463331854) (lf 12802243720216) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 16255315497) (lf 15420836846668) (lf 16255315497) (lf 16255315497)) (node (lf 59093717) (lf 12664263700500) (lf 59093717) (lf 59093717)) (node (lf 204075) (lf 16244131530812) (lf 204075) (lf 204075)))) (node (node (node (lf 39654023) (lf 213369) (lf 39654023) (lf 39654023)) (node (lf 24876765863) (lf 27690310686) (lf 24876765863) (lf 24876765863)) (node (lf 17070641) (lf 15352406777904) (lf 17070641) (lf 17070641)) (node (lf 61198023) (lf 9021514951204900) (lf 61198023) (lf 61198023))) (node (node (lf 4866635143709728266) (lf 5569595485728784) (lf 4866635143709728266) (lf 4866635143709728266)) (node (lf 25682075303) (lf 25010140206) (lf 25682075303) (lf 25682075303)) (node (lf 7614145052117128) (lf 6485350165793800) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 33870385) (lf 9020278805920810) (lf 33870385) (lf 33870385))) (node (node (lf 14588969297028) (lf 7895887229528080) (lf 14588969297028) (lf 14588969297028)) (node (lf 15717393941) (lf 28501911606) (lf 15717393941) (lf 15717393941)) (node (lf 109267) (lf 8314938333350926) (lf 109267) (lf 109267)) (node (lf 206083) (lf 15966836652082) (lf 206083) (lf 206083))) (node (node (lf 25461273) (lf 14176633788440) (lf 25461273) (lf 25461273)) (node (lf 24878338713) (lf 14522662278152) (lf 24878338713) (lf 24878338713)) (node (lf 108187) (lf 11429460593700) (lf 108187) (lf 108187)) (node (lf 207167) (lf 16799526607932) (lf 207167) (lf 207167)))) (node (node (node (lf 4758336132710927364) (lf 15419375140888) (lf 4758336132710927364) (lf 4758336132710927364)) (node (lf 6486041818646664) (lf 14178781259816) (lf 6486041818646664) (lf 6486041818646664)) (node (lf 104131) (lf 17622164897848) (lf 104131) (lf 104131)) (node (lf 16042568028328) (lf 12254362756134) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 27824823943) (lf 10877024615440) (lf 27824823943) (lf 27824823943)) (node (lf 6697148857535630) (lf 15417615608884) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 106063) (lf 12112897269768) (lf 106063) (lf 106063)) (node (lf 16271067701) (lf 12255704933424) (lf 16271067701) (lf 16271067701))) (node (node (lf 6564361) (lf 21246262296) (lf 6564361) (lf 6564361)) (node (lf 8470687271) (lf 7895892866672698) (lf 8470687271) (lf 8470687271)) (node (lf 48729) (lf 16236883769358) (lf 48729) (lf 48729)) (node (lf 206095) (lf 13081412925496) (lf 206095) (lf 206095))) (node (node (lf 30645766788) (lf 11566098436126) (lf 30645766788) (lf 30645766788)) (node (lf 25684694683) (lf 16385203297294) (lf 25684694683) (lf 25684694683)) (node (lf 34553049809) (lf 9018903611069476) (lf 34553049809) (lf 34553049809)) (node (lf 211277) (lf 9023168513626180) (lf 211277) (lf 211277))))) (node (node (node (node (lf 99975) (lf 211297) (lf 99975) (lf 99975)) (node (lf 15829951401606) (lf 14589757515806) (lf 15829951401606) (lf 15829951401606)) (node (lf 8471211551) (lf 14522670142502) (lf 8471211551) (lf 8471211551)) (node (lf 117349) (lf 12666411184164) (lf 117349) (lf 117349))) (node (node (lf 5921439234722948) (lf 51179572) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 28604971) (lf 7472853348814888) (lf 28604971) (lf 28604971)) (node (lf 60657287) (lf 17623379935336) (lf 60657287) (lf 60657287)) (node (lf 29152847) (lf 6697148158074922) (lf 29152847) (lf 29152847))) (node (node (lf 46473871) (lf 19347302416) (lf 46473871) (lf 46473871)) (node (lf 25950510737) (lf 31496244) (lf 25950510737) (lf 25950510737)) (node (lf 8389164117101710) (lf 16785836374024) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 6777925770114281528) (lf 16791205083184) (lf 6777925770114281528) (lf 6777925770114281528))) (node (node (lf 79499) (lf 14588952209432) (lf 79499) (lf 79499)) (node (lf 6697699689188502) (lf 50393152) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 8670640303869078) (lf 6485626654315540) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 207141) (lf 8601229312710712) (lf 207141) (lf 207141)))) (node (node (node (lf 76421) (lf 211313) (lf 76421) (lf 76421)) (node (lf 7661177353) (lf 12803060560926) (lf 7661177353) (lf 7661177353)) (node (lf 13219823971502) (lf 16240641877546) (lf 13219823971502) (lf 13219823971502)) (node (lf 62245541) (lf 7331428127767588) (lf 62245541) (lf 62245541))) (node (node (lf 74379) (lf 30115938380) (lf 74379) (lf 74379)) (node (lf 14910510631) (lf 23373834286) (lf 14910510631) (lf 14910510631)) (node (lf 31327621831) (lf 6485212726839304) (lf 31327621831) (lf 31327621831)) (node (lf 29151825) (lf 9019866489057322) (lf 29151825) (lf 29151825))) (node (node (lf 76309) (lf 25807585296) (lf 76309) (lf 76309)) (node (lf 32528492178) (lf 13218587115574) (lf 32528492178) (lf 32528492178)) (node (lf 21271057) (lf 9023160460562440) (lf 21271057) (lf 21271057)) (node (lf 131713) (lf 9023165829271600) (lf 131713) (lf 131713))) (node (node (lf 15281266963606) (lf 25004373016) (lf 15281266963606) (lf 15281266963606)) (node (lf 16255314473) (lf 30096277580) (lf 16255314473) (lf 16255314473)) (node (lf 59093657) (lf 13488899520532) (lf 59093657) (lf 59093657)) (node (lf 205107) (lf 15970863194172) (lf 205107) (lf 205107)))) (node (node (node (lf 43851399) (lf 219513) (lf 43851399) (lf 43851399)) (node (lf 31321313959) (lf 15414400696350) (lf 31321313959) (lf 31321313959)) (node (lf 25954185905) (lf 16246162642992) (lf 25954185905) (lf 25954185905)) (node (lf 64868007) (lf 8390120394250276) (lf 64868007) (lf 64868007))) (node (node (lf 23526186635) (lf 6765864145661968) (lf 23526186635) (lf 23526186635)) (node (lf 32128197295) (lf 26889195566) (lf 32128197295) (lf 32128197295)) (node (lf 8177645701662856) (lf 8314937528044552) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 12956659814015024) (lf 9020691122784298) (lf 12956659814015024) (lf 12956659814015024))) (node (node (lf 14433815) (lf 30102568976) (lf 14433815) (lf 14433815)) (node (lf 7664323093) (lf 7050093540704314) (lf 7664323093) (lf 7664323093)) (node (lf 109141) (lf 12113702576142) (lf 109141) (lf 109141)) (node (lf 220075) (lf 17616110385202) (lf 220075) (lf 220075))) (node (node (lf 19804110991376) (lf 39884824) (lf 19804110991376) (lf 19804110991376)) (node (lf 25818393752) (lf 14311926571016) (lf 25818393752) (lf 25818393752)) (node (lf 17209720673434) (lf 8385310030842916) (lf 17209720673434) (lf 17209720673434)) (node (lf 217409) (lf 8177093504442430) (lf 217409) (lf 217409)))) (node (node (node (lf 4758337233298133508) (lf 13425303909406) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 8175442375036040) (lf 44066856) (lf 8175442375036040) (lf 8175442375036040)) (node (lf 5840189336398889988) (lf 28374507580) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 120427) (lf 8316178505166886) (lf 120427) (lf 120427))) (node (node (lf 7258857692533894) (lf 10877036149776) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 8386960926002318) (lf 14181197182004) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 6020121941324106766) (lf 8315624722817032) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 13096848483985460) (lf 8597242509288496) (lf 13096848483985460) (lf 13096848483985460))) (node (node (lf 5047131659050690568) (lf 11565293129752) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 5588619561984091174) (lf 30113579066) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 36375) (lf 8177087061991438) (lf 36375) (lf 36375)) (node (lf 206101) (lf 16242520913976) (lf 206101) (lf 206101))) (node (node (lf 5298136284355380230) (lf 11566109970462) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 17205419664554) (lf 15347303339044) (lf 17205419664554) (lf 17205419664554)) (node (lf 17622443339984) (lf 6697147352768548) (lf 17622443339984) (lf 17622443339984)) (node (lf 210255) (lf 8600957656027216) (lf 210255) (lf 210255))))) (node (node (node (node (lf 13351210519684) (lf 218465) (lf 13351210519684) (lf 13351210519684)) (node (lf 7661178405) (lf 6556821374921758) (lf 7661178405) (lf 7661178405)) (node (lf 11193036840655902) (lf 14523476500522) (lf 11193036840655902) (lf 11193036840655902)) (node (lf 27576869) (lf 8316178236731428) (lf 27576869) (lf 27576869))) (node (node (lf 7048439728771718) (lf 26221277242) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 28604965) (lf 44079144) (lf 28604965) (lf 28604965)) (node (lf 9816541705) (lf 5991119685426184) (lf 9816541705) (lf 9816541705)) (node (lf 32139746991) (lf 8315629286219818) (lf 32139746991) (lf 32139746991))) (node (node (lf 28097979023) (lf 37775376) (lf 28097979023) (lf 28097979023)) (node (lf 25816292496) (lf 54041652) (lf 25816292496) (lf 25816292496)) (node (lf 21274189) (lf 8386955540200456) (lf 21274189) (lf 21274189)) (node (lf 128747) (lf 8316592164207664) (lf 128747) (lf 128747))) (node (node (lf 49102491) (lf 6556820569615384) (lf 49102491) (lf 49102491)) (node (lf 8668436978551958) (lf 52467784) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 31765077) (lf 12114507882516) (lf 31765077) (lf 31765077)) (node (lf 202023) (lf 14319173532732) (lf 202023) (lf 202023)))) (node (node (node (lf 51718789) (lf 218023) (lf 51718789) (lf 51718789)) (node (lf 14107828777) (lf 13215377424414) (lf 14107828777) (lf 14107828777)) (node (lf 13150432353438) (lf 16385210637354) (lf 13150432353438) (lf 13150432353438)) (node (lf 8601235784829092) (lf 9020278000614436) (lf 8601235784829092) (lf 8601235784829092))) (node (node (lf 6316368399) (lf 54101582) (lf 6316368399) (lf 6316368399)) (node (lf 8468057615) (lf 45639726) (lf 8468057615) (lf 8468057615)) (node (lf 28104297097) (lf 7329637663262728) (lf 28104297097) (lf 28104297097)) (node (lf 29139505) (lf 15965762910250) (lf 29139505) (lf 29139505))) (node (node (lf 9716662359303172) (lf 13763254194192) (lf 9716662359303172) (lf 9716662359303172)) (node (lf 7664330277) (lf 13768342933558) (lf 7664330277) (lf 7664330277)) (node (lf 30253883025) (lf 6485213532145678) (lf 30253883025) (lf 30253883025)) (node (lf 33866305) (lf 12668290232370) (lf 33866305) (lf 33866305))) (node (node (lf 8139281) (lf 7894513913724952) (lf 8139281) (lf 8139281)) (node (lf 16255308313) (lf 30118821966) (lf 16255308313) (lf 16255308313)) (node (lf 47691) (lf 16375128553492) (lf 47691) (lf 47691)) (node (lf 219447) (lf 17620136927292) (lf 219447) (lf 219447)))) (node (node (node (lf 6977933276680327) (lf 213919) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 31319216805) (lf 6767379195386920) (lf 31319216805) (lf 31319216805)) (node (lf 25953923248) (lf 17616110396978) (lf 25953923248) (lf 25953923248)) (node (lf 31773225) (lf 6204154091426854) (lf 31773225) (lf 31773225))) (node (node (lf 27821153927) (lf 7891764060893200) (lf 27821153927) (lf 27821153927)) (node (lf 32123999911) (lf 28499814446) (lf 32123999911) (lf 32123999911)) (node (lf 54367883) (lf 6696731277808648) (lf 54367883) (lf 54367883)) (node (lf 30729779) (lf 8599303288299562) (lf 30729779) (lf 30729779))) (node (node (lf 48050839) (lf 10878092065816) (lf 48050839) (lf 48050839)) (node (lf 15719492133) (lf 7472855764734010) (lf 15719492133) (lf 15719492133)) (node (lf 6128983214411523092) (lf 8597237945885710) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 201993) (lf 8387373494208562) (lf 201993) (lf 201993))) (node (node (lf 26147) (lf 14588961663000) (lf 26147) (lf 26147)) (node (lf 95803) (lf 15972884860936) (lf 95803) (lf 95803)) (node (lf 49759) (lf 11704338502692) (lf 49759) (lf 49759)) (node (lf 200005) (lf 8600955240108094) (lf 200005) (lf 200005)))) (node (node (node (lf 22722974343) (lf 26213937182) (lf 22722974343) (lf 22722974343)) (node (lf 25144678027) (lf 7049678807921704) (lf 25144678027) (lf 25144678027)) (node (lf 15696547384002) (lf 31730751548) (lf 15696547384002) (lf 15696547384002)) (node (lf 65919723) (lf 15965226039334) (lf 65919723) (lf 65919723))) (node (node (lf 7259959083209862) (lf 7048438636105744) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 25135) (lf 25789759540) (lf 25135) (lf 25135)) (node (lf 32132931275) (lf 8597237140579336) (lf 32132931275) (lf 32132931275)) (node (lf 31780467) (lf 6908804953305136) (lf 31780467) (lf 31780467))) (node (node (lf 24870464137) (lf 11977603701784) (lf 24870464137) (lf 24870464137)) (node (lf 24878343847) (lf 26893914176) (lf 24878343847) (lf 24878343847)) (node (lf 111303) (lf 5992633124538388) (lf 111303) (lf 111303)) (node (lf 218393) (lf 7331430812122168) (lf 218393) (lf 218393))) (node (node (lf 5299825684776764422) (lf 6556271619103774) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 8740173365) (lf 15348377084964) (lf 8740173365) (lf 8740173365)) (node (lf 6381115388755739682) (lf 8315628480913444) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 221519) (lf 9023445002147920) (lf 221519) (lf 221519)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x39087f5869c6e214f997d867c06e8688176053a19d868c22e867d94e222a19b0d68839260cc5a260616f1b8997e85b9a5a14f9a1d85ec22e18f616f858a16e0cca179865cdc619b616f85ba193373866d3f2d02a3f2618f165850d862e0e63c7618722b849e1678635860cc0a85fcc1e349617b5ec97ba2eb834e340a01a85dcc0a34949831348dfa1ee8b662608ad185cc162145616f09a82660d361631b8997e858a16b671a1671499a1d858da1e1b8997e14f9a5a857c1561e2615b32380920ff6157248803d854c8d22ac88ed2b2c02a19d490f31986e265f80420168052691995a2358aca243614f1b8997e679d9e614c9a1d260c9822cb8c9e338614b2d88b2d851c436336614302e842d81bc07e81b4347371a0190d0c3460d0803d84fd09213b613b430909984dce421fe613333d9a5d84bcc1e3524e8b3a28011424cc621e14f033258d490d9c36607a46e31b899e61e18c6e696853a6874eb315083b61b783f20fb8c8e0249a5e172994d3a8cd162eb48f32348c4a2ac88f137aceb23c0428337a82823a8909184acc620f7612731b83dd848cca2336611f235890d846c0ba2cb61173258cdd844c0ae10a4d4f0588d4d843cc760f56103055851183fc26683b60e742d8f353a5ce963cf4f1741a8f15832c07a5edcc760f857af1768d494fbccfe3408bad423ccfa35250873738e65419c8de2eb505b01ca10937bcc7637183e2007866d1b8e0e6681a10265686e21ad8ded3d5d0ba3d546e31b890171238e993f1c48e1638fc60f68c02301a0fd3f1c016006842a3a9cc121434e9b01c83d13a3c5663a399c53a4c3321fc4e8f150858215fa0c91b8c6e237bda6233bcc761e1c0720f846e366987861b89a56252c4be80a46e38399a061168c8a3858c36840995a3a48cca24d905a37b90863a38f368399a063858c36840995a1168c8a3a48cca24d905a37b908e3a68fc61b986e25ed97ae34e9a462348056252893a23c8af24058ea63fc8cee3489a5934ec8d60208c7a2414cef4198c8a5ed8c6e3498cee33e8d0669799c64fba0ba34e89b627b505b2ab8ab26918eef235808231e89093a4e0e66818e1630da10265690563a4908a37b8ab2843478b34185111e1d9a6840995a8399a061e1843612f9a5630d8e163228eee2ab8ab269188d60208c7a2428936332905a3a68f8e1e24eef3bb99a5843da463e2c08281a4eef840878612f9a568399a063858c3610d878a3e28e924228ded1e2c78a6814787840995a8399a068389a463128ab280a9a56385878637b4ea33a88eed1e1c45a32283b6421908a3a38e923cd8f8a0fc8786150888218d602b31883d53d4d0b63d4478b80a8789840c07a8409a5a842cc6e0f861073ce90ba3d9610384099c614b9a1d840c07a0f88c62695a022055850e1668d5a69760ff10a802614360fb2c1873d83dcb7226a60f32d88ad53f0d0963f060ef3718671839c07283960eb1648505839c4b60f460e30208c7a0f660df1f78bad3c9d0963c960db346816a14460d731d8dc619c801e0f860d30998671833ce964128bfd832d94e6978162831cd1214360c3199866a0078c0a0f860bf2d78be182ec3ba024856a0fd4f074308f0582dcc9681041fb3258cd507dc1f600981f982ccdc637e60af1be87ad66fd97e68786ba656527749d8a6e29699bd49de0ae66f8a3e49d60af2998a525cc60ab0ca833219c5a3f2968cba7f959d348e9336033961d66fd2862919271654c08e32283f5651c4ee1378c6233553db2be8af60cb8fdb05a8bad3abceae3f6995215c99d13f6c58a15d993d3abd9be651857a68f4eab42890a63ea4ceb33a93da32f94892bbd0aa42b8eaa3ab8fda3bf89622bb82ed829d0aa828d07e3f6609f2f28b6a2a08be1826d2ca32e92d9825d422824ccba50d5a4f06da0894fbd3ee15b9a5e2509a4d4fbd9c625099c133accc232e93ed339ccea3008ce5823c45210e9981822c3260da604f2f3a04d821c3b60ec83ba6e44983260896a2cb60831f68676307851581fcd16143607b81e8da23659f2181ede063619e0981de06635160731fe8e473928e4630a49af0ce803d268c9ae2bf89a181bc8d62b28c72243606b31e83e1819cd0e3428bad818c32a0cb803d817cb720c6605b40ca05742f9005273c9b6273605326f8a2d3feceae3fe604f2468a29812c91a2f28a7628860473908e65354d996676845a67a4d4f34485151fbcd523048d4d0c7c50614383323458d1a2eb430b0c78b060c247eb1fb8baa1fa60433168cd580fcc123008d2580ec33e0db603719286f180cc12a269602f2348a6a29888e95c9d12e30a56772d6876238955e335b8d627e04b7b2de95e252b838a4aa55e30e483a247b4b7b51f97260e392692b7cade51f97260e193812b7e02e52b83824f147672a58ade2de8abd1d5c3260db47471d1875659d874e58347474e093521d193351d5c7661d595e180bc39e0e492d980ad95a0b89a05809c1520568bad808cc06807c07a0f8601b099866d) (ReplayFast.packedGroup 6 0x5c816e89dc03e69582b20c34be72f28b6a2f962730c982ce219837b2f483791d5cbd21d5626f2f49a4e05b822a00f82c2822626b2468a7a26a6267018813a00a829d218c1c20cf88620dccbd20dc6263017812d880ca9e37da201897cbd20c99a4e896c34e895c29a0a3a25305b803d893cb2a0c4624b2f3891a2cb61071ad86c670b50072f4a1053fad0423fa41b7401895906ac1aa06d803d891c9a22678c5a3278cd9890cb2626a4eab3aa88a988fce3e38e8c2988ecbaa3994fd74298fd53dad0963da62371d7a20b3808e2d2aeca962ae4acf2f4a20923dcace23d8d2588ccbca2f9622f2399fdd88ac916258622736d90a242990753a7c8e62564013004902a3a762231219991887c30a886c30e0af87a9885cb260c362138288ef9881e20642a620f2f2a20b2db8be566cda6a662844666c4fef4308fed881cdb241ed07e41e620323d8acd80ecbd280e4d537358486354473387d8e251cbc72e2ca873187fc2960af8b660c4485f2f4885d87ec12281761f7815909d87cc10a03c803d87bcde238961eb2f483260da9a4e06a823a695830d83cca9e83c61e72dc8311878c05e05d4f774308f75877c8e67a561db053803d875ccfa34961d3389a13b84e8f75404d0c24048af13edcc663494fb33ed8fb13fdd07e3fd61cf053817580dce021d4a035872ce822f961c72d48cba38b5a5f3919a5d870c84222f61bf0c9a13186dcb4629a8bd9697c85a1fc87f61989a5d86be02600f61a703ca1a305b9a55867c1ce00f619b2ea8e5d85ac6be70a61673908e5d858c57a78a4ad72a78ad5851ca9e2b3503f410903d850ccfa19541432488b2d04fc13e0058141337cc5633761332f488520b3836d693c2ca69361070ce81aa0da4f833ed8f81831cd0614360bf06a817200f5a630a5834d697c50230a5a570a4828a00f5a0724689a91b3c64a1b359f7259900740190be3f4485f21782ce80e59e70ad83113c3d0423c359a740f904242b595b2f2a0bd412cb622b44f970558f6f16fa0c53d9c0e23cdcf3642d8eb53d7ccb232b8b2d3cfcd123524eff32ca1412fec7aa1c68b2e32c995909acc1e09a86712fdc0a210a40431b8997e01099e5243d0423bf46eb328865b3158cd9195cc56349404385a9a3601099f63e5804267d890e6988dbe1b8997e313869a15083b22fd99c619599a616985a23cf9a5e653814a13e8f5a4258f6a412865a0038bfe14a8c866968f8669546572fd99c601099f62439a6236f86e265f869a85a9a3615083b21ba86563db906a3d08f5e2fe994e16c9a5e33d8c8e8674bfb052809286b84f92fdc04267d890e6988dbe1b8997e1a6a16a68d85420ec8596163859a65399a669786ea0248c8e195a1060ff490f1b8997e2fd890e30b8c46696a1b22fe4bf72fd9a5e1668bfb85999c52fdc04267da16a68d8f9615086e265f83b23cf99a62fd804267da16a68d86ea33d99c6165994e02483fe3ce90ba3d98bfa85886553cfc58e169a132671490f85a9a3601099f62438c823cf86ea1b599a668185a61279a5e321a19a6954f3f320a16a68d854201099f61b8997e0eca1a2697859a16985b267199a665387d232280920529a5613e8c5a3d690963cfa1460fb61a33208c8e32199a669584a6866cc5a336490f243a1a53e5c7c2687490f243a16a68d854201099f61b8997e0ec9a1e1f0868a14999c6165858e65399a602486ea0ff8f363cf90b64258f1e3e583ce868a19a10d8645867c3fe00284f985ada1e85aa19e671616b1b8997e16499e5858c68a687508f32a908d010c6e265f804267960eb328a1b5059c1662eb5a4716497b33418509010c04285847db055a0e9010c0421b8997e1f6a169010c6e265f80421509a1e14f852669699c63accd06260c156143404385887be68d898268186e265f9a1e14f852669699c63418156143858e3ac80426698f3e1b790963e5a1a1010c98268186e265f83b20559a1e05d86a214f804201d9a5a6918d06314850e1638eb26698f3610f97b1866c88286661bb3028cd92b2cd12142472337287222b2842d86dc0ae10c4f873158ca21298cd90fcc3b23e18f8e42d906a3cd8f2a0fc83ee2fc80020f3618f009842985bc156141615b1688ca2129a111853c1ea02a8b2d66fc266199595b02e84293acc6e265f858e16499a668d843e3ac57bb058a18d260e14e26088ba687a1621b8997e14f852669699c634187e63498e8f3198e5d260da1e85b86fe66986fa68da16219887061c086d285386e265f83b2856995a66f805285999c6260853e3a39a5a0558d06143859a1659a5e6538c8e349809231583fe6958f3611197b342d8f1e0f349831b8997e5ec97ba3138c3e26061671b8a16665f4983695898269861b33418d25856da1e1b8997e8568526671619f1b8852665f615b85b86fe66986fa68d8e8e8699a1e85886d21efa14e1b8997e0ec8d0601b815686781761438f9608b859a425994e6978f3e85661a78699a5986bcbf60ff61a78699a1d86ac332)) (q (ReplayFast.packedGroup 6 0x4cda3d70e194358f4e3be5956367316a3658f3c38e0e191c58f2c38e0e191a55b5c06e5b5616b1469c697b6c52614c9d4972edcba7b6a16a7ab5edb1a4869a71a5cbb72e9eda7e963c735e9ea58f0d69e19296e5779d23e0e693395b5c7961e888ae0a7802a00c803a5b58e3a38f982a21f88b28f0a10a80f8c2a3008c5677963c339a8dfa3008c763169de710c84e689b81755b5c7a20a7832a22c879660a8aaa5b5a2ad491d34e514837e491525751a93660df92556aec64a6ae91ea46f929e0a98bba2afa0363e0900d6aeca666ae821277963bf39c96518eed23650c837e4cc63af62d8e0252ba3ab4cb838650b58b74c6838650556d72f4887d5afce02493566364293c252bcbb21cc546762e8e264268f7651987322ee9771519d3ba5a682aa80d52530df94a1479c39a0e392d229c90a546ed252479838646e946646d51e747991de519ca624295253491928a4a78e028eb49b352b98b5243ce62347832a2aa803224396e24da8b4249496ea2f2a08a2fa8bae2da8a3226c96d65b08bba27252530e1839a51ba3be496490f3978dd20ca8aaa00ca3ba8ea96624d88b5a59d90ae243a2c65af96de0e1839a51992528efcbd20da8bae07189c15afc32a2aa80322f2a08a2fa8bae2da89c25af8a7e03392518eece0259a63ab2cf87322ee96d960ac7a20cc806e0a78032099a3aa22c884660a63b72cfa3b3378a3af2ee87318eac7a201b829e09983328e9ce421fc63a332e81b58e7c8e62ae534b380990a0df924d490d34a0df9241529d3be5e18386529639b4d283865136397380969d8e4c386516638f38999a76698bbd642ce024d558bb38096a552bd4ae4b6838e4f154af0e6837e52b58b747091ee0e192a9372cdca806582b39087fa8318e615ffd7fe642980a1a698b55ffd82a62e86be5ff582b1a4868a60a5edb1a29ed98e2c37e52963870db82c28e0c06e0a7637f2ea834d8dec12a1e782be81748fb23e829a412637700681318dcc84e230636f2ce89c98dac16200f63673158e693c2cf0a27d6363028a2618d7c66e8d6c032007817524ec93a38a63572bf8a1d8d4c8e67d5634f3338cd230a634b10184dd8d1cc6637e634318988c18cfc77e32f8e318cec5021fd4fc33f088e98cdcca2005842d3cccfce3cc633331a89058cbce021d48e298cac33a074836924cc9322cb63272ad8fe62764e1f2ada1f638763233b890ad8c7c752389631b2c889a98c5c91a28763130af83198c3c0fe0ae830d8c2ccbe1db8e318c1c1220c2630301d89018bfc91641a62fb2ec8b3629588e68a362f706f803d8bcc1ce076803d88dccc688d62ef818834d8bac11e0c250070ad90066939a558b9c11e0c662e331ea11d8b7c2b681462db2ca83198b5c2ba89d62d32468a8d87ac2b687a62cf2388dd285162cb3058df967dc8e62ee99f62ae47331cc8abd8b1c2aa1d382ed8b0c07624162bf373a0198aec1de81462b72da8be18acc2ce8144ff70cc8e428ab4f0b3fd8f09050c0aa05062af3988e5e2eb8c663408d258aacb4e09c90a58a9c4fe1fd62a38098175258caf282889618a7c06204c629b01781760098131882c76288262972468a218a4cb2628842c70b482c5816e05a2ad49cb2398aba2728fe73f99009429cbb237890a5823c16e05ca08d8a3caba815a28b40c8bbd841da4e84141b72ee88e606d8ab98a1cffa420628305c8905841c17208c816e823e052654c2c200f50c32c1a05142fcc7224150bb87d8ab542dc3320d350a72efa05a2af4bff8158ab9004c0122ff50a3317890541fd07e387509732e89653b9ce8a3b9508b344851141fcaea256506b26d89e9418c4021cb504f2468999411c06201a8ad1029c0a62cb42c70b1803d410c9ca27a8fee3f748f72a788f52bbcb562bb502b1b0a1052f6c44e823465f11799510fbc3b60fb43bf0ef865d0fdc3b60fd43ff0ed83fd13ec3ba13e48eb23488e923bc8d223b4ac32a58ac127bcbc227b4abf2a58abd2adca962ad4bbf2ef8bd90d7cbc60d749f72f089f527acbc227a49f32f089f10f3c3b20f34ee34108ee13afd0963af501b42e9019409d0ba4224fbf42e8fbd3c8d0ba3c84fe741f8fe53d3d07e3d3502342990a13f8d0be3f84f7342f8f712e1d0c22e1425f430825d3e4d0c23e44fa33e890613f3cfa23f34f1b40a8f193b7d02a3b74ec740a8ec53e6d06a3e64f8f41a8f8d3bad06a3ba4e8b42d8e893b3d0b63b34bff4138bfd406d0462ff4b874098b852bcd01a2bc501f4088af13b8d01e2bc425f3b8825d0fec3b60fe61b72efa1b589fc326872c2b60db56773809675412ca9e412608b2f2a1c91c8ccae1c848f301588f1693cbd269360532f4a08965fcbce81448ff23588fd242c8d62424beb2f28be92f8cbca2f84adb2a78ad92b4ca9e2b449c323789c1240c8d624049072358905288cbce2884bef2f28bed24cc8da24c4a272f38a25287cbce2874a2b2f38a2928bcbce28b46e31b8997d0ddcbd20dd436b2f483690dbcbd20db627b) (ReplayFast.packedGroup 6 0x20387a21e5982a66f826e1d086ee102a08a2fa8b322da87661bc8aea28c96aa59596f25e397825d6864a5dd8bba26d81b6272893a3629df124ecbba26d81b636089c91bcd6aa49294b659596f25e397825d68bc61928a96245893a1bc47672fa826e3bd87664f093562a5933a4e692de4ed8de232e8bc60ab8916494493b3e0901d1d9c26e2fa8ef628c99be1d9969e0aa964a5b9974e8f094aa5dea0362f189163df8ffa3b88b8262f988a35e89e91d9c26e2fa8ef628c92a20aa8f7a1d98de258f8cba24581b658c47670aa8766815909e32e8e291d9ca961d98ac24d282ee3bc8dea40490b224e534b24f89524944f7b58896c6378a0363dea05646e973d4a8ca9657996865a5945a378891632e8bc20a99253404909a38a4ef728c8aea380a3965a18cba06d9691102c6ee5b5885622b88b220387a260a826e1e587423bd840a8e68e724948e028e5990a5a58a4a8aa5253494928f4f0838652a52532d28de24a3524b0ab82aa4b6440b5e4826e1028dd25a9924749094b25e296ee0aba0363dea05646e9771490cb3e2d693b946ecbba2af4b77262896e2cb440b62e99be09b8e6a397806e243829e00c803a09896a62dda03e88f8c6a05da1de049840a1394b7738f8e3a2e38b9a8d9a34e88f8b761b3cc9e3268b2d102ce6a34787420f984ae102a23e31aa1de2688a321b393b24ee93a63788b3e46e46cf0aa86f63de8f725e296ee37886cd46ec9b64904ef759487a25b588562d0d33a284c38650e491335185e51bbd6d622c87a201b829e00a890e1bb8b422848e5e2e887421e587a209b982a21599be22c84da22b91ba3bd965262d9de609181262408a16244a3aa29a96213bddcba8f892460498ef5491c9b2378925146ee3da72ea3e246e8126491924a1929255492deca3679ded285ca1628851bb72ea3e23bdd6a6240a1dd284c7a222c806e0a7802a1bb8b425b5885609b87961d08dd2284a3d92d0e08a2fa8b6a0918131284cdd21bb84da03087a201b829e0ca8aaa2f396d621588b21e5982a66f826e1d08a12091812681ba2ae2fa8e562d091ba492a3ea4d28ef64a8534b3dca0561b396e22ec8abd1b3c8061b352a38b193cd492d76e5a951bb2d091ba492990a4a393925dc8cba496528f39c94ad492cb424928cba496977239c8a6a8aa525b29699f5492cb425d58e7252ba2aa3808a6259f51bb8e591ba492974a0e19485492ccba38a8aee2968a6a5d951bb4e8938e370cd2268f4b432d08dc22d28b5a2d493912d0cb362d08b3a4e44dc34ef8b4e5e14a171768a1d284c7a227ec06e242c29e00c81751bbc7a222c806e0a7832a24382622aa8bce5b5885622b879609b86ee07285ce1398cb68d9890a3978bae37e8a022858dc22fa944e2cb490b1e888b201b829e24388ae5b586ee17384e68d98cb607285da0988aaa00e8bce215879660a99be09b8ba238e8e3e88f8dfa8d38926326890a2878b2e28c8b3227e943a4ce837e48f49fb72e89fa4a891ba4da8a1249651bb46e8a124d493aa4e5864a23999f60879de146ed28e492927e239864a7af8d7a7784a130df9496284948927ed1ba27e8de24a994aa0df93c146ed6da5b996c6497936e284c0ce67d49fb27e864a516924e0df935527eddee35e9ed5243e10a3988e6a38e8c7637e46ef1e8806e0a782625b5885622b88b21e5982a66f826e1d086ee2fa825228484e61748a262e889ba3978dd28cb934a27e890e46e8b4a2cf925146ec8b23978dd2203874246e946527ec742203a32e22ba3e25a992524958b3e6ae89f94d2c8ae09489b1284c8ae1bb82521e888b22fa806e0a7832a2aa803a2f396d6215879660a826e32d84ae8d9934a3978e622eb8dfa857a11e30585e63358a12267944f2cc89b21d088b23978dd28cb944e27e632f8eba3b9513c8b23978dd246e96a6494a32e479cbba87d8abd46ec8b23978dd21d08e7247991b927ec7425dc8e7227e8e0252b97694d2cba288f8d4228946ef1e8806e0a7832a2aa803a2f396d622b88b21bb8d4227f85d22eb84e68d9a23d1bbc7a201b829e1bb8a2e2e8832a2f38aaa22ca2ad4a8d3be8e292a1494d3ba494929d490cbba2758fe62af49fb1d0924227e94564d4837e49249fb4d289f9490d242513534b4d2945927ec7322ee96911bbca321e8806e0a7832a2aa803a2f396d621588ae22c879660a99be09b8afe244892624689fa88c8bae88fa36613983e61bb8e5631aa3aa8e89cba8f896a58e8d8b68e863ab877a3a28f4a3aa588a2fa58c63a35869642593933258a8b568e861df72ea3e28f7976f5ba97865d4976e192880687763e339ca39b52d83864f346ef22b88b2203874239a8dd28f6a3e28f98b4a8e686ee39c90a51bbcb4a39c8e02389909a3dda3c21bb639b2d28e72429a3998f9e3e68fad4560e193518f9d6f219288067ab9dde3679e9d8f8e3e65baa3e25a863e78f796a58f8c8061929c1277785367a863df5bb97561928cba2019e9d8f6d6528ebe3d28f68b4a8eb63db))) (q (q (ReplayFast.packedGroup 6 0x1109ce98cbd07a40e632731a8c7239a617f32e94d5665d99611a8452120995d665e17e11d8446665617f85f9965738dce275f9c5a1469e21738dce214785326f35ce36fe852674e59fb3448981666d9fa11d844666659fb738844267e632301881396eddc161f19bb58b2c22e0928a21867cb4a86762c7772852672a62bf11184526fa5bef74b9bee1499e15765dd968af9c7614e9c4d8afc53214d9f45765dbee78f853e785517b45e8a6a298915545ed15e2919179495d2561f487c275f52577d087ca76551ab49591aa0e6838647562ab8d98cd989bc40a1ec626b1d987b1896c82e20a93f5894dbda72c85227014acb1668ac9669d9a638b620b04480fe00f617f1179b9582fc4ba0f450b350d90b2515609359396ea19296a177cddf270a85367b4567759da09277a851a7076093148852a6f856777559d2214d9bb54a8cc6e0f5523b2d7a231449cc9a383511f29c8a6246d47671e8933a1d9a0be8f449cf2c1a1451d9e0be594a17e102879644788d61d9941689792a11d9e17e48e943682f96522d3911e102839a474967640d90228828cb640c8fe223894262eda0925089126049a26a50a8766273609382f965248ea17e50d8b4e59d9036408a092882567785fa0be894965148ec40a44788d682f96520e6a25e48f511f82f96520e6911e48f52232ed8bbd44bce02579511f1e5840a85f911e48ea1463748ad20a6a0be5948b4e44b967642b903e488a253509a1df2ed8a622ef512f44b943669396dd48ee17e102a1de44b94368979239877c796102a17e447923e1028b6282f96522d3a17e44992228779036408a09688261df5098bb62958bbd488da4e05c91325b7511f44794168979221449cb62508912689741df07781d200f61db01e80822b4619f39c8a628e3617f82f96521e883864ce60bf1029ed72d7a0897b2d36a1d583260a682ca87683717afd0228715de74da94a61d583260dc829a0b2a19d778c9be00f5b2b34089c16aecb6226a59533048cd5642c06e01d8ad162fc06e4e441ab4da81a962dd9b60b79b29622c7f68af87e95e1d05a31584e55b7e06289641ab06a89af4da83760dc82ca26b41af06b81ba00f54a71d5936a0c98b060b283722b4814e01d803d528c32e0ca810f04380f600f546f05381f1513c326693936a82f83714a8c39a48846ef094817289b440b1e886ee4ce86ee4a8840a59453a30df92354a3e37e3974ac3212833e1fc4a132c18b26269440b1bb840a4e48a111d9d42628e94291bbd44e2b0928e1bb839a1e5840a1e892a227287664e88e6e0e1939260a91f14e8cde22ec82722afa05642796760e193a1513cac24a38bb21bb8de21e892a2272840a1e58742622946e39b990a38990ae40f8bbe5138a624d753574db882e4d5546f62287662b0928e1bb87a24a889ca10287961d0939260a8e7246a944f513935546ad2c20e391a91d9d88a2b0928e1bb87a24a889ca10287961d087664d58e724db944f6428de2389909a3dd92424e492dd4eecc1e37e4767203838637882722ec8abe4008f764e882aa80d93921d953a34e494594a3cac210287a24e4928d243c07224346ef1bb87a210292a24e494a54dac3360b0836d1bbc40a42d86ed3dfc17289446ef2b092a210287a21e586ee1e8840a4e492a226c8796102834e0ca86662ea87a24d4936a4e492da20b864a18c81722019dde7a488b2398890e8579c121469d4d1bbcf7e4e486ed3dfd3920d3944e09c8f7e6d1838642cc64a51b4f7f0e1880651b4ac34a8840a1e887962b096a24f1978609c90b65ba864a0d3832a19993a12b0c40a4e492a21e58ac246087a24ee840a528837e4a790b65b790b20d3832e0ca8172199803e03d88066d182de67c4ac310290b63788f7e09c98b61e592a21e88ac162dc40a4e44f7f1e892a24f24f0f20b82ae49083223df8f0e0d7588b10290b560ac632232576f3b1905d5d2ca0e2a356e326d89f15b5c2ca65456ab07083715a6ca7e2fa56975de8d3656f567f21581c20dd56638c88e2d566cb6a2a08bed258cbc22458961522ccba58854870798371490c2ae49054670ca89c22eb544f0ca8665503ce822fa4f0b3c2835d4ecc32a0d353a32019b454e4c3260d352a31028e824a8534b2ee88e68c952a30d38baa494ce5e3988c66492e17e37e524732e8e31490c82e80d50b35b7864a5a6501f3988e6a38e8df93fec51a14d85327604b43149852a78942d709882d5242e3668b28cd5102c7a21028b422428e82232863227e4f835aa8f82566882e5034f8320d882a51c4b430c9a385242c06e1e88b4218c89093ded3ca52c837e4ab4ef700680320a74b431e88b423bce39a5e44e2b4da838651b4b431e8840a2328e6e60a826e1e58b4238a4ee337897892d0c79609b87a21d08b4a2d08ee23bca3925984ef32d28e0252b928d3b8cde24a34e2b2b08b835e28de25944ac35bb96a6594924620b94b1272cb4a49047675bb838651c46f307282511bbe3ea5a8440b5b5885622b88b2) (ReplayFast.packedGroup 6 0x2368c0e92490fe0f89d1e370a48e233829e8b299b245e90ee7df9ffe14f9c9d43bcc223098c1a3039ea5370dd1e309917e00e90fe19c8c0e00883e292490ea5eb90f666c917a43b901e37083260d29b6243959b323588da3068c0e2d899b143bc8be30380220f8917e92490ea306802e335901e440a1be4e4885610c84e28c890ed747cc0e00890fe0f8917e308a49243a88de2368c1a091824a08c88ce22f97ae7478a7a28b8cd635284f221390ed747c8d62378aa22a18b62412a1460d28e4e6098bad5ebc022309803a303829e37e918f8df8e6543fce822fa824a23350f72378c222368c1a8b28a1e28897ae22f50f376d9e521479f71370c8d63068c0e18c88b6090822e0928cda0dc89a243d90fe37090f145fc332390a492398917e308803618b88b614387f545fc3323088c2600e803622fa1c2211866e14387f943ac8d63098c0e8e290ea390a49246350eb235a38a3098c0e37e8c2230390ea8df91173498e65442d10a44586aa1af9c3d445deee7e586b2717510f2c08739442df2e72c86a27e551073068c0e33650ef00b8c1a10b8c0e00883e2309803a19c8c2200d85122f691064429d1e44350eb44c8c0e00883e2309803a19c901e5ff8c2200d8512306911645f862e70d884e215a49243b90ea747c64a59d517f2378c222368c1a3529c22747917e44081c628b5ed32d7a14569ac8d62368c1a3038b6a2a099b3266899e0498cd944fda6a66c845e11d9bad407d01e3a0913e4388386465513f4078e8239ba49244f57272f3916544fd13e465518f37e8e6545cdfe67938d667fa513f235a38a3098c1a3038dfa3998b8e390a37e445826e44f913245d8b4a29890a6463513f30380220f88c2600e86723088c1a5c9913e45c8d222019ea2717867e7bb513b3528a2d407d01e44e519312e83d9407c8d68e28c0e924901d445c302445513b3098c0e923a496390a49239aa0fe44e923a37e513b00b803a00d802290f90e20e1919244e916e91c8d227e69ed21f29dd5925ce62924cc223038d25923cc22303a37e3498e6191ecbaa398619f2b18b2d747cd364465a6b69a9d1e1109ca5665cbb68674bdb665a47a2f69ba611999a9922c8d62368b722694a5f2979349445caa2236879a0bd8e0e2cb511344e919244a91121db802200e803600ba43e20183c66ef9c2e70487d213d87b24459c4d921ce4239851672378aa2456c3323908bad455d15628e8a5645651574598a4245549f32df89f18e2cb668e264832378aa20c98bad91fc8d623681222dc899d8d4ca368d4647b66599ea6fe84427355ea730aa4724668c297a2c34a2eb50cf0e390cd445c84e4455c237089e8a710868a7bc5e8b19f867a7185c237089e8a1a89ea591dc5fe74f647339c919591bd17645888e6463643b26f8a218f8cb362ef63238c8824213858533258d0a30a584348f96120e294395fdc162344a3e15fbd7f6610985214c97ed610c51e90e57f762597f6149984190dc15683188468574ce33168ce162cc0160098175609e436609853214f98b1609d7f614e982591ac076919cc6a84751af0e391ad627d89e605646321d84021ce645f605a45b619852663c645791391f1914d25e20b924d913c39a4b7591b2f38bca2a3465f15e99190edc3b6197644b86283cd8d8c2428d86447028812d627d89e14c98f1910c39e4ad643f1448c2200f643b146980990dd902625853660264232f28e85634cc62132980301983d95e8c4b2908579b5e698025e8847663464333048d2590bc4d6191642b1778caa35164072648135630d8c2227a405630d89622998c1909c0a202685e5905e4165206423328987f028842d60eccaa1095837572983339c95c5607c0ae10857bf602989610e98355e6d79a121846e607579b5ef84725e657e701881355f7d7de60c97e611a983960cc45210e981d5f7d7f6629844660c57cb5328bce34d954515dc5765f2858a61f457715d85725f756f7862a4092d1cb465bd641f3138dbe379641b023a3fd905c82e5ae641332a8429903cbce2f4814e08aa3f1902c092161a3fd901c89a62364030ba80d98ffcc8e0fd63fb05381ed8fdc09232283f58fcc09a07b51a346893ea4ad839a47251a38fc83860e391a18fcd2f20df92058fbccaa8445a3b1a986ae719597765d847211b9a3965ddc7212199750b5c2f20b563eb05885ba14363e734197b98f8c5ca14363df038a3db3f38ec97a0de826d086ba7035e831a3868a6c256ab21596a970dc62e22f5b638f69b6270d86967a063db8f69b4e1ab9c198f6c67e1a09b158f0e3c21ab868270763c370f86967a1573329897318ebca3e29197355ccca4a29a97318eacb2625d830d4d2cb3a4d263a30b388520dd639b0a58b662b48ad631c817205b8906048a2d60c3639305585157c5c06a317898624156a37c59e023629f1154cccbe32e95314d3d34e4f1874e5a8534f1d487724d3638f166850d8e2c2962b463878e19c3a6e9845666063878e1843e11b99a98e1da0a)) (q (ReplayFast.packedGroup 6 0x22b862e092a5a67ed9fc235b9fc9050c8ca1c4870a05095327e39e6e1479dc9050ca9e2d880fa050a4d560ac79618c982a21f81ba10185e597ec68e1f295f14e8d3a24f2496b25aa59b0d48f796d4c4f21378ca2810496b05c834e2ea896a6d492f20f4a59a08ba5d222d8e61974cd22974659b4bc9f37348a3c16d4c17290ca5c284e8d262338cfa09292f27cd9f1e35b9f2525ac34e0ca8baa2e4816e05c863223388be370a13a3998df683b83e225a9b518f0de0a7bb853270f5b5359496ee5a98d228f0864a6d4496b1ce8ad2241812613c84de25a872a1c990f584ece5a970a59954bccbe54b46f784e86f585fccbe85f50a325e90a131ecc7a80765f71fd87fa210a01997cc2661fc65ef18988bd97ad20a0df92f97c6ca929719f19963cb022c187351cecb062c0a58e1ce64df4f092fa9379399979cbca0d2a0262eb8176978ca7e27065df026812d976d3c2239939953ece0253e65d77c89c3e11d9a0d974df060d69ac5973c4ee103840621f65b348d861e53952f396893321db92f14d3d34e96c93317cade0a7c88d727ca65c7296a5c5847cc7201da11d972cafa2eb65c72999279970cc6631a8ad996fde8646a65bb18592354e8c7724e865b71839e2596cc76257765af24889a996adf325ec9d6d8bdc15605d41b306ca2f50f7cc760f7657f0a683d2444965295f80265b7657f571850695f65a75bb883257165a31dc877e539656b83ca569967dd8e75285326f7659b83c89062b665972f3891a43d65933479349963c40e00f658b05885ed961c1e200f65832d28bb6378a05995fc80613d9d8d95ec39a47460fb2c0a0f9944e51277142630c982621d56577071a051098c3720538261886e37a88662d3269a2d2268631f380a31d95cc0a204d605b29588e68168bbd95bca2628b891a2a4656b34e8ad9959c1222dca4b689e61d31d4a1d1958c16e957e1fa048a2d5956c7528ed65571e6a1fe0cc8e4242d88420a487f61fc8156198817670d8eb21438e663018df9929cb6692965533788abd953c84e70d654b248a4d11f5c80613d87d523dcb6223d6547806a196445cc0a307911593bc0f693b65430a5a4f2411830d94fc6062058d3622a8db241e8fad94ee2d60c655f75b996c657d90bb37890b947fccba32f91fd59ac82220696698d8e36251c653734d96e28a18dad5b8cd365b86533005801a07a652f0a3829a00f4feb2998d222768db63fa9081387ccba2d48bba2398de2387652b2f88afe28a65278e0834d948dbfe2a69d3d7a1deee75987ca7a1651f7749f961499cb1946ce0259e65176b79a8e1499aa97ace5167669eb21f29f45945e51676087c275565171f487c67a865137598e16774650f1448c060f8650b2368aa22cb546700c8aaa51965073488dad940d3860df926d93fcbb686d64331968c5690c64fb1848d2279864f75e2839252a64f38e28b6642fa4a58b5cb068b564ef06e862a101825202f892a2a164eb06e841a9356253894a4ea14d851a77464eb79d852a75164e77869bf214f9e49938caf62c48311893cb0289363070ae80bd886cb72048a21a8c164df2398cc67f75a436909fc211d9c7d936cb0e2a986721ce510f0af910e0c662177869e2e2ac9b3d784cafe8855e03780889a2299e31780de122279ef977fde0a77f89c67805dfb77e889a22388a67855dfb9369dfa2279edd936c8922229df5935c92202f510704891069226363206a361934c9aa2678c5e84764cf2d9a4ad932c09a931c05e04d51830a59182695512b44a9a55930cb720c3831204a87a987bcb3e87b52974a5838a0e894314a5d2360e491d1388cb728e2829625f830d03bca662988a3e4a540eb5b8a28636c400303a800203b4ae73888ae638c63b32968cba67d50bb2ee8b3e42e62073788b3e1868cbe881a30942eccba23990ba38c61d3380a1d249052473788bba2cf8abe8eca056380909e491968592fc2be047879e0c664bb075997d92dc2ba040830d92cc38a4a964af8e2a4a637da2c18a0e38a9298c728a064ab2db82462f864a70a58ad5928ca5a92853bb30193b9928cbba2398b5a8718cba42790aa815a0a22ae82de259649f200861222a649b42d806e92364972da8a762f8648f39087f613fc4fe05d60a72b59b6237488e238ca0a6256638f8e3925d8f8c2ce21987558ebca7e2f88afe2c18a222e983698eacbba8e742630b2826200f638f204924d4baccbe32e92e98d8c812516633f8cf838a0e491bd8cfd2d60e8919d81ecb524088fd638b8e322ba8dd2378895a4f088e27b456a381e96a1496cb3a49663232d6a33d429cb4a42959f72ce99f506dcb3a06d6203093a42d852ca4a8eb5a3b0b083691adc6b668e4b432bfa3a92a6c51a2d0425f2a6825d82fcbb28f85fff128a3617facc9619642d702782d5778cd128e35d1f019a0bd6d8cb5e2b459b32dba0895ebcb62880517f28a8a2624a9de143fe1b629a903a41e8db543dca9e852504326d904143bc3265aa4dc343a8022237803a) (ReplayFast.packedGroup 6 0x5089ca102978a55596523e4cde209c91e68c247d73018c1233646f73488db50fad3ca96687d618c82a696887d618b863205089ca3e490b655595c632f900e62e96a638b88360fa86f5403ce420cc884297ca5253e4c7d618b95c65bba5a634884f63e488b696a4f9385b9d5d1f5c7d64f24f7b4ab860a5714efb2648ce51f5c3521f58f793bdd5c617f9d2677d85266f94deb29e86f12dfd7ce57147d70508b7e2e087d52dfc8be0cc8e4242da1c2211a5263bd934e2aa82661fea43667e831e62398d635998d91f5c14222f880e272900e2df8e6638da37e09b87d6953934e3be47d75e291ba4008f925bb965257183221f54b7f05089ca5e28b7e09b91ba815909e8c88dea4e8c07a8424b7f0d3a15e2df93a2594500f05088ce2728e5a403a54e4d38d227829eee14c851e70f9d6605c816e943500f5e297de09ba0ca46ea056427a32237ad65246ea056427900e37a87727908e320308cb613c95555f7c34e05b832a141a0ee4e895f355e95f25f3c4f6348a4754e8c2721dc9b5e6cb9b421f296ed4bcc14e07a4efb3489f2d050ded60508dd23be92f20cc90b6390a1660a688ba22d97ce63252f33be814237483525f78e6a39988ba22d8e3a38fa37e840828e19c92f24e88d2296f52f318c822e4bca5d15f7cefa050a59a37491120a6862e842a5a640796de00985065f788ba22b9c7e76785267d457df18c92f269188b6463dd5e7b7852670c4efb3bea599444cada83ca5c28b04efb46387420508dd205c91120cc90b6390a16609b828e39988b26bea03e924896a34787f61c086fe5b787963ac8d0669781ba17b97ae34a8d4654c892a02f80c23be9e424f24efb3be907a36a8a5a5d55113463814237491127f297de39a8e6622c8e3e05b85123489d9a78f851e7d157df46391120508dd2416817240796de0099fb666fa26a1ec97fe72e88b239497de06e840685785dd5f7ca9e141834a2eb8d0234997ae3159ce232e9755444c172463814237487965f79fb60a3879605ca126860867244496de0099d6a213841a06e85ee1778cfa1445d6b7ed828e86086721e581728499d6a22c9cba95f95f175adf36232518f96688ce0508dd205c918e7ef817237088be0d49d6a0f483e25b780f6318a5cd75ac14237488ce05c918e37088be0d49d6a4d399be21f96de0099f323489f36399a6027a19fc338f851175ac14237488ce05c918e0a38dc29539d6a4bc9f36399a60238e8e3e19c850a3489e857cdce5290c9f3575ac17275a518f84e918d050ded60505f0f108842602d8f5d637df9679d853272c50bf2d78ad642f9b61411c97e4118905632e2f61fd496b39083329519af9050e59a0508e42632833225a828e6bea54619898de97d88ba18b8eb23985afb39087fa1fca43622c8e61637c14239098ca0cc896a1e588421fc87061c08e420cc88421fd88ca0a683d205b8a9e40796de6378e662b18df66be9a5e24b98262cb5afb2a798260c758df3968d063aca43234981ba7c397ae0d695326be58cb25a814296697cf39083322a7816e7ef863218b822e4bc97ce22d98de8ab57cf0cc8a9e1fd831e632835a5f35fbf0cc816e390828e2a7a1c222fa54621187fa143831e3aca0226095e432d682a60bb5df38bd97ee8a8593705a851560ac92243d4143050a599276e0da2eb414325a829a276814222e88ae18c862e0f4a5a671f9f527f3a0fe7ae868a5944143276896a0a6814266f87b289a982a64d88b239aa0ca3489df27e6868a72d59377f2a5fe83284c67f19e423629fbd60ae26a1ec9fca0d4a10a64d9cba37d8d263088cfa341982a5b7593722c8e5a7ad9f4e1a29c79050c9da25a829a1e581425f7c3d296d470f14c9cb5050c7960a6a12690c9fc223286fa444814234997ae37d95328054143232870e1c2884e1e58cfa34196de05097de5f299357f0ce523969f370a6a1262a7834a85797ee7388bae54c8d0223d5f0f71e9e4214c9f4d276c96a2769f0e7f0934e7f2a17625a83522769f0e7f0934e0a688be21f9f36370934e81a9ef6783853a7cb606b832a2567ccc0f68d25f0f39a88ce81b86324bc824a7cc9f0e2719f1d7f0c96a953a5a6276829a7f092f281aa17722d8d227c1606b4bc9f370f49f357f0c96a2768dc218c828e0a69fc23998e3a19c816e1cea14681a9d6b75a96dd7f0e0ca8959d6b03d840e13749db0a3829a6918e5a276934e7bda15e4169d6a1499c45276e54e96989d9691c8ce23186324a89a464bc9c4a75b85267be49db39689da4bca1267bd9f0a71188b614c9e0d276cdc218c89da22f4b7f09aa17682a49db05b905a276873a8518c6a2418126137840e5b749db1c796de03d84dd25ad0b625a49d32748b7e276496b966896a7f081728df8e6239988b222e8df60f8a5fe1e5a5b796da60357c950634883c61839bfd96dd6525558d22201a5b597fdd967f2d6ee20b96a57f0c96a9669fb7970835205c834e349a13a05ba15e9248b920ca8cfa00f982a90c87b20b18142)))) (q (q (q (ReplayFast.packedGroup 6 0x276c26e6568a7e5c6891628c923a2a78bca42a8aee82880d62569526238834a1009ed21798e4e276534f4088fd638ca2ce256529f299918334889d53f6cfda0c7515f380875a389513b3158cd5334ccd200f512b05b81720b1510f10184e53d3c1ba101862a85785e53bdce060e093c93b8ca3e06496e1381c1425ca4cd30b1840e03d81be24a80bd2e0d6ee20697292dfdef61ae9c45078de8270b9e7e1a59b5d050c14266c81e126fcf5e10b49877289f2210f9d1925ecc1a3098e0e942496b3038c1a335471f23789be695448b137a0ea13c44138bda1ce17c43e730688da30888de44e41e305081e20a583e609b8961078c3e6078814242d834e2ea8e62857832a199848a1e8955632fa4326e39f8e7b3a5fa77243e707881421e6a1fe23188ce213848a0f9871e10486391c7c8fe54c8ce67c9871e59098d6586471f1db95550f9c79a12288ce955a1fe18ca37a2a488fe9719fd67df9f1e0f986aa19ea00a83f9ec5122c8ce0c2834e938805e0908b922eaa2a1078c142078879a12290b60a28969122c142078879a334814207887a21e6955632f9fca22c88ba0d3848a3398b7292d901e818807290c9d95122c60e78e41e305091e6381826e0788961104c29243aa5610f9d6422399619078c1e222d85f60508e060a291e60afa5560fa83e6104871e81780c2594955632f876e1228f4e42a8ee22b9471f955828a0af83ea1c787362c08cae0c680a25f99c3610a471f955828a83f867238e934e399441318c8626128a37a12384a6969a3022a4a5c67ea9fae7bf9a3671b9f3e25486a258641e3050871e4798e0609b829207880c210498ba25e8b7e040901e69583d205595565948cbe1db9ce28ed8992261a4324a7861e77f4b7f54c8ce62df8b8125ed0ea86944131c781e205088be3818292479a1c2213897a040812244383d25948156104912a1db8ef544ad54a48195065308de218284f675144133968411443c26e57c918244a8b3e2ee8abe333e056427a30a555497b05088be213a1c21c780c20788e060a4826e47995323398b8225e8b7f2a4a5c62df9f6e7c483de333471f1c781423818cd309b91e6258c9625944ccf1a89c8d1c7c1e205082be8178ce654c88be213a1c238182921c78b7e25ec16e25e4b7f2a4a5c67939f6e7fb9f121aaa5b125ec3d21419ce11c7ce0605082be0c68afa2bd81e222f884e87082920f78e5a393a02614184132dfa601078c4120508e060a2834a07880c204a80fe1c78e4225ea5461fe497b0a4828a09b815600f91828ec915d1c7c1424798e0609b81e2030812a2e0811e2a480fe10488be0a4828a0d499be21f901e3b89a5605381561c789792e0d6428ec961925ee5c67c69ec27969f7a19ea5b91c7ca92396a0ca1c797a217496a245f80ee45c8cba5a08752586471f138a0b617941e3104814222f8e061c781e23908846399905a13c84de3288c5610c8cd60aea05d078c142381829247981e22dca05e2c48b1e2c982ba465a4d2958897a8b48cd23339a5688fa025078c14222f84120d4887e38191e61c782920a2910e4078b822a482920a281e205381565f393a20f88c6213b85d245f9a455f3c4f21378ca23358c5689441e32a4803e8b584060c684de65184ee2bf905a325a3060789a45443d0ea05b803e8b5a4ed1c7ce4e0a4828a5f3a05e2c48b1e0ae919686b44130508e0622f884e8dea1c20a491e6104871e0478a924438e52416817677c814e0568b0a28880ee62698ce63b86aa96e534f0a2a18219c471f22f884e8dea1c20af82920a2831a1c7934e64a910d57cd1823789129443e2f65e28de257c44130508e065ff91e68de82920a2826e63688be213a37a87082be0c68afe1c7934e4438a92104992a3998ba238f8d4a2879a4703ba0027fe8d66796592b2be8af6394901e80987391c7c6721c78c1665157ff479a37a09b97fe636c0c25e2a3b25d557ff8de97cf8329b514d3d0ea05b873a92f4e07050a37e0d3832a2e4830a017a4e28a88e060c251e78e28b660a59a6292b88d623ea4b68184feb2cf87313e4c01605d46030538601381d0ea05ba1f1258d8ba5e2a55a5a9460302681e90fac73e1cb8e0619c414305083ea1808e828228b6a23f8f92258a08a2da840a46e85f64e68cba47193c22ee88e63fa4f933a0a08a2da88fe1f68963339a4dd1f6c40a18c91b9180c6028228e822da87da102813e0df8ce64d391e64a047db8228b6a3a08af62f291ba1f6813e33989620df91fd1f6c8c623f86263fd87da0df928248792a65f3925d25ec97e25e84f2020c0828b846035ff8601258df260ba9a6d180e09e2d68e8246ea3022fa88ca5a6840a28c8ce618098d654d8f925884603339974e0a98cba79b992a32e8b5a553977a035860225895be213a395635ccba88b58cb0b882ea8ec588f1dc90b95ffce825f7c24a2fa57cf23984f676b536323993614d3c37e48251e733180d669b48ff8c988fd46ece8223343eb0fa93c9272d0b6403a26d0fac3ea) (ReplayFast.packedGroup 6 0x378918554ac3924e2c0c658a533b03196d1333c7421d6876a333531b0e4929f0319735491c7328278bd60e080c64e2523303193a5462c44e90647330e480c61cc51871868cbe19350bb103a4d5411c0fa0b4a4e9404c74238b500b29f8be13ebcc5e336495f2458a362574fab31a8c668514e2357e94d238895d13c3ca462458192063cd3606342ef0bba21288a4ef729189160648ef53c2c83256a4f070e19371258c76e2584ef720c8d363c24b5b2968b593aac09a00f4e232d4a235377c57a13e4db301283cd34ce4621cd4d2f2099581004c0125974ad780989c127ac0ae07a49e728da2fd258ccc62b947330e093a5193ceaa2b9450332f8cba54a435f2db8be10d5ca9638082ae40242a33788ae5063cdb28a189f5062ca5a27941431d6876a1de9319031cef62588b6e2f880c68e282962b588d631c90460c3834e92b832e23ea2d5031c14200482a25c840130a88ef62588b6e2f881420d48012031818a92ba396063825e5a796e659292423dd89ea5d3425f2db8be22f2833242d8e4245982920a2a546869816e08ca27a1fe87f28b5831a21e87aa101850202f8b0a979418f0a88ef62588b6e062a4ae92c418b3bd89622db818a8e2829623e88d63c1418b0a88962827a4b1031c7421d6876a576a38a0a580c68e2a4f20a5806a0c240c725f8309004c2a23bd89622db82be1cca5420d78ef62588b6e0af873295082a2004a4be92c40133bd89622db82be1cca5420a88be228c8ce6387a4b229f8e22592974e553861a2d4954e5de918646296e626d89160c8881a1ff88aa3e98faa3fb90223f589ee41a8ae688a818e0d5818a34b8d323778dd603080c6004830e193826e0974e232db8be22f2833242d8e424598292184824a7819e22628888a2eba5e678e8c063048d1a1bea0710d7c76a0d7a4be0e29231387ccba54b47333bd82be2588b6e2f8a09e38882a292c435f1dd876a53842a30a881420d78732946961238796fd1ccc1420a8835e389873138cc3329264e27584875259e4733258a49682781420a8835e946961259e926e5c6a3b6060826e3c390b65ae435f0a88ef62588b6e2f881420af87321d083120c6826e030835e2a0a4be8ec8e250d7c2a205096120d7926d389d5fa1db950d1ccc2a23bd89622db8be205096120d7926e2a090ba5bf435f37881420a88bba2cf8ef62588b6e2f88a3227996fe925a37a5c6952626da30a4278fe24a742a33bd89620a887761d6876a0d787422db95e658882be0c4831a09b80c28ec435f3bd94ee8de95e50a8cef62588b6e2f8873229f8a8238c8b3e2a58bc60d790ba32e8fae579963e0a88e02402435f2cf8aae2a5974658896864918e0220882ae09b90b60d795f51ccc73237881420d498411ccce322ee8b3e0e2924e5af923e1cc8e2609b909a42d8f76490925d38ccef625882be4048e323788faf2db8be22a08b3e28c8fae5884e333bd89622db8be24048a8292f8a322798b3e38c9535404c38a4048de248f50130e28ef62588b6e2f88a3227992820e28ef62588b6e2f88a328de8b3e4828e333488e31402c9165984faf2d6826e92a830d38cc61a32f8e31279cbba23989e5381ccbe53f4963258838a3814e338898e313c1e4b68bb49e732e8b52402435f0c88a3e2f1a49e1848fa63eb8f06404907a0d789e6941514f3dd9339333e1fa0af95dd258c9625944abf2468a7a934496338192ae45381423bd907e5e28b3e2ee8de23a1954a09b89622afa37a333554b0488b720d490b6886830e2e096ee5a988720ac864a1999eb94dbc92289e514f3bd907e453534f1e7a2e9453c76a5e290ba5d5507f8e288d68e64ef70508ef641f914d4ced09a87b507f0e2907d453c1423bd914e0a691c60a6a09e4e6829a4db933a4d3536f0a68cba8278bca2a7995a4db833239090b605c8bae092a5e63018c123408cd693e536f4db933b1da93394dbca5a32e936e4ce881a81e8faa927550710084e53a7ca5a3a7534f4f090ba4ce514f0508ef641fc29a4e1500b2ad900a815a0a2427907d452c7f642fcd1a27050ab2da891a29d899d41dc8da855429b0e082991d8c7721d895d13b8ca66182a5350a6c29a827a5012d6cbba32ea39e06da0562ba909e87149db09b90b50a6c9da0df829a49b8e420cc8bca42d816e05c8d222d6a5262aa82662eb87f21fe8d1a3f6a5e627085c6170a5292d6c17242d83323908bca2a7995a2eb824a9798c063048d023468d0e33587fa1fda0ae7ca4aef2d7990a42f429b0e0829927ad09a871429b0a689db1dc9611241ccba57e429b0a6a5010ffc4d21ee429b827829a5bf961262397210a6e09e5bf995a29f8a322d78b5a32e96125c689b6245934e3fc90763b889ea27b817a0d6818e0ff86f66568a7e5c68d3234b8d2a17d8d660a643ff0a98b5a2f183521eba51a21c98c6598429b56a8b5e2d6995a28c8cba29f971a245a0a60a6914e452a09e1b489da8718e3237f8dd2377901a8518f3a24190a20ff8c6a7ee9f221c29d19)) (q (ReplayFast.packedGroup 6 0x3fe8a9a74a5c476fa9c5e1489bbd70ac26e4e4561b0ce836940ac46e1159b9d2dfd61a40a8b7d703c6be7035c271a496cd6e3db8e1a186b27045b8f70b869a79f5b67099a01a2108671258c04630d89522ac88ee2588cc96d7c34e098c06e098500f40390b56d6c79a8705b5721288c56d4c2ba040a05d6d0df9a71a9b2f14a9d8d6c8c50e21185116c2c5b2691ca0e1fb5a3b271894623a5a372db8bed1c5cb061c596f55d9d76639d8e725ca56f73bf842e02d8b2d484d6f60f3421b08689e248459a722b8641651d9a664d99461af868a6d559a76699a36719869e7045a371a386c270959a76c19b0e1a49b1d651d9366d1869a6e059371b186ba1a59ea964cc026006812d326cc9a86e912564bc2fe0d3498b2628ce564acc4e1b180520f34f630668ede3d858db30f83cd635c43e0f354872159485633cb6a82258cb69593912afc1222dc8abd631c09a51b58c3079a27162ec25a09e52974a5941e48a838e582589b4cc91a60e8931d46be33e4b191ae4df588f623989a6c8868e70a589b1ae868a6d6588f71a9b861a59ead610da322549f695ffc036008817531ccc728b057cf01697a33ef8d2223a49bb26e8a2d5d9d72e39f97915c1cb4a66956e30588505598e27e0c993924da96615b7cc3a0ed88ea3ef8f39142c50a96285115b3d6ce7099eaa1a89e8d5b3d6ce719867e7bd56cf19e868a71150130c2831a0a48b122c782ba40456cb2f4a4815afd4720e3925d5a8d0064e4569f0c9a1ce0da568b2878a2624a81e95a1c09215583f504ec0a212581395a0dbe670e84526e656730c9837124ccf5e24c566f211885a1eb414322081421d14ee7345850909fcee609f566b97693ad598deca949565f071a3ad596c79a87e56431c285ce1248421586db5e6d986be6c255f7346850d4d3ce424d355f30c688be02884a210a55df89b87ad576ca3e5b855d759aa361574cb3a8ea558308aa4c90cdc33668e554b346993524eca4624e552b05c96dd52bcb3e52b551700e80220a754d3318a01d4d8e0ca4e88e654d3cfda1fd53432aa8aa619b419352f8192545531b2dca2d1276cb4a27650af04a90ad1d8c7624c787524d0514f3298e0d425c8e642550ff01ca2f542bcb722848315419c832596503b2a89065404e0622eb4fd763b85266184e277e59d8a1489e2d388c2be1e78d31333cde28c74a572dca031276cbb29544967101a305075c1d696149633ef9055256c84e1e5a3411d6c41a8c1429b32e90fd004c0120a69711062cde206246f72c482ba86b429b0a680c50d5c9262cb429b0048b4a1bd875a0a6835659b9706380875227643570a6875a1bd8bd60d58b4a0048a562eda5822ef967240d8e021d49ebd0a6c75a1bd8bd60d589362d2829a00495fe58195d22958bb68be8e022ef826e40d9022388a2ea1d0a1c51d6c6f62f583560a680121d6895a5c18de22598962544934e09b8a6a42949672ec90ae40fa1b5256cbd60d580120a686f61d6a5825c8475b2d295fe5818a562eda2fa2398bbe09b90364d390223f594d2331895a1d689651bdcbd60d5829a24da4cd0d5c0120d5801240497122ed8cce1bd80122d28a622ef903640896129469722389a1ed1bdc0125c4829a8de8cce04886f5404c0125bf49db378914e52b89da5ac4ccf41f82992f1c2960c246f72d28bb62988bbe40e907a0a68b72887826e0048bc642986f65344bc7004951a1bdccbe1bd4b532c0a2d91d6c0c22ba90120c243430d0a2a600f464f632a4a10a6c0124e18012193829a5c4464f004864d1ccc0c65c446f718386f5193c3860d5c0c65c2425f0128c460f340131cc931a0e480c6004875a1da9361004c39203187324c6811e33389360d4801242d825e0a582920a2816e45b976600fa2d658a880a1848de293b8cba193882656c40130e4931a1cc8cce54a8cba03189365dc8b6e92f8be28a08a7e00496924539769004cb522f180125b383565b2552b0e480c658c536358a95d64d7cb6e92f425f2dba4be097531b0e483824a7524310380bd34bc26695148232088d2d461cfda1fe4bfb20695091ccc7320e480c654f4b83378864d1ddc0c654e47331dd8cce24d8ce633187320d4924242d829218683d22e08e862f28b6e09791662f882be89e824a0c698a22f6841a2fe4b8364b99323fd47773338936339877633187320d48b8221c966a1ea9f012e0c39203182be1dd8cce24d8b822db931a5b6963295087fe46197692e0c39203187760d48b825b49196594a39a1ff918693d531b20680c65b647bb01e83d11ccc7322f583821ee80c64bb47bb0e08cce24d87323398bd6331877603181721ee83d24c983c670e529f03193ad491d3624d74ccf333a09e2f580c65cf4ccf333924642d82960a4828a05b92420e480c64a7962a2dc9076202a4d20928e861849e31490d0b60bfa1a609098c2459514f380914e4904ccf491931a0e480c641f933a206952a1ff8cce5d9968a54bcb3e378a1d1333ccce886a37a0a5953a5d99187) (ReplayFast.packedGroup 6 0x8e2915225a919645ec39e4385163454919a39d896a45e8a862358e8691b9fd52aec38a2ae90d525ad1527ee919a25a91627a090da0e590e1458cc223038d2618489f24588d2232e9a3e0929e617a0cb6e7a05fbb46691024548aba0e290d97a0c2b67a050cb0e483a24325fb77639e321489f9925ec2b625e5fab6d8a0ca7b44ef70c88ef57cdc5d607c5f332cda0597b2c7567b2a05156ec2b656e5c0f5b39f2e7039b8d7cbd6ce1aa9b8d56ec03600b95b970ac2ce00d802e8f881f2814503b3909039633c33221c571b2d98ad140ecbd20cf9039459cbca459567f1d5a052215823251b55bb89fa05221581f1455ca3291f915556dcb9a2e38b2d56ac63e1008645563c18256e557f5c68d3656a531739c955536cc6b236c511b30d89524574bc38178b728904b872f08b864468856698967e5714bc32e1911a2148856563921e57195be29c8b365728e7282f90364088cce55f4b87633931621595ad275cbc226d8b86275531721595ca215911a4879f2e56d99b24c580ce70aa3b17cbded621595bd7cad9de7c8c2126504f930538f9251b567f487839a4c5511b446967d7c6d52a102567f7c688564c5511b215957e215884a7c888521d3911a567864a4e4967e69399be54a88061029e7d7c8c852215958d7c6c852215958e7c687a259f5f1b43a90068ba967d5aad9721139b9d59fc84a21586d2532959e4e4957e66f880619283c601b83d2704433b2f481c221896aa59f862e7c68b9e0ce8b062ca96f63048caa14485e97c6c1c221896aa18b85de17b833a4225f132378f7d7c0c43e78154af3788e021d494ad7bfc79a8c45ecf16c863d275cfde2755ecb070886d7b0c5b216b96717afe18a0ed5ebb87697b524ce11a24c56e316596e17aac9922a45e8f0ae83197a1cc1638286721cd5e6f21088c5796dcea11a9cc9772d02a668576f7339aae15a9d295c1caaa2a78b9e9494063018829d01fc07e24056db0bfa06e269551754593915a7d0b64e4887d5a4c3265a7968b01b834d1feddca1fe564b48e84093dac56a024a0ba3d6c1960efcede3d1400f0ee84fa3d68f6a833800e0ef41f75a281f5317cc5e8b04f63052857a2788f6213e563f169a411588cb2e1c689bd584c24a1915593022804e310894668e820e5644e8b0ee814a0228e89579c2420289ffe10b81360afa1e5522c05e090a1cd464cfa23325177254804e34896dd457c0568544ff302782fa04b497f25f8ff204c5133092863d44bc066464509b332976e039502f3498e3e80942833738671096cab2015825a36f869e0a049f327c97752b3c8822ae49f327c949a220838a2ae929127cc9f24eb902e45d9a4e2b381c28234acf58c880a27c93ae1de888256d8ace5dc965e82797625cf87ee39d8a4632e8d3694f96da21787ae7bc4acf27c839e4eb49f345d89f25dc83a25a8929127ccb6e2f88a322b38e6e0ad888245da0526989e6e58c9e8605e976a29d876a56d8b3e378976234da20654f9dae1e796924e48e02457826e4268fea3fb89f1448da4e3df502f0e592913fce4f224049eb16889e92aece760044a4f0178131279c9e657449f70e580ea4cc48e3070a271073ce76031418f5b58b2d03ac18e03a9651063c18e58483a240b418f27d8ff207393920a5828a0a4826e06382b6814a27e86f885644c964a588902e4018b362ec8b722938bbe40ca0562ae88e2595912e053946e41d809a6d489a61d08cb65c1502f4e49132401923d3fcc18e58f41cf063963e07389f703aa3d1073ca424e48296073a0be59241cf4e4828a0a482b6814a27e27d913240181cd27dc17a40b8fee2458a4227d8d3655f8856448a2f13b8ccba5c141cf0e8923d063d1320ad9e5a81440eb0d7913203a963e29d9e6d03ad9b25848b6e0d7913287a923e1889a6259296562cf8a328838e6e0ada05205ea27e0639e8658c957e34d8ee257680ea3478ff232f902253ba37a579886e4578dd2811418f66c96122db835e44ca1ea48f86225958a328838e6e0ada0520c996225228916063957e07381da695834d698c3266985e870ada0528f881ce0769a569305e838148bd200b803625ea3e207c5e6f0d78b6e87a82b68148a8a796dd9e07498c9400c0fa3df49e74008fee2795e4334389c1529c2625295b5f0c9884a6d75aef39ba20d542d50a20c93f16badd7e73f856a6b6594f6bb994e2549ae9671dda225499c577fc9527205df37e89d8e15b9d0d772d3428068dce2eb5daf04aa05d767c2ba8ae5d6b37887723fa542350888e650b59e70ad99e6133830d746caa619c57e702897e55cec2b60da418f061818d4fec612183861647e48230e29419207c17290f4813208881250f88164fe4813204881e4ff55933f38eca0375587330927d500c2ba0294503140955a3309739208c81a2084ad72b58bad057c15e0c981ed36ccc4e36c46f7564940220b95850acc2b21bd5c7f0cc87e23f65c6f71b95e35789f6e3569f7171bdf767e18d867e45c4708b83692a6dc46))) (q (q (ReplayFast.packedGroup 6 0xb8d83e14c984d064d84e064853260f419346f82e260b8aa62a8819261e8caa408979e012846e10788825458cfa30a8c2e3158c660f3986a6208f2a3858f8e0ba8791107d84e22682e260b819261e90225e78caa2a98aa22c28af65458cfa30a8c563198c6a61a988261789a638589525be419310782e260b888627a8192856986a2fd8d6e6184bf708f8641064c9ea221917a34a841e61382e260b8b962c297c628b94ba61a8ca22fd979e11b819152ecb0a2e58d2a28b97c627a888645e841e6138472064c89a06449eb221841e46f82e260b843612884a65e7986a01298da3cb8d6e3b1986227a97c602282ea56e49eb08f863d221c9ea45e835210791be0b8982e2e78b9a22d98561fd835a5f1a15a61a847252e863222154bb0d4950a52e49eb27a8d2a0b8982e2e58b0a129a15a28b96c927ac9ea621517b34a82e260b8b962c2917a28ba15a61a957e34a917a0b8982e1078b0a2e58a2e287a15a61a847259f84a208f863e5e787422e78b9a2e58b122bd88b60c6836e0ba92dd59fc23e2e7981e190a1324fc517b107917a5a0917a10782e260b8bf6328986a11c967d5b2c41e0b8982e62196ca2fd8ca261a847238695595b2c41e5a0d79e11b967f5518d36532517b0b8982e129986a45e957f35a988545ec2e260b84a25e7841e61387422e78b9a2e58b122bd831a22682ea55f88b60db92dd27acd6a61a488705389e9107c2e260b8b9e2e68b12168859e5f198560de87f6107835a51c441f0b8982e16785a261597c60d682e260b8aa62e78b9a16787f62aa984e61587c26118676107841a22186262c485a20de8b0a2e585a628b967e4f8847245e865a61a567f221862e1898b120b8982e1688b9e167837a5f185a661e89e261893f211c846e61a979e264a4c5221d84e0b8982e16798562218b9e2c485a20de97c60d6948159dcb122bd82420c6563f022820a03855bb08180d90b8c2e246fc6a261342e30b886da6118aa61b491bd0b8d84e56e8f2a3e3843e2a78aaa22682e21e097e20b6a3810b8c89a0b855f70ba80e556eca9e56e8a9e3148c46617a46a61c55bb635805a617a46a545d17a6135217024857e0fb51bf2aa866d3aac05e2a88aaa0538ea9466d17a608852e5fa517b14f852661c516b2bda5c9459cf36036515f27891579028f463b78199454c9f25c451473008c06352511f2a78bad2dfcb7e2998a6249e4b7f49c8a725cd46b72df911e1ad9b0e1ac9b8144dd1366e396cd450c02a00c81e944ddc26703511f2df86b61a886aa6c751070398a6e03647e31f8a0dd408c4a24085103188860648550fb2549a5943ac95223b4b2b053823228380ae7cd47172ca87151bdc8121bd421b1588219439c04e5b750e331497cd2cfca5a2cf493b2458939312c5da691425b3128259259c0fe25950df3109a39436c69a90750d32ed9f31432caaa4324db311b8db1433c8b2592460308a860142fcc4a457413b0198139041c2d204143e70f981f105ac16a42f509705a95f52d5c5ba8448c128fa42ef2d582ed104c62e1044b3f2cf90952d6cb3e2d6493b2ce89390a6ce720a650cb2c4a4d942ecbba8db4ccf2cf8ccd041c10642e50c7031943940ec41e1cf50370b980e5408c0a258f501f01da46a6aea331354c5d68fb447f11f8d526fd84527234d53111843a793447f7459cd211a9ba1112c44a4078d5211f847a66a501f112999e732848273a444b112901e1138452682501f11299da1179e05112c44a116845667a4463118901e5a0844a1169bf9118d022796846211c9cd5408db9a6e5847e6e9501f10e84467c0436f2f48bae2c4836d39ed11e46f8a664e94d4f006803605889ad2aecb72045830d172c5ca35343f30fc87810b8c2e21e041f307c8e7a466901e22083922ae501f07c8e7a466a472407914600490cd07cd16607c914139ec1f2440903a4504e2f1e8a2e52b9c84670d497b11f8472659496b84c897907cc96a40781f1207dd7a74d85326f241f325a802e07c91023a0a08a2fa8b0659f41f34408ae625aa1be07c87b239e896907cc96a54581f25b288d68518e5638b87be008803a00d8c0e00b8632370881e1d983e22018a9939ecdc238bd196436839a43841f325a87be00d802e2c1a0521d5885607c8e2e39e840a3704e7b18c8b0630880361d58856145803a309a1be19d802230396ca8df8dc22b1876634983e259da2521a48a9938be1be1ec8dc12b9c96a43a95b925ad15225a919a2b98e2e39e82020e5902243e90de70a8b7268f5023454896a4668ae638b910225a8b6a4548e7a0e5820270a9a3e4384e7b25a8ae64659a6a4364e2f0e281ce45b9a6a4344ae725a91524418ae638b8b7268f90c938bc39e4314ae7441919a4548e7a25a801245e8b4a39e88d68e28122455a48a32d90e61da916a40d90222b98e2e3788e0244d516b488a0be45a50e703a90e5441d15225a839e7a091064385e8370a90c9431c3a24315a3f2f48979441cb7292f9105458c2b687e496b45888d6) (ReplayFast.packedGroup 6 0x7ea94b25e480c60049f357eadfbe7ea5fc77f197917efd9b27ef9fc703197717efd9b25e45fab66c94b17cdd28a0e297097ccd28a2a3975e2949f7d5cdd28a2a4973629b9f7d4b2d2ce4b488e64b2571f566923a8c09f6a4e593aa23993bd5bed59a48ea3027da96fa5c388e65c75f2f33a9f8d552ded6102959a88c8bea2629f8e33a8502031955a120846a1149a3271a813a7434ea35528ea17c3dae65d29fa17c0e0463999fc23fe5edf13c913a3fe5edb5a083d201e83097afc60e6fe503b38290397a8dc5e19f9ea1563ce4e7b4417f05f958d172cbd22e1885622c9f0e78c9d0e15585461569ae676385ca7e85ebb22c88b677d5eaf07c81c60f95e833859e212ddcb763355e5b374a59175accba5235d1b03380d24be496b2f4896945fd84a45f50eb30e90e90cec8560ce48671d09f2d1c5cb121c547db7b587d90dec8660de50df01390dd590c0ae59050a301d90a1579c05e579534f0cc934d5b6c3025b642b32c782b10cec8e20ce4f6b0528f69745c27275a49ab41d89a973acf8a7ea5cd3100862a13943572f38e0a0d559db23688de676460718886064875ccb8e48a9970aca4a5895c2728881f106bc1f206b5c0f16d84dd0aec2ba03c8319508d42250941b72458a3606d521b18186224865ba731a89a16e8daae8589d29533c6da5335b9711b9be96e3e0e60ed5b1f10e9c556aee56e2a35a6b2e88ba61fc5a5b2e88e5d691deee14d9c2d68fcd6e7885a3b13d97e27635a0b3ac984d676ca2e07c59ab102a5ed24cc3964a9472b05a87e11c9c7261ca8931667c66e651444b118844a019a125617c446739585768c9c6a11d9f8d1b0db021b09c05207c81e6178526615585f6179c55645c7a28ba58d705c81222dca27a41fa549621c072620e10a5ed8e6961ec52674c5873677852666d586b6cf851a6cc586376185626a9585f207851e6fd585775e851a787584f967984e85a9e31613deda1479c09612c8da2378a1e07c4ffb2a68ffa612851e14e9bd1612dbfe14b9bb13feca9a3fe853e9485847131a02960fc15660be15e7f08e61607c4c223357eb5f38c294d6c1566c8524749193595f8d7b23b98e615f5d7d670b9d5a1469df55f5d7d674985326ee57d7149851e6f957cf38e8df239757c76e49b961479b9d5e7d79e730851a733579f14c852672f4f6333d8f615c9e5a652c57131559cc15b7d2e253983864f4473f014991615e97d50fac3ea1cf826689349d329688e627456cf45aa0895b2cf8a7aea1453c0ccfa3c0568711e9c3d2c3cb122c387355a0c0660f44b1b2c6873542ec9b642e567f4ee8511596c76613c43f31b783f1570cbe62a255574fc838e55555bb48ea20e0a74c17305a12d542c7ea86487f5480ca722989201532c9a62a254437b79c4e51086b21ab9f4e83f9b69510dede713867e7a4531754294c9476e5ea4fc51af4c59559419c7a28828309204d1ae47688120e6837e51e481346b839647646f720486f6419882a20d945d419d06651051db46b91da0e7838247a51db4998386476557f2838a89557c0da3cda419502cbce1fb4e7f39f9409545c37e4bf436702a836552ecc6212f8cd939fce7239f95a5502d5a239d95c14e3e3562f8535368599ba1f499f146fe25a4269415462c82a502517b1ada0d244d509b20b8832557505f7aba3c67774def37b99a1414c2be5965037192935137bcdee73f4faf15a857a7414def11d9b9d0dec2ce070837931ecaaa7464c4f5c981f12fdc11e18a84f11bcca7e1bc4963601846a63d441f114841d221cf8e3d0470b1c285ce60747932c48af60c64317131a129014d84e0c5983e01497ea416853a61c431701497ea0c5a10e1e4979e01497ea0c5a0ca5f8804610d848e12d84be60b984a61a808e3228886617895240d8eb683983fa1b486da37b9845221c0523e297e90c5c79201497ea6208316221843612384b612f982e612986a30d8e1631e986a322979e0238b0a2bd985e269804e2548cca414905e8398ec60fe80e61d3961d221c0521ee97e90c5c0525fa831661284b6221a02a61a48875f880525fa831661284b6838985e2ac87922c48af60c38b0a2bd879232d89a65e7985e2548a9e0b7938d0c5c7925e797e201180525fa8a9e2c48af61d082e60c5888610d848e12f982e61a808e3228c3638589626178eee24d9099221c7925e782e601497ea2a7a0e26178ab24f047930149d1e5fa441f32296850b8cb9e0d341931569189014cb0a2bd82e21e48886014843645e979e11d844261a982e3398ca21918a823eb899d014c192612841e01280525e78bf65f8441f22187920b881926128c4e19184ce5e784d21079869313caf60928be1107c7921078c4e0b88192612864618f849e46f854260b9ebe0f351bf1af984d45ec7920b8819261284ce439c242191488722187923a14bf72a78aaa018c2fe0184aa3110921127ac95243948871078dd22e68e5d1e4c41e37482e2064984a2e688ba397441f62095163198aa62a78df9)) (q (ReplayFast.packedGroup 6 0x5d40df1079a3271a804a07a9f7e0379f8e615895630f891e080822e6b9808a0388eba3efa02e7da8c6a875896f35b9fa1247c0de07a9f7e64399125ff8f7a268807631a901e8a8891e88f40df07a9f7e68c9c6a012841e6439912315a1d6195a1b240b9fa26128d024fb9d8e0ca834a6e182220b7896e08b8f7e6b98a2602189e215e814a5cc819a24d8ed63af80dd25bcbd63de817639e80762dc8b4226741eb68c9c6a012841e17d8d1e2f5990e6448a320928c9a2a48a8e80f89362468aca25b9f8e07a8d2a33ea1d68c99f6a2698b3235285421699d0e27a8dae8cba1dd07ada32012893624699126438aca25b9f8e07a8c668c99fa63979f6a2e8a56e053817601b9b86204d92a3cc911907ac91a643991240b8d2605d93ee26e801601b80760c981ea2848aba4688626204496f6439912315a1d61959fa24fb89ba0d2a15a6e19d0e77c82de023a41a3cd80e5107d05a25b9f8e25c841e7df8da278c496f25c841e78c8c567dfa1d634d441f78c82326b9896e7e3841e31aa1d645b441f71a9a3278c8466012984258f8eb6613a0e61078d727438f967e84973643991225c896e40589a2235807691a8c6a407891e248a0624fb97e934dcd7e7e8497368c9e3271a84662f5896e7e38a9224d8972613a2f6341806e6e1992a3ed9fa525cc4660128f2e3b1963e35c9f0d25bcc5634d471b25b9216747930a71a413710d8242017990e64492727e384721119efa7438ff27ff80a20c1813626f89721c68b2d4c2df9a01782428bd9b2d49cc992093498f3fc813625c898e5885163017824690150177df8f7b29c916125bc1d225b80724858f7a10d83d13dec94a68c9f9a2f58f7a405824a26888d60208b6296b9529405df9a2529f8e01ca2f605d9d8e0539ae64059d0e15a91763e29f693ded272080824a08b9f7e6b9808a3de527301c81760539ae60228a927df820e3de52177ed90e3921983d3decd3a3de9f6a013a3de437496f074896e71a9e3214d9f9925bdc6a68c9f9a643991214a9d8e055896e110930925bdf9a71a852a76381567789fa268c8bd648592727df896e3569f8d25bc24a8bd80767da89360559de27e8896e2a390e2425a16e18e863e28b84d26d5a531438c5961639ae6743a40a4388f3949cc93614a9d8e0559de27e8804a643991228c92726b9808a08380e23ada0e6902930b743858e0c752730559de208b97ba1658d1a8c58f91485cbd64859f7e0928a91485c1567789fa23589f99326dc6a68c990e6448436615844211b9d0e7be8a8e2a48ca226287162468b2e1c68c99465cd5a7e8512f31b912d2b2cff62b297b292e878945bcd727e8423b08e8135458ca62458424f0938a91458ca6a49c510331aa2c13dec9562519f8e3179f6934dcd26341984d324c6de485496b055831d23fc14e1d3c06e05d409732480960fd45cb05c83d1074c1d264399123fd4313017a5dd074c8fe0c981d288c8bea2c1834e0da806e08fc14e08c8175074c8fe0c9823e07481f225a9a4e0c49eca0b08f7d0d5e14a5d08a5a5d743130de8d35074c8fe0749a4e95d81c62c982c27c48a2223f81d26938a7a465874d074c31263081d27df85ca0c4823e3de910278c86428de835639e45cb5cd8a5a2df431308f81d27df8f7a1728311435ca5a4a24f7b5c28e2f2999265074c23e074972a172c1e68b785c91c4dec228b41d308f81d25ca85cb4f283570e592ad074c23e0c482ce2a4990e89fa2de7678b72074974a8dea24a0d5864284487121729e02568431321b83127d445cb7439fa28b79df2156a17278c8c221909a56679423f08f90ee1728d371fb9fa25df8d3657145cb172823d1d3d77254aa3024c29f69172d0ee07183e695d82c2448423f25a8326521823e86f8f7a0c49e327d488ae1d39ef90c4d6ee5a9882a571423f86f990e89f82b68b7831295d823e7df977228f977d08fc2b62a1823e2dc916238b85c90c4c31225aca8e7df80ee7cc431389f88560ad9d9e8ca896a45b95b2695973678c8b7222b831125ac2b68ca9d9e25a9f7e29990d6632496b0ada32a767a27e21583262a48b7225a8f7a6959e320c499e6669530b5e288e65d552931dd9559491c0c64a24b5f0ef81a523fd7922d7924623f930a0e092914c2d2ca0df930a5be92694c2c0c6004926123fd23a2f988fe5529f694b2d37203193814a4c38a4a480125c7529347080c646d524720494b20048add2d7df365e48be688c8b5e8c09f6a4b292922f9a2322d7a3027da92465a687da1fb8ce67e89f8e5a5850203188e65d65247491837e2f9a2322d7a3024c2964a7be82ea8a69a314c2cce604f9f8e6108502031927d491cbe688c8b5e8c09f6a4919a3a4c280c64c452cb2f9a2322d7a3027da940e5949efa46e92ca0ba9a32093a299552d49a52a88e65235293552966a0df9291552c62e46e954a78c52934ac80c64a4565388c8be6592898a7cb474f4f296a61d3965156cd5b218292897cddfc652c5793883979109ac26a2eb5793) (ReplayFast.packedGroup 2 0x3478bd6643991228c927204d81ea0938a8e7e38c2e319a32624da56e7e99f6a34a90220169d0e322a0ba36b8f3a3d290723c88fbe3e8a056636992a23b89da332441f41680de1079f7e78c8972850891d25cdf7e34d9e31247cda27e3441f01782468bd984d037d05a03741eb092902e))))) (q (ReplayFast.packedGroup 1 0x90817607a9f8e056814e0cb81367df824e3dea03e8a5a075093c96e7df41eb315902d04dc41e037805e09081760539ae6056a2f676385f6) (ReplayFast.packedGroup 0 0x37c1d21c680de107813644b9c6904dd912643841e037805e)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,9293627408785417),(3,276136600306751655651071498),(4,13213634720287),(16,14317174956040),(20,55399466),(24,14593398482057),(31,28506688149),(32,55675557),(37,20213067698215),(41,4439367835568378503),(49,8812358572575),(55,67174460),(58,41759284),(59,15420849431117),(65,13837221043335),(67,6837401410671753),(78,13766353039497),(79,13766483845257),(80,24467505721),(87,14177053777542),(89,8811376984807051),(90,54105771),(95,14179574227471),(98,4511926112784949),(99,1163753641890543205946500),(100,20218437193225),(106,13357121610372),(107,7260026192600708),(108,7296516234747524),(109,3665026476184084),(115,8327961805343),(117,7296520127323780),(119,7296517979840132),(120,6486178581737525),(122,16317847020683),(124,105667),(125,2198916658883004014218),(126,32139233480),(134,3717098084220822031),(142,3772057727000710276),(143,54861444),(150,15721588245),(151,10281334062729737),(152,26088128149),(154,4511883238773978291),(159,397288140450902393228292),(160,33737500306),(166,4264743769510448),(168,6777925768230236213),(172,17205947608708),(174,14868143219335),(177,13356179985540),(181,12528190827145),(184,108180),(187,491865409691184547768328),(194,24736245896),(196,11565311008393),(197,31321311876),(199,15283955259018),(205,41756302),(206,13286391234193),(208,2309344500429298928772),(209,32931145365),(213,15420864118865),(215,59089049),(217,6732192562617994),(218,21381065870),(219,17207031053978),(220,25543128206),(221,25543126158),(222,12599194104977),(237,20217631100425),(239,151311),(243,10280715587439108),(247,32927468164),(249,51207310),(250,1755797851649368208022),(251,10347922430381574),(252,302813555995448008526360),(253,10351220965264902),(254,10351222039006726),(255,16037456470680),(258,28504847017),(260,4294230509572934788),(274,4277587889122004009),(280,8175442374248489),(287,4186670920545378345),(290,1700385279739406917256),(318,10492234943714826),(319,12874075152516),(320,26887639628),(322,4295673070036801190),(349,8389227854724655),(370,44124817),(384,23395376777),(385,23391666737),(403,2310108438563426841),(405,62248169),(406,31870799016),(407,4295286025266943503),(429,16792291452981),(432,2253679091545940451364),(435,8213862748890262),(440,14311925762056),(442,31870767271),(443,7331704637039246),(444,7930732319941256),(445,6768205737049151),(450,13150294462095),(451,4620000817442748977),(452,3736101364883603086),(453,8107686178672279),(455,14252218067590),(456,16998722261159),(457,2051487105161052909223),(458,7825389392852651),(459,13081444705446),(460,6764211799621663),(462,1026546182058183462818948),(463,4294863827322305583),(465,13218607067193),(467,39133322),(469,49888918),(470,3573301691450724487),(472,6767926818668601),(473,25952604724),(477,4041145052993441823),(481,116901),(482,31858448010),(484,28368253576),(494,44124821),(501,61723304),(502,30249669265),(504,7825388855981739),(506,25550480554),(507,62758062),(510,2309849325800975316117),(516,2111383731701033481),(519,14317318129744),(520,6555159625230353),(535,49114783),(536,25144671889),(537,16791486100021),(545,160551),(568,24607800977),(570,11406618723912196),(572,22280833894933),(573,16799423376073),(574,55939717),(575,39133327),(576,28506688132),(577,7050084825202740),(578,17625130576072),(579,67217573),(580,2162419628380009352334),(588,14587878474265),(590,4544635778404884),(594,61170341),(598,17618138128041),(599,5911824375046506504),(600,8177296161661481),(601,6978554304994439),(602,29851475115),(606,3176313734648058376),(607,7367090866818180),(608,61430955),(609,2180901626505864466473),(610,31329723048),(611,537756691893639875993603204),(616,15970888681608),(618,2143720754809997430916),(619,13357121608836),(620,15414409109624),(622,16386830994574),(623,2051487103507484191878),(624,31461054090),(626,14594482205336),(627,32805062807),(628,22829384112713),(629,1127200186143294134810),(630,11971014608316948),(633,3876132708717076),(634,3699591022661129),(635,11757088458443790),(636,38977),(637,7892238646667281),(638,28494080656),(644,15969947823752),(645,7332601490144943),(647,16383207118022),(648,14321487285390),(649,16383207117966),(650,16383207115918),(651,16383071587470),(659,13764334260870),(661,8176613566010009),(663,4088820294521361),(678,16241463478332),(680,1025597568214206517764),(685,11970670340647492),(686,13833189533829),(687,7473338832462468),(688,17205822317727),(691,19493323295),(692,29046966420),(693,8812203231255706),(694,32805062804),(695,15418974089336),(697,13288006049425),(699,30254928020),(700,7642263195390348310),(707,14525359287986),(710,7859196420514966),(714,32132910735),(719,11548800530551304),(721,3826102565609973824),(724,33200091784),(725,22995357327),(726,2310106169745895444),(727,5316995106446513158),(733,2273154984022456771222),(734,15418974085240),(735,15420044124744),(736,310057376929979254859393584),(737,25954172462),(751,12393708111573072),(752,8177095001846408),(753,28636689032),(758,8174891275718697),(760,59093200),(761,67224265),(762,67224272),(763,34418831568),(765,4185826427298460305),(766,6555846821302303),(767,14678217186379796),(773,63823534),(786,32132923023),(787,100027),(791,61182149),(796,64327877),(798,55407795),(804,10348542382067215),(819,13238136261078581),(820,1912739255313095791748),(823,16317849112744),(824,16867604926632),(825,61182120),(826,13766485398046),(827,125605),(843,33602234005),(844,1163476399381655666900118),(846,52529829),(851,25546276491),(852,32122162831),(876,20081805642249),(880,26223145105),(882,33199580821),(887,5372203513187933706),(890,7297001305481864),(891,4185192348230111782),(897,3609435556244918330),(903,7472853358531156),(904,2272414842472903294105),(905,8601228253128764),(906,6555171318448698),(907,4041990574075845184),(908,25550478992),(913,17279518606523),(926,15413601673752),(927,15418978271790),(930,7009926146103710212),(931,34425395941),(932,33604335282),(933,203559),(934,86181),(935,5912387944550011462),(936,4241209036432299674),(937,31049995914),(938,55385737),(939,4294123577359228424),(940,62217387),(943,203529),(945,207625),(947,199439),(951,207631),(952,1182775521371123388984),(953,33737497771),(954,204565),(955,28506688165),(956,30106267768),(957,2784589848002070),(958,31327604873),(959,26757124263),(960,32140284590),(961,6765857840594975),(962,6767365236487711),(963,2309507622560095775),(965,204577),(966,207649),(968,201509),(969,203557),(972,166693),(975,32138419371),(979,4295778346796917383),(980,199467),(981,201515),(982,5315868105148994566),(983,8142874722520726),(984,2002452160196910598),(985,5316783586016496644),(986,1838984329988415503),(987,32122949258),(988,213813),(989,211767),(990,26881344081),(991,26076586630),(992,6556823548653631),(993,31870771879),(994,101029),(995,204601),(996,27694538895),(997,62740135),(998,204607),(1000,208745),(1002,31869743317),(1003,8385296055686671),(1004,222017),(1005,64346858),(1007,201541),(1008,13975077886396932),(1009,23801450149),(1010,207685),(1011,208709),(1013,14527771484197),(1014,8811376977467034),(1016,213837),(1017,174925),(1018,1182775522676794748948),(1019,211791),(1020,6520674013221508),(1021,34418042043),(1022,31721608356),(1024,13838691410569),(1025,13352959290001),(1026,30255718033),(1027,14594482204312),(1028,4511213359162536584),(1030,7083676930625537058),(1031,8354667072948872),(1032,32124522121),(1033,201589),(1034,5851883828957705),(1037,3283976807553197592),(1038,8140671397224086),(1039,220001),(1040,1016519721563463126084),(1041,13837222617735),(1042,28641167508),(1043,8177645703238340),(1044,13838566896273),(1046,121509),(1047,9023578427127858),(1048,6697699689193129),(1049,3501595528818402442),(1050,11759150178277958),(1053,13839362495620),(1054,217969),(1055,55915153),(1057,32812947635),(1058,32126883466),(1059,32140254375),(1060,119461),(1061,53304491),(1062,6415521380329503),(1064,61186757),(1065,2310106995455191572),(1066,15489718126728),(1067,4186426006747558548),(1068,6556821391173150),(1069,95892),(1070,1948551218833166868),(1071,22280832846357),(1072,56966798),(1073,5567943148608052),(1074,14524822417062),(1075,15487836451497),(1076,4511584128113225),(1077,7891207858721296),(1078,25579782170149),(1079,22279761463817),(1080,67229867),(1081,25816289417),(1082,11406963394220548),(1083,25949978257),(1084,8317829131065424),(1085,8670639898856598),(1086,2180467588098120782405),(1087,44911248),(1088,62230725),(1089,4758653892645096452),(1090,8601229325293621),(1091,4185544952321740935),(1092,32811362964),(1093,65661171),(1095,17209721459866),(1096,26079995025),(1097,33215337142),(1098,26086289041),(1099,31856085641),(1100,28101927598),(1101,16792295131189),(1102,31870799048),(1103,4295601049061874729),(1104,11978433962127),(1105,62769838),(1106,4510861583625041034),(1107,33215340214),(1108,98380),(1109,524902932689793821971462),(1110,29851489467),(1111,524930602805904386298886),(1112,16039733695110),(1113,5315656586598026244),(1114,33611420826),(1116,4295746327951757392),(1117,3842321375841801),(1118,8601641915861045),(1119,8388202029718660),(1120,22827235318346),(1121,4511425014209797274),(1122,2069175407332450659870),(1123,6697697940634680),(1124,7336089547271344168),(1125,9023571698700860),(1126,16246161098813),(1128,7892865466310696),(1130,7894102416891962),(1131,30108877352),(1134,30249676976),(1135,6415534132065844),(1142,11566118412328),(1145,109209),(1151,7048438648984080),(1152,11564224913960),(1156,1025597568283200200196),(1158,11976547795505),(1160,12393708110520397),(1164,4040582103040015896),(1166,67224277),(1168,3573301278731210887),(1169,4040300628063305232),(1170,32945588436),(1172,67237076),(1173,8175853869495859),(1174,3665026206672904),(1181,27701354577),(1187,67233940),(1188,7892861425045535),(1189,15418974085172),(1191,5356836916051480),(1192,62214309),(1202,3464121347372760600),(1210,7048439722725912),(1212,11978433175174),(1221,6556272987504168),(1222,4187235592509399176),(1230,4041778371691050015),(1232,55405747),(1234,4088820295309897),(1235,15283959461550),(1236,3429010235613804040),(1237,6556820570914328),(1238,31457640107),(1239,15486488490641),(1240,65620629),(1242,49888915),(1243,3898195838092255880),(1250,7890111706458143),(1251,16385489084106),(1252,81556),(1256,62212757),(1260,75923),(1262,64345812),(1270,33611404939),(1275,16318115456154),(1278,25813917745),(1280,4439367835569164935),(1282,62766766),(1283,59089089),(1288,7472852002695198),(1296,3429292676421810229),(1299,26088128145),(1305,17211334433939),(1307,14179603914374),(1313,14250881662618),(1314,46472841),(1320,13354301989513),(1321,28639329439),(1323,2310106995448637972),(1326,31333114533),(1330,2143720790344961433736),(1331,3284535427239530535),(1332,61164181),(1342,12529525124648),(1345,4185791312452470920),(1346,6697905711297682),(1349,6132533095317009),(1354,28639306374),(1355,2310106167325256223),(1356,7895065823597152),(1365,15415752806417),(1367,524607676662008246438916),(1375,16452058947727),(1376,26887659145),(1377,7046786156089872),(1379,17694653262532),(1380,3840672102620681),(1382,34418823825),(1386,13218747862672),(1389,17281662946454),(1390,17622424167556),(1392,17622439926928),(1396,23376050819604),(1397,12806291751487),(1398,22962928639502),(1399,28502748312),(1400,16248989605436),(1401,4149797767585015945),(1404,1088140022896589839086230),(1405,4758338403674885124),(1412,28101927592),(1414,21380013195),(1423,4758337853920645636),(1424,13150294198927),(1426,17622435721897),(1430,4186143155366727732),(1431,30253334161),(1432,50953375),(1435,13150567358104),(1436,49888910),(1437,14524552131217),(1439,16864774805130),(1440,44124809),(1441,2180036227688785266697),(1442,78981),(1444,41757840),(1446,34418826897),(1447,25683385492),(1448,26079998609),(1450,2996169743511343652),(1455,12803066872378),(1458,56732325),(1459,17210121224858),(1461,13352958760068),(1462,4421704248386204309),(1463,7892865466263592),(1464,25010984591),(1469,2273100658525699920039),(1473,108184),(1476,3068292482136298511),(1478,28639834772),(1481,7894104565923903),(1484,27701330513),(1486,21381067406),(1497,58818689),(1499,3176526907431739439),(1505,8354456611933320),(1510,8178123507044393),(1511,12117488454693),(1512,13834962094557700),(1515,60140233),(1516,31858449579),(1517,64309892),(1519,7858231926880297),(1521,6204154121833508),(1522,15347841293864),(1523,67233493),(1525,12668050688056),(1527,34418811537),(1528,34408586411),(1529,7048441743351945),(1531,29976777892),(1533,62740111),(1535,99984),(1536,30645766793),(1543,9020485780458121),(1545,31733932196),(1546,8670639898832007),(1547,34408584842),(1548,15416550552110),(1549,30110450222),(1550,16448428265639),(1551,67204267),(1553,61174437),(1554,62496963),(1555,17615853013120),(1556,8847939646900418),(1559,3320497155124253221),(1560,4293417954743442986),(1562,6204151678650900),(1564,6204150064892424),(1566,3537026248799969317),(1567,15829951401609),(1568,67193476),(1569,131237),(1570,6697905711297685),(1571,9019453372170293),(1574,7894513926301720),(1575,15352406820944),(1580,73863),(1581,3176525669672703001),(1582,9714466960714244),(1583,81541),(1584,27831131807),(1585,14179603914377),(1587,13219822910619),(1588,61164169),(1589,14320679858833),(1590,10281059184822788),(1591,8601228251555948),(1602,56732293),(1605,13285581990033),(1606,58565264),(1610,20081801185813),(1611,24870728329),(1612,11565311006345),(1613,16791456991765),(1617,16791486146613),(1619,2143576213353649967630),(1620,31602362568),(1622,59091664),(1629,4186036773160776233),(1631,16383070510219),(1637,4265433515727416),(1638,4185614698131509797),(1639,4404040383354446901),(1642,14594482986665),(1644,59081369),(1647,25012299413),(1649,1921998196476869644842),(1652,7047339137067017),(1654,62490254),(1661,1876493624525727752),(1662,62741675),(1665,8177645703238280),(1666,9023509438744704),(1677,34418827417),(1679,8174883871946800),(1680,2365369278208000687145),(1681,8316178224148529),(1685,13352152929414),(1686,67233995),(1687,4151347050742374042),(1688,55918233),(1690,27296102066),(1710,8389301824462990),(1722,4185333223974271023),(1723,59060865),(1726,13288006313114),(1730,32132915855),(1735,3752770632618889767),(1736,16106311734922),(1738,31863707274),(1744,9023439911321660),(1748,27026076295),(1749,17618139181215),(1750,13288005787801),(1751,26088928927),(1752,30254925972),(1753,16656067552917),(1763,26745981390345),(1765,3176308505523016201),(1768,4293630996130062383),(1769,8354669894144648),(1773,1755653242558547256356),(1787,6697148184820784),(1795,1764984912863398545544),(1800,8386548874665013),(1801,14320815146638),(1802,14169252599860),(1805,13288408702609),(1809,12184728448145),(1819,16386971770940),(1823,7825387378531499),(1838,9023990740877365),(1842,4259643996797225020),(1844,4185791242926367368),(1848,15966585571432),(1850,59091621),(1861,2310108439505037849),(1862,11565292331529),(1863,46484105),(1882,13765133521438),(1893,16243344099390),(1895,27824829063),(1899,13837355266710),(1906,2996169743513440806),(1912,32124524170),(1913,14663336681119),(1918,25549692993),(1919,1921997983236976035849),(1924,26749511816),(1936,32132142730),(1942,8636469107268169),(1947,17618139181239),(1952,4185541234463371824),(1953,4168023892954000530),(1954,17209720673429),(1955,14868143214727),(1960,4257672150975017525),(1961,8530729333014657),(1962,16041757712521),(1963,26218151569),(1964,8316592448919611),(1966,9055672137183280),(1967,8174890991505956),(1968,32124526239),(1970,6768205733112977),(1971,16449771217039),(1972,32808217284),(1973,59091649),(1974,24740186777),(1975,2124984934220448483464),(1983,14869359047304),(1984,16799273928842),(1989,61180553),(1990,6839055918899846),(1992,5005534751367688),(1994,6202225922679304),(1997,30106255456),(2029,9023440718200892),(2030,51216542),(2032,33737496202),(2033,30098374687),(2034,7894105623395871),(2042,32140284584),(2047,23800393865),(2054,32528492181),(2055,59853461),(2056,61688469),(2057,33612735627),(2058,61165733),(2061,5588725115503012374),(2062,25550470806),(2063,121575),(2064,32944540872),(2065,64084155),(2066,15489718391438),(2067,16383207117454),(2068,41757838),(2069,213845),(2072,26078940292),(2073,16455554409626),(2075,64326293),(2077,8424900260371610),(2079,33734350474),(2080,3447165995216348298),(2081,22860613667),(2082,59093185),(2084,7894105629704243),(2085,13765129299998),(2086,7047752523725848),(2087,59085457),(2090,63530651),(2092,32943220915),(2094,10351220562611727),(2095,24206461151824),(2096,25012299429),(2097,31855302282),(2098,64309909),(2100,32529540757),(2101,32932193957),(2102,53310635),(2105,199463),(2107,32932193938),(2109,8177095005516424),(2110,14937676148390),(2111,32932193941),(2112,61437099),(2113,28102442641),(2114,62212740),(2117,16455287541928),(2119,64334021),(2120,31332585639),(2125,25145463962),(2127,6486041818647176),(2128,62773993),(2129,32805857988),(2130,30117241423),(2131,595841864647956746922434186),(2134,31319215759),(2135,62223531),(2137,67233979),(2139,48848043),(2142,25816292495),(2143,13766475698740),(2144,124653),(2145,25684173479),(2147,15828877659787),(2149,32931145362),(2150,67233947),(2151,2273370874297187904661),(2152,13352152932998),(2154,49903274),(2156,62245035),(2160,13288006053552),(2162,25543128217),(2163,37822084),(2165,62773988),(2167,24206461153357),(2168,37819529),(2173,193365),(2174,13837351070865),(2176,16039740007049),(2179,67224217),(2181,4402421487757457456),(2184,2364142396675182580260),(2188,67224280),(2190,64084123),(2191,33749059778),(2193,4421141779874664584),(2195,33200091796),(2199,28639313553),(2200,11565311005318),(2201,7472853366680201),(2205,3897946378871049348),(2207,49888921),(2210,14645507925258320),(2211,1182342260393806694420),(2212,14321487261326),(2213,14321487286926),(2214,26883465353),(2215,7047339814490758),(2216,17209720643716),(2218,34420935848),(2220,48053902),(2221,59089097),(2223,6203733590430247),(2224,59871429),(2225,4619860497108357181),(2226,14252095660689),(2228,4187236623983911048),(2229,6836302568296580),(2231,41759374),(2234,12667106699409),(2235,26077105284),(2236,6837815472627332),(2237,44900484),(2240,55677125),(2241,6977933679333511),(2243,14866129954951),(2244,14868151087752),(2245,16383207118025),(2246,8706511870202504),(2249,67226309),(2250,27824827531),(2253,16036109831813),(2254,8812267649719962),(2257,32946903764),(2259,8530729728574633),(2260,3753896878680609340),(2262,75408),(2263,32528492176),(2265,67228389),(2266,6837538849098884),(2268,9020486857875631),(2269,7047339142091398),(2270,27025822361),(2271,128660),(2273,4185825808144715817),(2274,55937177),(2275,6556819497713168),(2280,25952075406),(2281,25550480538),(2284,4263160532183048),(2286,7892177464115252),(2287,30098649652),(2288,8316179862050872),(2290,10464713271327),(2291,20438893087),(2292,58786356),(2293,10873808906265),(2294,166665),(2296,48062111),(2297,31856088719),(2300,7258857692533897),(2301,10351427123695119),(2302,14177456430726),(2303,10351839440555526),(2304,4757809466641222660),(2306,20218434833935),(2307,58531465),(2309,6768202486939191),(2310,10351839440555529),(2312,67485376),(2313,8385998717784711),(2314,2208608547120529364110),(2315,16037454356617),(2316,62247592),(2317,31860293291),(2318,14321486208139),(2319,6556063871077508),(2320,3031988538779652126),(2321,5922471102452356),(2322,10386268703705604),(2323,10878103862289),(2324,6556819497172496),(2325,10878116217374),(2326,15352405205029),(2327,15352405248080),(2329,31865277060),(2330,62236869),(2334,67229851),(2335,14320680120977),(2337,67229883),(2339,6697904767574148),(2341,59088585),(2343,11267803901883960),(2345,64072345),(2350,16383070527115),(2351,14868013200017),(2355,55939225),(2360,28368253588),(2361,8317004495751216),(2367,24206461147721),(2371,12804817228932),(2372,2254762350482360162346),(2373,8315216172996622),(2375,8601227446249580),(2377,28494606482),(2378,16385489084046),(2379,14663325914246),(2380,11978433175173),(2382,3897948511188619396),(2391,3627732533548225668),(2393,13838693247121),(2394,32805046932),(2395,8389301556027534),(2396,7048441742037636),(2397,27824827537),(2398,5569039427451929),(2403,14937676148402),(2405,16933634019990),(2416,31869741716),(2421,2180901626364667392041),(2423,5921439236297348),(2424,8248633055847050)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s29952,get4 s29952 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s29952 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x56897663a9963e60797663a995a213684e258f81d204b840a1e8a1d630397ae8a680f654a44db58f95a25d984da3a9563f5688ea6074812e58f96a741684e558fccfa3c08c96351913a3438dea25655a30748ea65d9862604b94c333e94c1531df6e68789527d54da75318da63669e21531de1e3679f6d0d5d7320d54ea704b81d27fa91ae3a992a22354ea75d98cfa3a9862e530e03e3524ea746b9fea4a88ea637b905f01781765ff98b2818992e64c4faf0c998cd3aac8da2379c253a3cd063a341d304b81d2341a15e3a3cd26319a165327c0268dd49772808169211c156878460b1829e2a35a9e21182cd7a3679f85086d05a04b41d304b905a0749766086860a21188ce1e5822a139840a5f3912604b8232612a03e54a97ee44e80aa60a484715185e660d460b211821a60d95a2182895b25d92ad211d76608685e22158846074895a327840a1e887665f3866a26c91aa4178e7219296a5327d766233821b0748c9e18c862a0868e7d327cc9e5d08c9e3eb983535dcd9a35d9f852d0daba2d08ba23a34c9f07486265d94b433498d026ae421b08b8fad07bd4c239c94c5074d1ae074830607b82462d08d763699e2907bc1d20c1805e235976604b8ff207b88d60c197be1968efa58f8c9e2d08eaa5f498926418a2a08641ef909916207b563f1968ce626586cd285ce724f3497739c92b1074c12e90c8dee0748ea507bc05e17985e2215a426053958297781ee25d8a162e9992e23355a37339d2a15b9e292d0de1e6c79cf9235d5a2733a2be78843072358b4273342fb02882fa1e6830626f5217318a121412cca28aa454f1539ba1326cc9a6fa99de11d9e213dbc4ae2334f3732aa18e3db4d8f0138c4258f97a23ae44db13688cd343df2a3cd82066ab4d0b0889f71029cece3ad409f02780a5151c5465db48d72d0904a6fa48c3371a0aa0d343df5be9f823579f8504bc3de03788d604b86325d9412f04b80725ff98b281888c239a48d73a6812f04b8d8e3428d8e0f78d0e0928a8e2a4984204b80de23584a648597125becd6a3609f91235cd8e0f788d63434d8f0f78d0e0928a8e2a4891a04b85a61689aba92e96f9343c12e0f780de5ee9852363a15a1298d0d342ccaa34257bb16998515aac242017a571342ce623428d49343cc961fb8d4a4518d0e8a5a1155a5dd5a7bb852a70b521724689828bda16e26e88fa94c840a6d5412f61080de0f7a48639a8e6291e8e3e38ea102485824a04b8a9224d96aa10d97fe5d08a9a8d396965c497ba3608c8a760856a82e8f4a3e8983233256ab0f780de6108e6238f921639aa47a04b88d5485d8523638c968aa862635248d7092863904bc24a2a38a9224680de18998b223591ae37b8ea6017812e5b6834d235c24a5ff8a8e2a4891a235a4ba5aa418f063a14d2dfca6e2df502b40a9dca739502b485844240a9c2d485d97210f9a01363d2163638d9a7e058536149f763579f71614cd763639f91610d76603752177dc8d827db4ea74858ea67ba843e71657eb718852a761574b5fa9f5a2559a19159c5665d257eb250894668857bb30c8c3e71757135c49f815e4df6e715847668745675e49a961599aa55e4c57e15c9cc15e2d972689852a66e577f5dc9c121a09b0d5dcc67e1ab9b455d2dace73c856a75c4ea73a992155d0d8b205392f262f8175364cd927dc57375cd9c5a65c848670b57375cd846e11c9a215cddeea11d9a015cadf8675f857a6b6571f0818216010565375c9c4e14a9f453a9c45a1119c2d37bd65237b442310884260098ea52a6ca9a7405713716852a75f5653594844611799715becba65aad68a05d56976b7966b6a0852a6a956537169a221109cfd485dcfe6e784727394faf3eb9d06730857a6a54faf4858fae15b9ae1485dd861619aa5405dc5214a9d75364dd7a14a9c552a6db9e14a9cc1235ce3a8d99851230e0ca0d343df36480de2308a9a0f78a9a3988e3a39a9e262358d827884a9b5d98a9a4859015412c4426774adb412a0422b6562308899dd405e4862a68d127324d9323080de40583de39a8e6238e90162358d91571c52275648d731d8d0a32584c61329852351a04223590aa56cc8ce5d95017405a36636450179218a9a3988d0a73285c638e8e6a2329015568d5a210e845271655a36e7846a73f554b7a69c561a59b71364cd923679f81063cbd206352735b5a051151d2726a985466a5530b17688c949cc54a5c4521717188c945bc95258f511b019a4453fccff223350732bf8a2d40be20e2f9813d405cdfa48e97653cdc21e7c843df01c83de39a454f618854e1529ae134dc5367e0498f028805e091898d326cc9a65c84827164c9b11a84666884b435aa846610e99a12ccc2267dc4acb12a88cd25cc55a8ff496f3218c8e73f491f24d89463179f5d23bce467f048c303788c223b42e70b998b923bde263579e29230cd9235e9f911c6c852230441f088a401093c59a67e423b0bfa2ed074c24218e864652288ae17c41370268239) (ReplayFast.packedGroup 6 0x306ce6e07c80223088c2600d8c1a3039ea65a68175229d45622788a67bb5457789889a782545314f9c094ced33a7ed9d4a14b9e7950dc8a243054171a4940b2279e0d501d406776889e79f5407229889a77753db5ad96ae23996b1209d59e51c88265ae481b206881650453cb33ba5694f1c85a40e9a5d1bbc1c61bb44ff13f8eb14dad36a43a96714ecce4234b539f70c86be7c252e717d92e645c538b14e852275f9d8a3859d594cedfb6147853a775530b6d0930a72d852e6f7530b149853e77552174859e4e7988d6279952174858d8635b9e71485d216794517345c8d7e365a00d4b9cd723689ff54b6c52e69d527b1658639473e16e3fe50d7058909681f8bad318da4677d41fb31881f907bc1ee4824f7b473905250143eb0af83ea1cb4f37593938a50c41af07281ad2dfcb7e3de90d649e46a70788f361a9867a6c152d7570940d48bd22e52c52cb1a49dd91d8cc4e6d743530d4837e1d852c72db80fe69550c70cc87f53a8d1b60e392cd32bd0c658c475f5dd978e5d68cae556474b1d7876e1d294551d7d4161d79435145cea214552c33619e214add13666f86b503fc0fe7a352ab49391f220d921d20bc82e51a882e5658836599529f72a9f2611b9a6d2c9cafe2c983194a4cbb62ec9769256c95a47ca44e52c495b256838e7f1837e285495b8f3895a4aa518b462924750c964e58aa3be031518b50e838e48f495b256924647a48335ba933a51a466766f93b2199482f20b945220c958920bc82e4624e0710d8e053cfc38e50d49272888a262498f3d285ca164f2527f1d893cd48cd3c648c92d5498d2924fa524385f94ea330961d381ccc6381522f39c94b5489cb72339412f29c812d47fd1fe56152173569e5547bce725bc4f6f2f5a3d13b8d83e6134eab2988a4a4e74a6b29a8ee13a7cafa3db498f126921525fc4aa263406b01a897d369cb3a3a746ef3aa86ed1d1ca3636941d308381d1050c1421d14b7f0808b7d04ccaaa04c4f371a897710b4c2d249045bf16f8f35446c4a25aa449712591190c4c22a0c447172c78715412c24608a8eaa41251d391f98d5470c4a257951a75e797c5112c43611250eb07981f28bc4e4b392a33903dc0f678c50c339b80f5412c172412508f0e094913fcc3923fc504b05b9271410d2ce0e493713fcc39e4b04f8717f860e52f4b472cd8b45241c9065834f6f2bd831e3b993d9369c8e62ee8da50b9c0460b94cb332c9381369c916410495f0b7895d35dc7261794cb339d93cd286d5d62864caf33099f532ac1768a8814e2c4a051293e42a17a4017005802e29340172938c9e005809a49c47634a792dd1d1c7621d14ca754880124f54b432dba3111d5d6d61d5460b182972d2b2cc066544ac75c3801251d4a1f4f5837e4b94a1b905967926fc3964a0470b0e08709258d3260e5922d208c82247483964af48230e0838a469473320892251c6c5ae1cb470b0e591f1182c73252045cf4b292c5153c38252d44db4308be10f9c3960e292b50d9c3660e5838a4b64367470838247b40d30d980ca03493950d9d27e03591c1086dfda721852a76941ef7469535074c08a3d8412f2989261037c0de03dc0f607b812e07485a285e412f07481ee03d85a204b822e18e412f07481ee03d85a202b849e18c812e4bc8852231412f07b80f6074812e16880ae80f843107bc0f607b81d25d988ce1c288c907bc0f607b84aa56c401f007806e66741ef5d980f607b81d202b821a0f992f2136879610c8cae32c8c1a1028a9e2f4946e053812e423854e2a48a1e69688ca0d98f5e2b19391153e5962d8990a5b544db1c684890f9d766074823203d88ce12b8da50bed74a53141ef5d980f607485ce23241d303d83e60be84a207b81d218e43e707b81d20f9863a18243e707b81d203d812e0be84a64238b423ac940a60d42fb0be81ee329812d0bed0ea07bd76603d82fa16781d218981ee03d9ffe04b83e61e688c507bc2fa07b812e18992a207491ae03d85a62d0854d0f9e03e62c842d0bed76628681ee07480f604b91ae0f980a24a8805e89884da95c8ff22dc89620bea37226f49632589891286d76603d8aca182c1d23438959136d8fa625846a60243e74a88c9907bc1ee04b86ea03d41ef5d980f61298f6d074c12e03d84da07483e632a824a0908f863ac92a2153940a07b454f35d97910f9c1d218b9765074c12e0748eb203d83e6286854d074c4da03d904a074860932accaa33e85a63524e7f32a85d235244db03d812e13684a618c862a0928eb24c28e7e502d72a35d8d6a7dd530b136862a43ac0f6423812d3c0d9ba14699713a9c04e43a44db04b80f613683e62868ca73ac854f1539835286ccfa32a91463058c29136d76603d81d267684067c688cd074c0f617488ca5d9418f08a98c504cc32a2eb40f73a9812e0748cfa5d995a203d84da5028f021fb8d4a2868c1a329813208a96a504cc14e23387a2102905a2a784e6026805e04c8b6206344db03d95a25d9930a07440f7)) (q (ReplayFast.packedGroup 6 0x553805654d99b201591ae062953d09dd9b2008841601582765a893e9105c05609d99b246b87750f2c0225a842772d2875238082da220820239c87362ec8cce52b8de229a909e09d99963dca0562ad8416201864a54b86ca0e983ca3f08f11105ce721cd94ae09b8e021d48bb229a805642d841653f473741f80565534417008907e1b4805605b81729598c1a09b841652b95011c5c51e9444713798871278245cb6589b921159bb908ec53e08e9a0e10f99ad08ec46e1109ced015c21a172823a39b805666c80de20187161e69e6e1b0471739b80de201862e05ba0c61b0833242d93b284d45cb08e8e6e17280de086880639ba4861b0d1ee5bb45cb6bb823915cc5261d544277ba842671644631189ca21499dc5118c53e14b9bcd109c46e688423b0088572118805618b843608b824a3a685ca22e88b62d4830a01b816e474828a8b59a5694e8ce62bf823a02f84261cda0d283b8dce4454427109983a80f9c6d172da36037457310d8e9a015824a4748022015822e1728572118843649083c6201817205b92721b08cea08e88ae22e9a420d69a9108ec056118862e08e96765e688b64d346c33818cc25b045cb10d8ce6015824a4744573015862e10d85721728e9a72a45cb0f0853e8b18eb28044573118805618b843622e9eda15c852614f85ca11ba5d63ac9d61172da663ac99c915cc02201588b611888ba0c2806e06a84367b6979a0928bc259d822e18b82026609c3a71c9a8a723835a1d2a3122d9816e8c0831e7219bce25185723de44630908055108c42211c985d108db9e1169c2d09fccc232f975108ed29e08e847211d9a1108ee222712405710d846208e87d6015879a0558416144423b10d85ca008846209f80f204282390cec4227168d36788427f09f8c9a0ce8423108853214f9e61108dca214e9bf90cec27e0158bda118879a10d842216d9d960ce8b561b0924233a83c60d69a7a12099391b0c02211880562f6879a10d8efe09f815695996da7c0427f01584621e684168574057118879a10d8e9a5fb8ffa90c80563bf86c2326827e860a03e086871610b83c600a97f2383866e2cb9be20c0868e6c046c31e6843680f987d09fdce2120846a32681231479961015c4363a68ffa90c9ce2469845210d84623a691a68218ffa1e682da7388bda111a2be04882fe23795826ec91026c086c269e9bf21a38056319809205288d26f8a196371825637e8aae09f446310d9eda11852477829246798528714b9d31491c45a736446322f84364918ffa0559b223018c12336846216d842621091cd491c21a2338e5a22f91361ada1826d950ef7199cb214e9c051b0c6c26fa509b543951a06295113c2cf0a5204c7b510939e1aa86a271e475711b99c9197c0221d5457715d985a19797d909acc7a09a45bf15c9bba15f858a6e685be710508719f94cd41cd1aa2018f6f8eea3ca95e92bd3c3c46e6734ee350983864c94dc320e8f9a3b6428331e81768a880320a04caf60498162eb4a5313d983503bc0ee32b8a4a294928932bc0ee4a18a725d74c4f88c90724b544db08b824a1364c2745a8be11a9c6a65df4c0f7249c9a3969c9d02bc02210c802602b9271270c022598490f008a369237c12204796824908ce673848db3908ee5086c4ee05c816e08687a21e683d210588da18b8f6e3b888de857851241f93ba7c048db03a821a1e681721e883d210584ee05b850623688de2438bd609291d2303490f21f88c9237c02213b821a05c87a20f488da22e8e5a929a46a90c9ce24908b72048936e26948db3db88d9105d0b60cc8e4234b9af9086c02205b817203a84ee41f88de306890e270821a18c991604788be695a53a00b87922be840e105831e21f9ede2fdccee811421b13b817241f88de05b8c1a24389c2086a16e14393ba811421b0089eda13b817241f88de05b8c1a24389c233992428c08e6e03a8ffa08685f622d9676090824a08b94220c28b528b5a53a0a29a562be8afe4d3a306308873660e917e5cc8bf64269fad308e0fe421a0d1243c16e2f588ce18c8c2292197e23db890d308e0c63034c1b008a55d303e10a33992428f48ae78b19f8d270cae605b88de05c8e522704bf757a941a5588f0e57b49c30089676090824a08ba03e0c2a53a0d28afa2bf916a4fb89c23528a292b9c02205b88de831817284288ce394a03e0aca1fa44e9ce2490811e7b748df05b862e2b988de2334ae72b9862e41f8bf67b68ffa59f9f012fdc02218b99160479a56101802d237c02270d862e05c8e52842a43680f82b287e913a7388bf649044ef13b80ea49144ef8838e6e03a81f332b965500ed62658e81ce50a40370088b6e2f8a37e05c82460ac830d00bc4ee53484dd008cc0e00881f20f8802e00e8c4e00da43e3068c225ff8dc234988db3fe88ba4c241f307c9fb91c4ce1679d41f330681f200888de00e88da00d8c0e00b8c4e5ff965e0719eae28b90ee1c4a43e8758e864ce471307c88de23681e61c4490f2439309) (ReplayFast.packedGroup 6 0x3de52eb2508956670852665e52e75a592e66ee853e75952e7149852e70f519b46697f2608853a601519b466853214f98ad466d8fe14d989142fd19a01498fe14a980527cd5ca50480c627c4f333cc90bd4b1d2c679444238e184224b9823a11784866e652e708ea38665b845a657529f4b992ea4a799654bac53614e99714b9d9ee661853268952c714f9bf54a7c53e677423713582361904ddf33d814a37741930238f66064528b62898a62eb4da73258da549cc27203952531309681485c9fe7904f5f0ba959138bc2f60c08f5d1a7c69e38b51ef0a4864e5008b551a7d1ee71e869e70551ef1b186967ad4e2f6d29b121a69b8904bc12e2988e2d04bc12e5c24f073c197093fccff251a51af100862a17951a70e791a50b0e5760b08ccd469c39a48a4b4f2cd8b4e4cb4f7b4698f7a78f851e7664f7b14e8f79469df4675c8522785518715488cd45cd2164b98d8a45c4863430990d1e6c86221783262f48e4242d87f65c18d2e71fa1350afc2be1e6828a7a183ea57ca58e44ecc22860a0d10aec2ba062512b20186c1076c326872a2de4e481da21b51238c98df67b441b306c917d445d16a26950b380f9139427c7522fa506791e9e5a86650534309ef93a3c05e01b9a260b79b79178d83e3a3a485142c50a1785037148851a7d1905a713501385b9d29401dfca0e3a4512cbe2de89f802e2159741076c1da19347f70cc90b639087f68e98eb20d1a04525de2de69882b60c98bd20d78b6e401915a2cb8976372a135401d34284d8eb281193ba2604fbb586803d38ac05238a851e146980538ad89214997f134ddf020558ff92abce5a34d40372db8bca0d3939242da37e2e78aae0af830e00d805e8a84d373fe93ba8404aaf21c90061e8d392286464b73c9a167ce9f4245d9f45154c4b613184c212487a210287661e58f8a8308aae73a988639b88b2404855234d93ca5b293a201ea0220a38afe2c18b62840864a82490b238a838640d464b3ee864a46a887e02f81be08c81ae1fb9c6d3eed0523ee83867cd4fbb4cf8fba4d1505350f94463eeccba49545537779e927a599f27379e9e3a985526e38fb9404c4b613084c61e8840a1d9879662188b2124a0c234d93ca2019012147853a83293a2808a102755869277450135b28b062bf9cea4f293a201ea01e0a391aa21f80be06b8232451921538ad6ea2708e29401dd968579bed3fae3d63cd4f833fa83864019d6a3e050076fb85fe35c93fe2019f493fae09a4d59bee17f931232e93053f4ce523968e8222e8e6e80f8b9e2e483260d28fd2444840a91a92a219699467388f364908fea00b943a0e190034b88cbe4cd4feb8a8805e4c68f6d3f4e18282a40573a693921ad94e64f496de015838e47d4fc335a9c013dfc06e8a84e177bb8e167e04f7b14b9d2d3b8cf7a3b89e613dec51e14e9dc51c4c7123de852e3899e8277d4f7b7519d263859d393dcc52e66d4f1318e88bd3bdd3de0e192ed3b8c52e74e4e73091993205d4c770d392a20f58c7688e4a5329486c1391c4569064e373019359381d0c27e64e037dc9c5614d9e1d373ca623b84da734482a5008c0224f14d3700894a5334c0224b14ccf008912130ac02289741d700881d5077c02207748ef00888ed306c02249c4b670089065043c0220434b57008a53906cc02206c4b3f00890012cec0225b542b300882b10d0c0220d04aeb00890112adc0223df4a9700894a129ac02233449af00891291cec0221ce42630088261257c0228b54917008a52d0b1c0220b148df008944d21fc02254a41ab00881a91f6c02226b47770089de51d5c0228d34753008a1051d1c0228bb4737008a2751b2c02288f464f0089a55105c02281842ef0088e450a9c02230a403f008803d09dc6ca09d977632e8416526802e4eb82a67b5976a50387da28c8a7e54f9762035877e0bb827258c42771b28d221cd874a3f4874632e8da6245802e19382764ed464f1b28d221cd874a3f4874632e8da62458b3e035864e39b969a1f69545193cd221d28fd232e8da62ba864d1d1c6ca34887361d28fd2239802e4f387461d488e62ce8a5a348895e42e474739b969a5e087462458d6a36947537b5a09e8c0940e3a087da29f8ce65508cc27f7474b3f889d11cdded65e386ca105a09e7b58bca2f5802e32e93c252a82a60318e6e88c8bea5a687da2bd977a339954e3fd80d618396e63bd95be18b824667a46cb8279ed65d3a09e5cf940e29fa09e5d18d222f28e828228af63fda09e5038a321059ed65b1948e0c886ca38d92511b2cbba2a589d5105e08a5038b0608ca05109dca7e503421b68c8d6a688411f4ba939633092f500bc0561e8811e18c991600b821a09d8406062427700880561e8863222f811e1e499160a4900605b887e94e8e420cc8afa34b9185086c0561e88632047991600b840e062c02286840570628056556418b086802209d907e01599b205b817206290529598c1a53c94f609b87423788e722ec94fa3fa418b41f8056))) (q (q (ReplayFast.packedGroup 6 0x18b8b7d104c62690c43db189a43218b81460b2862622d88ba26c8cbe8e1993239e8e321df878a1d04147189862e22d88ba05183da4a885f63028c663a08e3210445f7051a1b218981464a883da18b88b622ea1823a08e5a86a841345e89c23db418311c870653793d247d81826a643db05182ca22d88ba39b8e82396a4a618983da18b84128608e3245e441389f91a634785f63cd84124a48d2a36b908240fa0be28d8bbd0f6d12e0f68309051cb1a051442f10b9c3e1119ced1a8dc8e14f9fe5172dfc22eb44232c48b0a2aa93050bccafe2c180bd051c1460b2862618b88b622e82f221184221f58e32840445b469a2f50bcce8205188b622e8596189862e8bd91a60bc442f11684726ea8d5a6eb41473a0814636443f311684726ea431b46f965108ee51659a853e10b41a706992e5051c8ba4b982ca189862e2a389de051a1ce52281e646991a2069d02a08e89ba172845614b9ba9051c62e62c88ba4b982ca18988b659c8146468a2620c6902a14b853e172414718b88ba4b982ca189854222d91a605d814606983f21a89d7214a9c4d1a8d6721a89b9e6a086de0d68d2238c83ea51246a314a9aa6730835a10f8d224f743f31f7a5167179d020d6843e1b780922d783ed069c2da22e92e60b2854222d888246f81a61a8852614f9cc610f83f1069c8b646f862e22e91a605d814659c92e60b28542220842e0d68d3e6ea9bd21b780921f18dc20694d3f3488e32518880650942cb18b88ba16385a616882ca3a08d3e3a891a605d815a95b9aba3c3c0ee364cd923c3852e14f9bc93c3ddb61499c913a8cd3e18988ba7b64d3f2c68e820b285a2163862618b88b622e8e6e4b99ffe59c91a20c68d2226c877e3a892310c6c7de34f831a1498f0d34fd78a11b9c5d2c6c07218983d10c6c42e0d689ba0ba831926ed96214b998510bd2da945431b081919d0bcd67246842cb26e85a2189862e22d88ba4a8a03e62c8e8239486ea0b2842e0bc973646891a60c687922bea2a10bce03e7ff911a04582f12c3ce523df49bb26e8b0e22e9b522dc862618b88b6469a03e0c6842e0bcc2f24704b0f4468b0d0f6cc6e01e83d92c3c9ba22e830a1e4862618b806e80f8176394831a2bea0250bce18238c8176394828a0bc86722c342f30bc828a80986722c6431b1e4831a2d49efe2c796f526ece8226e42cb8e883760b2842d26ec62e26e858e22da1aa41c49bb16888ff22d96711d0dd627ba85264a89c39061ce82262818623f88c609da2322f98bea4838afe2a287424b948ff48e840a26288ae09d863a2f9a20e2fa88fe3398a8a495859a34f89ba3498c6686689f9495c2762fa8be62a2923a1028ce688c8afe262863a22b88fe883a4ba05d806e0d38ba628b927a26ea1828d1a199476d2566669bb526ec27626e8461262ce822338e8288c8bea592898a09d8e8288c8b062bf88ca2faa20e2f98a8a5a4874273889bb32f91d91d0d2d64d685c617089b9061c74206191b923fd67223f9391061ce8206152bb7739f921499cad1dcc07e1dc92b94b5d1fe85b47df46f9f45061c2761f7417f05f949e061941148dcd0248d47df1d0920e1f752373ed9a59483e23223192d62bd8afe3868ee628b91b316a97413b9e1d616b91453a7c5aa4bc4e1b2f28ba2384cba6242cf7e0d347df1d087de1898be62318ce6164846238693091f7c7421f78909059d0961f881651f7e2321f788c5242d30a62c8e1a384a2322f9a20e48e8b065a492f21188e9e242a51e14b853e6f64e9f8a6a3025e282ea3a7a5167d7820646c4e9f34893ad118c4625c447df42e87de3a749fb27e834d059d0963b981661414f3f3cf964d473c7f214c9bc146fd1be14b852671d51bf6f0853e766483701f91be506883657351a7017806e0c250378078c0a80650135ec91cd3f9d3d20e192e12d2c8da3984a372d2964527dc0c6583438f2f5838e4a5489f48d888227d929517ec16a6ca8ff9136c5fa20084f6404439b4cc838250c438f03a8bd6469989901fc39a483807e4bf802e55980ea4fd838e0e495790e3c07e4bf8bd613b407f0e3957a0e6920e01f8276559407f0e3957a0e6920e827956a55b8fe630a9392136965e1d4957601f9572239a35228d889e7914fe70e093f5274d5d23f989d10e6c39a4fd80ea4e492fe0988b8640d439b0e6838a5598e824d58399392ce2a41693190e6d57a0e68e494d5e20e54551ff0cc90bb0d3908701ba2f540dc396559438f0e3839e5594e4b0e392fe03a95660e493f50e3c38e4fd8b86270438f0e38386483802e4bf4dcb62ca2611fcc51e40d470710f90851a0c43647f401f01c801d198ca3642e42e71a082e508fc07208f42ef1c18dc9042c85a0bb87f239286620a940f304280f2105818a0d3534f37182a546dc4162eb4d8f1138d8d46cd2a646d88e646c53476758bca149a2a201c99914d0d40a7bd533f21e98894cdd872659531b014931a147852e62b531b624852263f5313650852e64f530702f803d4bdca1a) (ReplayFast.packedGroup 6 0x109c8be01e88c50dcce5a2338c6634984260d38ba62e790b64e4837239688c6319a1d6395842a62ca2a23a791a63139072037442b30484260d3832a0cb8ba639688c690d8c668758dd23478632090824a08b817209d8e9a0378a2610a8cde0d5842e1499dc276c8d6a76e442f3039c8e35a9c9510acc1210a8b6291a87d6268442b19689a9109c37239688c690d8c668758e5601b834a832a06e3ed8d024fb96ce45a8b0a21880521498426090824a8b2899e0d59811109e1ce0519aba60443733968e563198b920d3936281b8d262f38b162f28bd22be88c690d8c120548632090824a00b899e337835664799260dc922d054cbce2e48b8a2f280ee64698f232b852661941171218979021c086396802b01e815204591a6021802a38a97ee103ce528a841533a0807a045808600a8e2a5fb8b0e10b411701e80865fb8e2a00a8b0e045405726c8cbe468402b01e816e09d802e38a97ee0218e6e015834a4fb815222c8d26394a1aa3158bae73885fa00a82324858a7a17a84121d987963e09f3500ace6e00b827601e8056054808605b97ee38a834a3948bae17e93ee3498c5673888b286aa18205c881e00a887e834840a06f8da232f93ce3fa83c67019bea1a49be10afc2be32f94950afc38632f93a906fd2622988ef500ac02a06f825245f80a217794c1054c07a05b97ee0158e2a0d280863948bae17e93ee3498c56738a18222f97d609d802e39b9b662198f36373881e0918a7a5968372825405701e817209d802e0218e6e05488be1ada03e42d834e3cd8416373881e08c805642c865a041969e8508f4d015c07a05486b600b827639b8f36373881e09197d6738965a40080561df8fe9054c086045cfd20d340873fe807b054827618c802e01e811622d88ba090824a08b808642588da093a16e2608eb224987d681187f642d834a403a06e45a911e891979a0d597ca648408722da1aa05488ba22d811601e863209d8242092822e109842a0af802e021918e31ea43265d96dd021c8ba22d811601e815218c8276090824a08b842610a82be080931680fa182530a43245e840e0218741103c40e01f42bf00b92e60c68d9208e835a81182bd10ac426054822e09288ba22d827618c802e01e81163968e4e4b9831a364823a0d690c60afc2be2989725109c15208b88fd104c37233a440f3ab84761219c3216f9a7d0dcc11e0e1953209f9551021d976109a38615c842a6f39ca67239a8a02187c63d842bf4f792ce1df9495054c2be103815201e811622d84120dc8bce15994c2394858a28945670c68d9208e835a08591f1104c8b659c837304597410afc15222d82be10483260dc836d104c2be045841210381522f38e8201e88b622e98b24bc85f642f856615d45f75309aba162cb96384457762c92f20c6823a5c9835a9154567469a2a10afc8b62ea834e0988baa0d38116104840e3a0807a22d88ba3948e4e38e831a45e8f6e0af883510fc14e95b441310388b686a440f045a16e1d88156045a07e0548bce425a16e0cc911e0938e8222ea56e450860294c896a1e4829e42d417f2a38f0d054ce8201e811622d88ba3e496724b58152469806e2a380ee10f8d91054c41222d88ba04592d686a8f9259c8f123a0807a054834a0ca84162d9843e4b9831a08e817e26c90720d6840e159877110fce5a10bc6b63db441322d88ba04592d686a8f9259c87ee01e834e10499be05f8e5a10f92b601f88361cf417f0c6823a05f92a9104c34e22d88ba04592d686a8f9259c87ee3c48e8201e82be5c1842e1cb84a610f84621048f6e3569c2110fce523968f7e44d857601f442f44e834d104c31a08e92ba0d6858a50443732e98a020dc43f36d4864d0f6da66688852e67242cb02382ea1b7878222183ed01ed05a3a6863201e807262c874501ece9a12384ba22d88ba832807a0b2872e83e82667bf8f8a851829d0b2c2ca22d83da40d87e90f6c8b63a6807a18c83da87387d90f6c1160f683f23a0882d0fcce9a01e863287381760568e823a686320b288b604583f10f6ce9a12386320b2811622d88ba2f5807286a89c262ca1ce05d8416056834e8328e6638ea0d21cb83da0fcc3f245187850fcc1466ae9d927ec852e7cf43db2f590065af945a20a94110b2c1160b2437780e8d4e2ce42cb26081a73018785051ca3203ba04e2df41173a0862e22d814628c811603b81e652183762e9a291045ce82051862618b8116480953a2999205045cb1a05182ca189862e22d88ba04581a60f683f22618ce610f85f610482160d6842e29891e9069d27a069441328ca04e17d82160d6841110fdd1271d843e7c145f76b19a8e10f9a9d104d1e229291e90fccd6234883f2104842e6eb9c62115852e66288466f5442f16685b20c6823a085835a477441314a853e10f9d061669cc10fcd2e60fc859a14f9ef10fcd2e61669c41069d48a06943db361842e16683f24b941170f6814628c862e22e8e5a104a4a617d8b722f0811603ba46641345f7)) (q (ReplayFast.packedGroup 6 0x1bfc176392a02513fc33284d84fe8114623027867a03a82922dba20e39b835e2f5871e1c182822d583f21ad8efa5f992421129e6a18891f519ec09e0a491e62dba20e39b835e19e871e1c182822d583f23be97e656086fd1c7e04630846ff112955a1bf876a42642832f282811c1c09e0a48bca33482830568156392915a0a0467b02791364168706334814e0558e2619e86fd1c1deda44d46ff4d09e0e1bf9ac919ec67a2269dee1bf9abd027cb6e2f2834e938a24e0c291a602746ff084926d1bec8964d0447f38b847d1bbd14a2eb46cb21c83191b0c87a44c933e4bd460b8838e6e2f58609178d0b63908e3221685e11add41e27d95fd1a9d5fe57e934a581466b4dd8a3e4dc463b38092c614e853272446333a18e5d178cbce0a2806e0cc803e1c781561fe41db05381d907bc1ee17892820329399075c1d645f462f01ca1cd189c85a86a45f31be86fe17c46033909fc117dd78a26e853e14999cd178c1ee74680d647145bf4e68382523458b0128aa115ddada6a5931245d9ad115ce0463998a1a21c8e3e8408319159c31a86a8a1911fc92e8c1443f8e9859284d442f75b8526712442b5fa92b9109e48660b437714f852e70c90fe75743730e791c50dbe27e16aa2dd0c0c07a18f42ff30e8c3630c9fe10b8c4b61348c7d0afdf8227a9f5d078c6a607842b778699de78889ea733427f3448cfa3fe421b026803d027c09e10541eb0ad9d9e8ca864e4e4415374781521e480722a78aaa0a782e1061c7ca4f6415312d8b9e1ee834d051c61e1889519021d0c27e9407f58d805728f962900ac086015824a08b802a22e923618b88ae5308a26051827603785e286a81721f6802e18ca43201f80d3268a46a407892221f407f0d5841201f912a7fc4057051802a02188ae22e905a03480562bd8aa62e58b9a2e7a2320db90ba0d380de431805201ba0d2149a1ce5fe980e5e597c21f4835a08191d5034d05a2e38b9242e8151015c086034806e00aa35a22e95ba0348f7e3908e3a395806e05d81ea0d293ee00a808622e80de4168d260618c6a00a808622e80de060802a02188ba01ba2f64168ae600a808622b8262051827e01583028b441871d9a0d220186c272e40d38d6802a02188ba41690b64a380d25928766037a0ee20186c262340d3021802a22e928e319a1d60d38ba639590b68578146416a03e18e865a0af81862f98c4e88385a255680d244f821a4d18d6a0b7d98214999c90afc02a02188ba4a3a03e196834e860a0aa62c841601d8ba642d939200a808605188ba037863a319a1d685788ae416827e8b489a22dc9aba46a91a201585a2476427f00a808622e80de857905a2df8a9209f9dc21499c9d09fc8ba03781831b088068f4414700a808609084ce417408700a905a051834a06082fe02188ca90d97ee38a984e4fb8d263158c6609f98b28a78dca23d840909fdce20918d9a2074087051802a060834a01b905a22c80863ac8d06857815642e83760918e8222c8e6e0bfa182349a3a639489ca315826619b83425eb810e10682de0dc83c611f82be09f9ebd0afc3c61838a620af9bf90dcd2624be83864fc42df3cd8fe6373847d060c1460d2806e00a818222c80863ac8d0685790ba00ba182349a3a639489ca099866e0d08faa06b841a0bc408700a88b2051905a0988085060c2de00a81821d981460d2905a23280de90d81225fb8e2a61393ee3498c5673894ee2f6848211d8e7e3f042df0b78145060c14606082df3a0806e56e82768d64183416818200b97060b788ca037a436201984e1b097ee3fd42df060802e05b81460d2806e00a905a22c82620218eb2341a15e8e98e42272826634b86fe34989163ea81ae0bc4183051806e00a905a8bd818202188b20984183416814601ba2f638a81765fb815a61380de201915a1b041234cd8532048414705190b685741470dc8c66051805e41697ee38a8e5a395a2a208a82460d3940e2079236875832a2898b3e0d541470dc905a4e4808638a97ee0b78146395a2a201d90b6109a20e48e8181109cc6602180de41c971a49243734169392021928d0b7c02a416814600b82de613827628542df02188b223741832628be62fa8e1a5b393964ea93be28c9065051d05a00cc18205180320b781230489965060c1820dc82de61a437361c851a66e41836c382de65c414714c852662d40336c0851e6bf402b4168032109a4360dc97ee38a88ce394802a80993920c98f7e2eb87521bb9b2900cc42690d837280f88b648da166397a19a1b2834e31b8c5631a806e00c862e18c8242092822e05b802e09d94c22688a2630683561048ae62949db100cc4260dc88b6866834e01ba03e39786ca31a817600c81462cb9692273829d051c4260dc88b6866834e01ba1ce859a18280f8e5e1b28c6e45e8c5648da43606094c231381466ae807f8f4807e8019af615e9dc1060c8b6866834e01ba1ce05da16645e862616785ae2138c4e19a843e0519aba8f49ec67279ff20609f1d) (ReplayFast.packedGroup 6 0x6aa89de02380da3ada0e63b383ee25c81a20ab86e636a907a2bc46ef00b93991b2c07a00b868e7899a260ba847a17f939a3fe8d3a7d7804e760820225489467e090f280a849a08c8a867409ade277808e05280a703680a606646c375982ea67346ab7d7851e76a469f3e289a1188c56600a807a3fe869e6348246188469f01e802a3fe868622f856600b8e9a1aa8d221a786bb1a493a91aac53a3628d661488d9675f9d8675e849a63481fa31290a273099ba24d9aa63639d751a7c07a1a682ea3dc99dd1a6c07a1a3852e749456701e802a3fe8cee01e868622f8e8200a854e88e8e6638e834e6d986924ac86161128f3d153c56615346933fe80725ed909215c468f7bb95c67ae468701e802a3fe80721a1833215483d11a1c07a00a8ffa22c834e0d287ba1028796154828e542467b14799cd199d9ee0ba9e09188c60a3b8853a14b8d8674d460b1828d964b0460b7db8d8a78745e37898da27e045df7899f8235c9f9115cc712159938a1c58e15153ce261539e75159ce2614e851e774454f14b9d45116cc0642da1010d0cd863689e250bbc54e055845a371807a3969826466a0aa159826683f834601b9b661f99b5a87087020c783421bb84ce0bb892a86745672308459153c07a13fc02a3fe445b00a845913dce522eb44cf82a834e099a52511fd8de43b853e14d9e2d116c07a34d4407318847a6e543ff019a109003cdbe00343f348784f649743eb13386450ddc08e254804e03885fe6e38eb50c3cff251742f713486450a8c2a287d89d90b5c07a0ff42bb2b780124faa44232942830a09b4e1ae9c190a0c68e1a29b15051c09a02885de42285ed04acf0651d40ff6898d5e68a409f5d9809e39b80fe8838cb103fd76602780fe04a83964ac412b39b909e15340ff5cb809f39b8e765d9809e32e8be65bf409f0278dd24548d225d98e7639b80fe49ba09e48e8bea5bf972228c934903fd152348976639d8e6e48e8be65c88a5e5bf409f5d98e7639b8e5e39a8e3e390a15e3499152448a36631b972273897de49b8e765d98e6e88393862f9928e5bf826e0339259018c8263c2881627c40372db8036827a4ce05ba20e0f2835e29f809e2f2824608c81720928736257830e0d2806203f8b9a3938e427f0847e81d8d361ee84924d785e61b040ff2f2936239985fa3fe93ba2eb850e2c289661d687a9018ce526ca8bae39284223ac841a10187a900dc0fe8838bca00d834e0a4806204a90ba3fe412b3948145018c09e00d834e0bd828a47980620a480fe2db97b680893a21ee93620f8a046840879e38e8c0238395b604aa2de076ca1a21c8f7900dc34a0c983320768a1a3eb832a0cb91e603f809e2dba20e39b8bd61ea86668c3803e01c80362ab869e18486b5076c0fe027879e4fe8e9a0d2803503fc09e191879e18f836e03f905a8838e5a9298e6e2f5a46a8d6a18219b81da0d390b61e899463eb86b60a088021cc42836da9e927d3825a7ce41db03fa35a02786461e7a18219b863e0db905a8838e5a3948bca0a48f7e8bd84fe014887218840ff03f864504dc13665c998e1a4996904dc13667f86be67c41371a2869a68b40ff027879e13384b603f812a04d863e16a859615941374e4836e25d81d904ac35e78480b228282920a2946e43aa3f903fc09e12d84ce1e780fe7848b0a8b782928838bca15c8e4e8a840ff8b7809e47984d212d849e133879e2db835e8c1857203fa11e53240ff02791e612d879e18f857217893ba8408a1a1b2409f2db835e479809e04d82920a282ba0a080fe00f814e191a2de116a046399871e38e8e3e0dd812a2a282d665f412b04aa37a1d589a602085710ddcb222c98e2274785710b5cb6e04d809e0ae8282479a3020d78a8a116a0460a2829203f803e18f8542053a2de3508a0616b85a60fa83f21828a1a15c82d652e864a22683767c1445b03f809e0a2829200f814e8b781362db82ba191863e056845a883835e2f28e524168f7e0ac8aea2c2805276b84a22a2997e1788ee64328623286980e14998e103fcb6e04d809e0ae80fe19143f3399871e2e88e3a56d8a2e1c6914d0a0c1360a0809e2db82ba19142838838e4e396809e2f28cd2055a02633b90bd04dcb6e8838bca02782920ae813639381478bd86fd04dcb6e02782ba0a282928838bca0fc8136105803e053815a0558282392a2de2eb8e5234d9092051844a185861249b444b19e86aa1a19ddd051e20e39b8bd61ad88a61848d221c4962d04dcb6e6d4809e03f835e8838e6e479826e0a482ba0fc80262d58efa5f98136030844a1c781468b78bd607c414728c8622051875d186c61a187926d19ed2ca77d41473788cbe1db92a60519e05188d55a4268de21da940638794167ba444b1128622556909a378876a4a981463879e05188d4ea53594e28ec94d90fcc67a188835e027829213f870603aa20e39b8bd61ad9dfa4d088722d0873e33483f23be924279a86fa7e2473f055889a389470702782928838bca394a15e)))) (q (q (q (ReplayFast.packedGroup 6 0x6c81722df435f2f5835e37e8e5e39b938e49d8172333829e13390b665180c61ad8a4620095e906cc35606c8b7d0f1c52632b9c820cc834a82a9b1670687ca09693da2288c0d0efcbca2f38a860d5878691743af1f580d10eacb1604c90750abdc9e7df8526770427701c905a0f490923e284367e09f5a09d84b6747848e7ba9a220ab9cfe023804e23482ea0ea9ada08180da4718eb60c2a0e63d4a40a7e1824e75f9aea33c814a3a283ee13e86521b487be66f9e9d0eac2ae87342ef01390de8f6841d0abc22e0929ada3d79f6d09dd0924169f82788852275f815601c821b2fda50d06fc2426348ffa05b842634d81ba05b98d209098264668ffa0c7824608aa09e8108aca3288c9684085ee94a872906ec02e3a141ab3469e89069c05e0538219067c1ba10685e5051de1e68f9e29045c09600d820220840c7589963a031942902dc8820e3889d02bcb028c640a76c69b3a1499b7d025c02a09d802e883923a91e89f901fddfe1b8406783685c900bc096029884600b827601980a6025807a00a822a09180ae22c935a3018d163468d126008a260bb9826466863a4129e8a0788dce01f40af01e802a02580a601781aa01988be02b807a76582ee0ab824618e822a00b827639b87b21b480b67c581160519bfe7899ab677a835a1a294262988f35051c202220819e14c9ade0d6855e05181a628f8009069ceda3c58a620ea419f0bb82022209c5e6a39c1e0d6855e1f0883a3e78ede3c683aa0518a3a002c19e00281a1051c60e4f74117365807a765919a60982ee93989c60459bea6f89a7a1f0835a4569461045c53e6ab835a4f783c650940b701e863a00b827639b833a06f860e36191726ff8f961119cd9019c09600a807a0298066130805e05588b20bb82ae609840a2a784aa0c7915a4229fc2051813224385ed019c09602980b6019807a22f8e360f840b701e809622f802a4d68d1a34580a646698262eb8a9621140a7025807a029811602d83ae00a807a0298d3602588b20ef811612b840a02d81a601e8c5a37c8da617b81ba21f43bf02d81a6045807a029910e13c887e10242a737c8df60a940b7045809601e80a605582ee404a07e02d84f222c8e9102dc09601e80a6055a07e40482ee3a4809600a807a02981561438c1e3048c0640481a6045919a60988b221084de449843212280b62dd8251069c0964218096069832301da2f5069d0b6069811600a807a02982ee025a16e0c899461d983af70388bd0c8e10230481564228e824ee8ad25c68b6241c8ada2a49c6d069c116025807a02981560bb81a6215877666a411701e811602580a60bb8156069885627041a7404a07e2b0411702580a605582ee04588b20ab860206942af69aa0d9069c11602981a600a807a22c8d3602582ee3a4a10247993b9069c0a60458e82069802a01e80960bb88b23a4a1021f5833a10491a285b982604c8ab641187b1069c02a029807a4a781a602580a604588b205582ee3a48511069c60e09f87d60ce84766ff8d5a700411701e802a029809605588be4d68d1634681a64a7811601e919a60982ee0aba3c20ba9e8a07892e10abc07a04e82ea318853a14f9be504ecd224bb411700a807a029809622f935a3048c064a7840604e853e14e9be60458cda0ce41a746698260c28b520d2916a47b413b04e84665a1413b782846e6ff40a702980af1ee809611683d5029c0a600a8bf615440a7025807a22f81a64d64097029807a1a188be0258852215802a3fe80ae84f8e9902bcffa01c80ae3008785029c0960c9802a01e8ffa41280a618b9739029c09601e802a4128ffa125802a01e8ffa634868622f80962128b86214885604e833615180a614e852e1a69aa272f8586750807a3fe8c1619d9d221b69392348a0ca15c968d029c07a1a188be0258b86151802a029851e6aa8556731413b412862d029c09601e802a412868622f8b863fe9d3e736856a18b9ab5025c6863a0807a00a8ffa01c8566080802e188809608a824643c80a604983d1029cffa634813a1788ee236892468529d3e6ad9cda052856a0248c8a06683be82e409701e868622f856600a80961a3862268982ea00b80a5025c07a00a8686159862200b809614786c2029c6924f3409701e802a3fe868615980a624d862200b820222f88821999e0a67b84560008ec23c583ae0258a621ae409724d820201e8ffa115800200b9d3e62a888243c823229e9ab6052808a0ab8322025445710d848680a9e610c8c14a3ad8ec23d48ece3c58dde065819a0eb83221f393ae2ed89d5025c08a39b9e7236b906e1fb8fee1749cda11580023ada0e63b38096066906a4eb42af150857a1fb9e71029c62201e802a159802e1a188be3a086ca0ab866667b939a3fe8d3a792804e74f8202254894679890f280a849a08c8a8610d9cda6ad89de023814a15a80a50abc07a3fe8d3a0808e6e1aa851e61d9d6661b99ce1b0847a01385fe1bb8952251893e2539dc643ca02a12682322a19cc6) (ReplayFast.packedGroup 6 0x929f7202b9ade022846e1078eb6839824e1639f929029d01074c1a20909a26717804a0929f7202b9ade080826a0e985420f181d2740827e760824e1649f927d189e2002e40a0d68f463b7800909fc1a20909a26012826a0f181d2740854209f80ae6b7808a0929f72080814a0f59f4616b915e7e443d7052804a022835a0658ed63a58ebe0fb80da1b482da1e941d3068854202b9ade0909a26022824a7dc8202163a1861699d827d19f92052835a27881d20659eb23b585f23af8efe0368a2a3a3936a4f843c7068826a09f824a7dc824268980ae6b798fe640844211d9d027e0858e86185a63289d827e481d21ef9eb217c87225bd92261ed43a7717826a0d0c27e18d81a109fc1a201e97de381426b0688242689804a02b9ade022824a7dc820210d862a1349c6e12799fa7e09d027608c8a2558f6682e41a30809e260689f920d0826a10d83c6740827e7178ffa0e99a26139804a06489360558aca14343d335c9f810f1c0ae6b783c6689826a0d09e260689f9215898fe6408d7a1779f9a12684ae3fe9eee055802e22982ea4c0a2ea425a07e7a243c709a81a212c85dd0e9de260689f9235f83c509ac34278981a27e48d7a7e6802e09a43430689f9278980ae6b7827e7178ffa35f8d7a1779f727e6824600b9a2611983420e99d0216d9f46224835a4f588e28cd87d90e9c34209f9c5e0689f927898d7e7dc8246689804a11985de080819224d8ce50d0c27e71781a21779f927898d7e7dc90a27d78c520919a26012846602b9ade0228ffa080834274085ee137819207e89360b68aca59ba1010d0dc5e012840212b9eee0ba80da3ae8f220f3910a7a886ae0d19b7909fde2609f9d020d0844e1149a266349f810d0c0ae6b7809278981a27e4a40a3d18ec635f85de80a9f7208084c61329eee68990a27d7804e900427f068898e17741a30689d0209f898e7e09e260f5827e0689d023e5807202b9ade760814a789854a0809a2602284820d085d27d187da224835a0658eda3c58d9e7e6802e4f584927bb82ea0e94343789827e0689d023e59d8268980ae09487ee12080ae6b7808a052854a08089de29e819a34e8ed67d78ebe013916d09fc1a27408f963fe41a30d09e26068844e10e9a266349c5d068c34206881be68941a30d08c9602b9ade024820203082524289f5e01381a203682ea7bb98463fe827e67e8d461bc83bf06e8e05068c34202b8c966b79e2615580920808eb63b390923fe827e67e85c67d1835a06889de3514377316934d0d0df820d08ffa0f482466899e267e0845208083760ef43d30f49e250d0de267e0834268983d709183d33689f710d0c0c202b8252055921634498fe640915a14440af08c80ad07ec44e023855a55740af07e81ba02b41fb7dc822e0d09f827898d7e7e4a09e07e97f63fe40af2fa8e05020cd3a02080ae43d43c70919f710efcf8a7d743af16d81650d7cc6a34942f3319828302e8d2507cd7ee38a8f7d067d1ce6fb40bb30781f282a8b9e2e48cfe018a2a201d80720d28326014802a02e8c1e82a83262f580366d893ba866994639b88221ad40bb2a4929623e93ba651406307c83320ca8326014802a33e8d0609282322ad806217a819e21c40633418cfa00a805207c83260ca832e0cc834a05c824a09182322ad905a0188c12301887602e82d21bd9bee47387f275c40bb09a82826fb406300c9076784892a02e8a861798bd602788764e180621849bed0a0ccda20993163c2888a326426b1848f8507cc0523418c0607c824a09a93ee1e197ed09ac05207c824a3418e4907cc34e01b8cfe340805200a8cfa8d6991a873911e6ae80c700da525014cd0233f8052034905a03140d30d28c25031c26a03480524e48cfa340938e2f58c1e30181f2827995a2fa8dfa39b99460318a4628f961507cc0d20148cfa340938e07c426b33f8d020148c1e82a8c2507ce2b649d41e308b82420bc40d333f8d020148bca0d7833209a80522fa8e6e4e48bd607881f1014c02a3408cfa3078c06014a3161e180d203b835e0c9834a82a9296078c28255240d33408cfa014a316301878600a8d0605c91d20ef832a0cc834a2cf80d2094881e00c81ae3aa866a4c384da4d940d30148c061e183be0ca834a2cf80d205c8416307a0aa0cc8326474802a341822e0eb862a1348106078814220d886a46343af01483be0ca8b3e0eb43bf34080523018786474970605c8cfe05b83aa00a8d0645a834e4fb97ee090899e81b86310d7cd023418cfe32b8fd691693ed014d05a01441871499c820619c19014ccfa33f8d023018d060ef813206c910230780524309f7e7d598ee39693ee7a29f7a82a9b720969e99014ccfe3408c0600a8d060ef813233e8c1e3049102347835e0f180527689dba4fb9e8a82a9b360a09d520969dbe3968bea770943635a86a62b69db10f1c02a3018c1e33f8cfa3408d060ef81320d78c124408d1e1498cae72583c60d291122b68dd27238d6a303435f06c995a0d741b3)) (q (ReplayFast.packedGroup 6 0x7408092150864610d80063da81963228ed67e08e960bd8c927bb40070019e2601180c20019e260009f9228380da4e4826208785da0639a25036c0c20009f92283800678980ae053a3f20879a25030c0062cc9e25011c2126b740070009f9202b800601e80c23818bea2f99b0a6b782068a69a25002c4b619140070009f920939d820019d0202b864610d800a6b78216081856a7dc9a2688083ea18f9f827bb85ae3229f4682e835a22386de3d08f9a20f400b0009f9202b9ecd001c0027e4902268980062ca82066b740070009f924088d0a68940030019f7200081a9001c0da0019a260009e2628c80e600280ae087817e430819205891fa48188920e4839e7d191ca471a2de69896424a99d022cd8bb282f81fa40c80460138bfd058ca320008006036817e05881934309a26789821e02b9eee22982ea49991c60c28bc609b922a4a990a649a417f0019a260009e2608780da02b817e7bb82ea00d91c505fc0020028d2a01c831617741630028d2a13185dd036c006689800278980e602b802e0878e0623288ce4339209030c02e8838e05001c00a0009e2663483d1000c00a02b800268984ba0b48645000c26a00280023f19d0202380e602b864612d84be7bb9f820ba834215085961648e466b79f463d182060748ec600180d9000dd82058800a01c80c268980e602b84b612f848e7bb896e74082ea023856e0fd8f463b1817e47180da0008bc601389363bb9f5d05fc0ae081a1ce6b740c300284ba030416302b827d039c00a10d8e99030c2d2439400b717800a03080e60589a26026843663f99024589f8211184720689d01058c476119844205f40e700280e60538ffa7899c5e02b819a7d7805a05885ba7408846689821e07e8e8e05d41633fe98fe6408969042c1620d887e214540e703980ae09a863d039dc5e0649a26012800a0ec80ae15085a216585aa7409d82323a41a33d814e3ce8f220669f5e2348c5240683ce36e826a039910a1919eee13a9ea21ab8c5a6de806e806a0fe82a82c640e8109039dc5e1508192689800a1689d029068f3a02b80c2165819a09a8f4a3e88f463b19d8233d8c8e0399f9a35a9f821349611039df5e2348fbe3c8808e01283b202b8e6e01e82f67e08c3e63682be2548ea62ee901a0398cca37f9d15066c076873419300280ae053a1e105fde267e0a15a74040c30309a2634a80ae0649f8206680c2689800a7dc8d2a05f81ab35f9e2505fc17e1658235066cffa05fa42d064cd6e7dc40c37dc819a78995e20649902002859663f96e234a80ae05880c1064dc5e002a15a740844201280ae76081920ba9eee134827d064c56e9068f463b1808e44140c342581f60cf90d5002c00a789819a6b7800a78980c2689820a7178466012808a3fe815602b98fe64081920b681fa0369d023ae8f220c882e27d79eee3148d7236c83ce7e09f967a886ae3288c5a6de837623b81a9064dade0029e260309a260829c5e119804a3fe815602b91c60c89f5e31482ea7bb82e2740819248489361d380ae6de82724a982ff6d88a910b8c00a7898d727e084ae02b8d7a4fe802e7e641a325f9eed066cd7e7dc40c3017800a3fe815602b8175002cd2a0029a2605f90e603084d671b417f01e82d27e684d60b840c30029a266b79c5e0ec80ae88090e60fa9f8210d84a27bb8c3e3219d029028f3a3d588468d698b2760806a33d8dde7d787be234805a406921236e86727a8400b0309ade09a9a260819c5e6b780ae0bf864610d817e066863e15085921639f460029d01066c0ae0d5417f6b79d8215e814a10d9c5e012808a02ba35a05f81a20669d023b58ed2129849e3c98f567e09eee6368dde7a8910a1efa0ed05fc0ae277817d0d5c9de2788a8e7dc42ff02b864602b803647182fe0d0c0ae18f42ff10d804a0228d2a02b85420ba9eee134849e7e09c6e74083b63d18ec603889362549f5e0c89d822a2814a27781a10b8d6fa7e042d302b807a40b8e0509fc64609ac07a0258e05074c08a15f835a3d683b5068c092161915502bc1a202b9ade090824a6899f7202281d22529f822558cee3e287863a69f960bf9f5e0b884361238e160139eee1079d023b28c8a46441d302b9ade0688242689808a0929f72717804a0749eee11b841e3ae8f2236c9f9609a83427a886ae09f8dc66de8b2680682660b48ab50d0c26a06881d27bb82426899c5e012824a7dc80ae6b7808a11b841e3ae8f223ada0e663683ce7e08bf21299d02902a0ba7e4824e760427f068824268981d27bb82ea717804a0929f7202b9ade022846e1078eba3c8827e6369f8205c816e306891e3739322827933109fc1a20909a260749eee09a9c5e012824a7dc80ae6b7808a11b841e3ae8f2236c9f967a886ae3719b7a01ba01a099816e2ad81061338a6a656835509ac34206881d27bb82426899c5e012824a7dc80ae6b7808a11b841e3ad8ece080854209a9d82052819a06589e20d69f9216b9f4509ac1a20749eee0909a26717804a) (ReplayFast.packedGroup 6 0x3a83320d38e4285983d63df8a9e2aa80c507ad8263fe919a3f641df5ed8e6505ec78a14493ba39940eb05e84524ab837207791f205e80464ab845269880ea8b7939207a92a609b828a0a4929a069814e00f80b24ac876a42982a228c8a4232da0f608d41df05e92ae0e4845105ec03647184524ac809e1de82aa493870a49789c24e4a2b28f8880e01b860605ea496077823648f828e32e87fe2e092a505ee2b28f8921e4a68452181817a270880e00d91c64ac877a02783f25768ffe3ec88aa1ff923d0aac4521b4a38e49792b200d91c60aa84521de809e9278fa63dda03648f437f06e80dd0cfcb6a26642970908ff9036c33e0df829500ac02a036400b00a800911ac02a43940c300a80c1061c02a061430f00a830d0aec02a0ae42f700a82f5119c02a186403700a8035116c02a18c412b00a8129027c02a027445700a86b5114c02a49b444f00a87a104bc02a04b444700a93f9110c02a44c443b00a8f0910cc02a209441f00a8ca5106c02a2d1441300a8a19039c02a039414300a8141102c02a173440700a8ac5100c02a3eb43f700a8d310fcc02a45443ef00a95a90fac02a58443e300a9ecd004c02a00443d700aa4210f4c02a54743cb00a86450f1c02a18d43bf00a86410e9c02a18f43a300a95110e6c02a5c0438f00a94750dec02a5c2437700a97150dac02a4de436300a95190d5c02a549434300a93710cfc02a4e0431700a93850c2c02a58242e300a931d0b6c02a21d42d300a886d0b0c02a569429700a947d09fc02a51e427300a9481073c02a50741b700a8871048c02a5ae40c700a80c503fd3360488f0102dc02a1eb409317d8d92255846100ec0fe024803a0e4839e50980ea4c9403b024803a58a409300e81ce03f8092073803a06d963603f82c202d41cf06d803a03f80b601183920e781ce03a82c24ca41cf298827e09c8bb64af942a05c8abe08d942243481ce374928d09fd1e609f41cf09b81ce09c829609fcc2a4af427350b80ea4cb41cf2cda28d06dc1b628f803a03f80b6011817205b861213b93320e094320c987522ce9c4679741b726d8a3e00e80fe02d80460e4839e2ed817205b91823f78fe23fb903282f92222b889ee05e8c1a4af907e50b40ff00a803a011960a0e380fe5078c2a03a95fe4a48b4e298a1de40c8fe20b0960226d918103fc02a00e960a0e38046004960d00ecbd600e80fe00a809e1ad40ff00e939209b827100ec02a88c8b062f98bea00d923a00e88220c9836a4e4801609ba30203f89324cb40ff55f896208d88e62748d1e03f9a527da99d22268b5903fce7622899d203f403b2f982362fa8a3248e8bd61d48a7e00e827e07381b609b90660d341cf50b81ce591427f58b8ace50941b719889e635681b509cc02a2f982362fa923a2f5960609c875229f86b657f893a580427300a8be624180364c7923a58182362fa8a3248a80ce67d95fd07ec1fa2688235076c02a076426b00a8b7908dc27209f823609a427f00a827208d82d2523423700a827208d827e5d580364e4939a01b83964a0879a05b8b3a7b2427f09c839e4e683ca09f92810b4c3820b642370b4827208d826b09a975508dc02a09c82365b1803621785bd0b4c23621796c508dc23652382e20b492810b8c2ce0c982720de82e256b42d30b4827e5d5423709c82360b4c02a0c280360b493990c2c02a00d939a09c948e0b3a3e256b89be0b8c3261ef9c4613642db00d93990b4c38209c42bf39083322f2890909fc3a209cc02a5bf426b0e4948d08dc3925d5421378799de2519e19082c006733846a6e741fb2079ce225581220be41f78408ff9074d0e23fe419300a8a1d03dc02a0ba8c1a03d937e4e9889a348800103dc02a2989041025de3a678895278d404700a976500bda0a01e402b00b802a025804501ec0f6064807a71a4193064870d03dc0f60649e79065da8614f9af1011e486011418300091967e3407b14d8001011c046060804613fa15e06584fd011c07a621807a00a8e6238fa1020119309021c806430808671a9cba1b1a0d26e141ab0c48c19068c1a219e99ed068c52e14e99b5065c02e438419314e9451063dab614b9aa1060ce9a00b918505fdf6e76c852672341630589daa1499c89058c53e14b9bc5039d5262fe93f1036c0363a140c37b48e8502bcbca7a2958e0a7409313b8399011c18243040078af9e2210e9c59000c0027e4804603685c616b8ffa0ef809200180ae0399f9a3a080c249b40e739b809e921920a15491b9036c0460ef800602b98fe64080da49b8e82059a4860fc9d81036c88202b80da486863e78940db02b80060ef888200d91c6036838247c40db0009f921fb83be00180ae63f99020c9a066352a4963259f8232e9281011c3be0019f4602b8046025926d011c88201140c30009f9216b8612789409310d83be00180ae1839e26191807a2f98ce61a09f81011c0ae2249e2618f889278980027e485b26b7835a0009f9202b9ece6b7863e1669d8205285a6))) (q (q (ReplayFast.packedGroup 6 0x1b86028a8423f03182360339bea6cf82561b1847e0bf823d095db3e0239bea0128ffa000825e3c78f2a8398eea0a198ba09ea21677782563168dc63699e2a323a41a0fe854216086d28209d95040d29e733808e0c180026fa8c460268ffa0c89e1a055893605d806e23e9b3e348810108fcc5a6fa869682c9ddd040c04a23a976a3f28fce3cb8eca49c83cd032c09a04080c5026c21202680ca34e9092021421308f816782781b9032c2364a7863a03289563178339026c212000875202680a33488039026c7520008a8208d809a028821a0ac816634e8f9609a40a30288001026c752000809a028c09e3489e321848405026c2b60ae909242d8aca07d403b028809a00e42bb0d2816e424919a6098ffa06e806629f85fa45642b72a081b909ac26a06f42b33fe80020ce81663608d8a3e5821a78c421300d837d032d29e00080ca08442ab63e98ea25497a90a8d7a6639895263d423f56680dd089c31e16e8d0d054c54211041470898191002c146086823e05480720a6800a09dccee399400b01c98b210581520a680020e9854200280c63908e3a0d381923e2a0d209d85ae7b0864a1cb84110a6d91a10342770ac80c5089cd5a68a9d0645d9f61051c21a05180c618b8d0d086c24a00184e6086822509ac5223629d7d086c24a08680023628275089c24a08c8006139816e086800234881660898bf6422422713985463e282b5086d78607741670599e2a3629f85073c07205b821906fd9de0a69e2106add7e2549d75051c4e600140a302893a504fc2e20c28386073413b2c28a9e91a899904ac95271440530149b75009c02605382a1040c2260aa40cb18e85362519c51014df5a2ac9f89001c0d6031802a001810201483960e281ba4b787d64e4806e8bd83ca80a90be0af81f5014c02a0c580d603180520d580ca18783ca6774103040835603580060008052051410301480d6031802a00180020e5814604e40d70018002014802e00a8e6e34880d64b380124ea40d739b809a028a09e08d85023398406688838203593dd028d08e0de409b2f580a1014c0060148099028c39e04a405300081be014409b0178006031813e37280363a681020ae809a028a2de2359555040c036031805e0ef836e555826a06a81020aec4160ae41ab08d8a922df8cc67db413f00a81aa04f42bb0d3864e05583ca3fe4147031861e0f28d0e7888d5a0518d5278a42b33569a2a082c2066b8419368882066b6414736299de1179ccd014c2460908609001c146014800634380c60648c56077c062349419305180520018d0e03182524a88e6e326817205b802e0188e520d78d2606481de3ea82090a6c952786421708d83a20f483621d2841a4a4a289082c23655680124f78cea4f988e67d641df39b8006051805234380c609492a2326817205b802e39480620d7819208d8d1e2f781de41f841e55692624a486120a641df05180520018d0e03182522f78e6e4a88c9a00b82b9064e09e29e9b2a0ea89a62dc82b9014c0060f2824a90c81fe021400711a92a20018052898813e028819223581ab264899664c805e06a8be2256419364c80c601781aa0644053091800639b802e07f80523498c56077820a184841d082c02e09181c608da09e0ae41df00b824618381c6788823632fa09e3bc400703c8036051a2de4a880c655584666259aae00182167aa9e1d001c0066fa98926ab9e22733821611c832e78741470be81de0f292a205183120d041470be81de0f292a20d0846662483360ac9e220518d5208242b35608b72903805e1968e520ac86cd0d0cc9a1ba83050cdd8966249bea02691627888472082832f25f9df50bec1de05382fa01d8175064c3e606442fb07783ca031a1ce111806e396834e444a2160c983620e293e50aad6227874227089821e68741df08a8232077823644082fa80f8cdd077c23208a82aa2688c5607742ab08c81ff31a81df0148d25071de1e788894278641c30cb80720cca50d059cd663569e21048da2a7d889527e1410b6689cf62549cfd02cde1a4a19e4902ac32a0d3931a1e18c021ee80aa00b8bf681d91ae07640ab08c80aa02c85da04240b302a823202c85d6042d09245c40b302a817206b832a0d380aa83287868088c023998e42351850902ac22a08c802e05b817207f80b202a81de2e3a07e3e29092268810a08d81a23b8895643c852e671410b020808726882fa08d403b4b383920d0402f05b81722f48326306865e1d48cce07181c208b8aaa0d3816600b810a42487868088c02355917100bc326333826684d8aaa1d4816e2f4905a01482f20459466427802e00e8e3a50d8086048410b2aa8bd217e810a3fe42a30cd8fb90a4d59a339401f007816e00d939242d844e1e281b605080b6463401f0318e5a39b98b286093920d3841600780e9045cffa17e84f503acbd60458455031c0ea0cc834e01b80c60a483a610f8346216a48d0a4c0ea0cc834e031a0ca01b8e420bc9826466a2a1031c0ea85981ba) (ReplayFast.packedGroup 6 0xb4400f2068431002c04e008809a0038092252808609283ca123800a012404f416800d008c00e0088c6e87540230268092003894a021824a0e985ae1509b0a09383ca123843600085760089a1a66e99a268888d231083ba33c814a322a3f63ce8f563ef901a13e8dba1ef9352835a0d268b995634888f1008c09a0038092252808609283ca1239b0a0e9854209380020868575003c092026800e00885a60138442021404f16984a60f14023026800e0938022850804e364824a014404f026800e093802285085f60248002405804e2a6808e25190de3f38eca08880c603884360354053026800e093a14217d80c60f88101008c09a003824e024808637b824a6c280c605483a616b802280f8cfa875a1aa8d6a1823198d4627f837e8128bd600d89c208d810a01480ce65c9a226509a2e8fd8f3a32e902643681a9014c0c6027840a0d98cba064402302480860268152003824e00085f61188a9a45d9015003c092026800e0088086092805a01485960e9405b02680920088086092800e1638eb20c08b49014c09a0248022021824a00381520e985920148e328574053000809a02480860928146031404b0f78181008c00e055809202680520f2843613484a60129a1a65c9a2a68099a20168c520e9859665092121ab86b219f995668b99f201b8c5a0d1a0fe0d282c6008404b0268052031800e02483a6165820a0e98596031804a0819a81012c3ca10d84d212983a615085960318156081874e0129ad26a59ac269c8c5290686ae9124053026824a00380d618a8eb2000805268a8d626874053003809a09280d618a8eb2000843602480520228d627d5408b013800208b824a08084d21298d6273e9ad602385860374053026822e09280927d89f766b8808a035843618a84d23ac9ef20bb8001003c10608980920039f6268a8106053809a0219f86048824a11d82360a0821231980a606f9f9d003c1060538092026805268699ba3148cf60898086688824a1108c860f2a35a86082821508c6668b813612783ee16785a26809a1686a994219d814a67c93521b5800d04dc052041809a024814e08980860a08c6668b824a0f284368608442686805a31499a213a823e650921204d85f28d7423f8d6809a0249a1a46ca1ce86a806e655825a06ac67267c40530418092014822602140df73e9ee68ff82ea45940d703582920374053041814e024809a092844208980c68d6a1820a0854231980527d681aa6db806e87382066b441ab7d983ca10d992a3c78f2a8398eea0ed9cf612783ee7b8866e0b99e95014c0920538106026824a08983ca10d828231981aa33d8442150a1828d6804a08f826e014823606f9f8a09798da3c7a0e60ed9d0a12783ee42b81427bd425f64d8672189a35d014c09a0a0a5c2319824a0318226024893603389522a4805200d93920da838a4b4423f026824a031822608f82362549b7601ba1ce064423f0268282319824a02482126e0809a089809209282126dd8c86234828230b83ca10d8442150804a0ec823e69c85a26c983b63ce8f223ef901a0f38dda3a9423f026824a086c20603142138d698b2089806e00fa1ce0569aba2da8be62698b0a0a641ab0319d7606a9d8a06f9b3201b82068739aa506fcf3264a41070538092026800217d842a14a9d7606f9d8e084824a031830204085420f28436012800214a8c4616891b22a6808e45da3fe1188f3a0bd8f224b983ce36c86ae19f9d8a6cc81067534213000852a3589d7906fcd5e000414f026997271881be0868d9209280c60409bbe33d809271481be0008c42084809a65c821a36483ea1298a9a32388d20ee84360238442150a3fe3ce901a36e8f463b18f423e384d24b9824a031804e05391b20c686de57d8936033888e0b2878e3759c663168dfa62c8a922458aed086cd62000421306f8002356846106fc092714997202682260219c5a09289520318236284820609298b26a091b2873806e2ae89c28fe8a76256410786aa0fd024cf8a01d8092873a2f6031810604ac5f6040c20608e40a318a850d024c07602482122404093041809a028823605b8c723e28e66180824a3178091028c106000a09e30a907e028409b0268102041cc6a0a0410302681020778c560418af62c282a22698235041c09a04081de31b8c5608f80de00184f20218e5208c816e05c812a08d8a7a6ca83aa26983d62dc91b604180b504ac09a04081de315808631b823e037821a39480060aa81be09580fe06a9ce21468129095c1de3158c6e3aca15e0eb9cd242d8d2e3a4423f02681020778c560218c6e02ea03e05b8bca827a5e229f823635182a206f81224568d728579ce1040c0c60408616786809a0899e226fa99de32680ba3498c6678b823e05d806e2049b3d08fc0c60538d0d089cc560a041034168099032c616031409b02680c6343809a18b809a031929e087809a46698263fe80ca055822603140cb032809a3fe8322040823606f929e73383060559826466823e)) (q (ReplayFast.packedGroup 6 0x1e2a16642d86028318c6a315905a00b801a020805a0158236021808a296803a7b4a265022dc8e14c9e4d021c0f242d816e180801a04382663a485b621680b6138405b0919e220019f6e35f810e0169f85020c0ba3498c6605b807e1e2a166180a0c6021800610d812608d8cba020408705b807e180a0c61e2805608d8cba330808303c822a09190b605b802e3bc8be2034955a2bf816a0438a2a016c2661718e91015c24605b807e180a0c641680ba006a09e03e805a2ad8056627946501fc0ba3498c6a315a182416817200b801a738808639b808209180f22078da2022823682797ae04980fa00e80061058a6201f84ce84d8831022c81e7388942071987a6fc4087006809e61340133bc801201f830d020c0ba416a03e0068d2631a8c5607e808206e82320068e2a5fb816e8278bde29f81162938d4635d8401020d05a00680ba3498c6a31581fa0028e2a5fb816e00b81ba978915a026407f201880204f406392f879e1ce405300d8bd62f98e6e0d482720e5927d010c0c60d980d9006c04208b801a01f81720558082141858e108862a836a10218080623998cee092842600280520f587d604c91b602281e226a8c71020c042092801a05586020188e6633b8052109807e00290b681b808a0598081010c01a018807e002805203190fe02183a616580420818195021c01a055817601b807618080623998426021a10283680e26d893b9021d1fe0064063006807e055a15e018824a024407f0908845018c01a8578156180a0c61648e921638d068f9824e018801a01ac156024a15d018c33205c842242d82662ad917e2b58b1e2c580bd006c05201a801a090806202e865607781fe31b807d018c01a090806a0148d920188086028401b00680362f283ca01a80c202e865641680ce017a29a05d8b6a04ea0263948bed033c0ba195806a014807e035910101fc00a05f89a208d99c6149807d030c06a0148d9201880a212e8087039823634e804b0218009006c01a62c80c28738176105815a01183ca031806a01480ea0338d9201880a20f084ba03986e234e820601240eb0f280c60ab9af60f084ba08186e1033c0ba01a8052394828231b8cae3f583d62b540c362c80c601a805201c807601b805e364834e02e865605783a605f971e012401b01183ca01a80522f3a35a03080ce0ab8d9202ea182195828239483a603a817e31a823603781d6256801a04491e6024800a6718672462880a06140df0c9968a32a40cf8d6807218b917d030c04601a805203080ce00a82ad033c07206e9881030c95a7b083a501ac24a0f2806a089a35a0a080c20d28c6631a80ce00d9ed294940cf01b8c6a2a48a8e5eb891a295829d030c06a09282823198c6a31b844208983ca44480c22a48a8e2468a56011895a63081ba05095de10b9051030c24a0a08c6631ba182031939200d91121339946037406b0308f8a09280c262c806a066812a03140c303b8e6e09280c603090be8d698b203d8036033810208e820617d805e05d841605680ae0d341038fe91b227040cf00d8bd6110824a0318a7608da29a00285f6033820608e91b207991be222840903dc1ba03b40c333b80ee030a23a09281ba00d89f903bce6a0278cee4c240a376c9fe614b9f6d018c94a364405b0728a7a040405301882360148a6e03140530188a32014805a341816e77886021438512163859242d8e920998ab606c81e22f8405b016805201882360288c5631a824200280ee03d8946721852676940f70b7800903bd2ea00240a30778051016d05a014c06208d805a0288d3a014a02a090804d028c2360a5800a17d894625584623178161014c4be12e804f002804e0f68052251852e769405b073806208d8242055824e00286023998c7201680833398aca028406328c8082031824203b806203540ef28c80820318242039800a08b816e05ca09e01180ee01591d2246a04e2889de22e88ba617d8e660d380f681b92e60b589a103bc4264c240e7252869d035cd261959ba5015c0e603b880a035805503bca4a28f8379039c0e6202839a2988375039c0d658d40230c98bd20d3806e098817632a80263908021020c2020e9820228c80828ad80ed020ca3203982020f280ea0204103246a04e288a1d68508ba231a8c660cf845903ac91a8d682823158c6a268811a069a43a05d408329c8a6628c8202020891a8d680ea06681a646c800a42a812e86a88025b440eb42f8bce0808a32288823a2e8820e8a8805e17d40e7165859a81340832468bce0f280e612e84be0208b0668140e70f284ba12f89a1038c3022a38596166a56d037c09e03a400f203800e104906203940d72989c29029c1b6104819d026c00e0b6819d024c74e42d408f939853a93985327224087671852e021408b26882361a8808614f807d021d0fa7f4405b0168956250997a14f9a49016c05214f8d62729405369989467f6404f2558942692852e670404b268823665389562509949003c00e10e8431008c2ce) (ReplayFast.packedGroup 5 0x81d8c8233290564098de636f9dea748852e7774027003801a1a440033b88002788852275f40130068012003c00a0018846003401f00180c9003c00a0ff8006002805e62c84160d3817600681f2394984e01180362f98c9d002c006031801a002800e00b8bca009802a394828200d8c56037803a38a81f273880320af801e010809a5418052047403b00a800601a402b003801a3fe81560098d36393802e001a2f601d806e6d8809205e4027003801a074802e003800a001801a00a983e03f98b28d6828200d8c5600980a602695062f981ed009d39288c806e2c1802600f402f003801a01181ba613983e01e802b39082f2397400f0028006031801a43f862e41681a2087800d004ce6239a8e3e3908cee07d400f081818d001c05600680063fe800e33b8e69003c05600680063fe80121ee801a015800605b8ffa2fd802a08d8d3a004a0ca3998e3a83481ba01c802e076803a38f8ba22e3931a0039846130800a068804e02b8ee232e804a2548a7e02c80aa18485fe0b0400f10d802e07689ae4c683f60038b023828f7a2f8900a0b6872608c891100ec7ba0a2806100ac0560068006827804606e9339004c05600680063fea37e09d400701581561808e6239b802e00a803a42d8006002805a8278011016c01a001805600e834e070929e42d800a8408c1230182368b0808e2548cd60ce400700e90b68408c12301834e0ca805605586023998e6200682462a58b3e31d800633882368b0863a02389420ce403b00a817200b80560558602399801a0d2a0ca07a919a6098bae0198d1a05a805a01f824618e80820a782663a485c6813a52a08d8a5a00e40830a382a635081d501fc156180801a0158e6683298260d2919a2eb816a07a8e621bc81b900ac056055860200a8e61015c01a05b817202e8d263158c6a01f878a83186020cc8056020823637a816a0ea9115020c056006817201f816e1e2a0c618090b6016825200280ba3498c668598e6e0cc8c6a3158c2e416802e34780860228cba3308082222809616d84e6556408b28c99ea6fe9ab24a29e6a36da5e248586be4209e6640f858a73585b678e888a0d6838e93f827d021c01a41680ba3498c5631a805605c807e05b878a831860242d805a094800a319a16639b802e347861214c860e0208cba0f5841e60682565e1408328c816e0208bca9788132556910e00f408324d802e3bca38a062910e085405b17081ae0998e91015c0f209180ba3498c6605b807e))))) (ReplayFast.packedGroup 2 0x200280062114003003801a3fe800a494801206e83d6001801e00980360108006002800e0068ffa00d849600998d20008bf64c6805e4e483268328016399854e24da2b69258e3a30d862e39c802283485e610d844a))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z157:=zu 3 0 [1,19,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z275:=zu 5 1 [4,7,13] (by decide)
  have Z284:=zu 5 1 [7,1,13] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
  have Z326:=zl 6 0 [4,2,14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z479:=zu 9 0 [1,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z481:=zl 9 0 [8,11,13,1,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z729:=zu 14 0 [15,10,6] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z798:=zl 15 0 [14,13,11,7,31] (by decide)
  have Z801:=zl 15 0 [14,13,7,31,47] (by decide)
  have Z803:=zl 15 0 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z901:=zu 17 0 [21,25,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z972:=zu 18 1 [19,2,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1260:=zu 24 0 [25,28,8] (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1280:=zl 24 0 [26,28,16,8,56] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1329:=zl 25 0 [24,27,29,17,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1368:=zu 26 0 [27,18,10] (by decide)
  have Z1369:=zu 26 0 [27,18,58] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1438:=zl 27 0 [26,31,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1475:=zu 28 0 [29,20,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1597:=zl 30 0 [31,26,22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1851:=zu 35 0 [33,43,51] (by decide)
  have Z1852:=zu 35 0 [33,43,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2015:=zu 38 0 [34,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2023:=zu 38 1 [39,36,34] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2034:=zu 38 1 [36,34,54] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2790:=zu 54 0 [55,52,38] (by decide)
  have Z2793:=zu 54 0 [55,50,38] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2813:=zl 54 0 [52,50,62,38,22] (by decide)
  have Z2829:=zu 54 1 [52,38,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2950:=zu 57 0 [56,59,25] (by decide)
  have Z2956:=zu 57 0 [56,41,25] (by decide)
  have Z2961:=zu 57 0 [59,49,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3185:=zu 61 1 [60,63,57] (by decide)
  have Z3186:=zu 61 1 [60,63,53] (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3195:=zu 61 1 [63,57,53] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3264:=m.sepC 63 (by decide)
  have Z3281:=zu 63 0 [59,55,47] (by decide)
  have Z3282:=zu 63 0 [59,55,31] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3284:=zu 63 0 [55,47,31] (by decide)
  have Z3306:=zu 63 1 [61,47,31] (by decide)
  have Z3315:=zl 63 1 [62,59,55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3333:=m.conC 8 (by decide)
  have Z3335:=m.conC 9 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3355:=zb 3 3 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3384:=zb 6 1 (by decide)
  have Z3385:=zb 6 2 (by decide)
  have Z3386:=zb 6 3 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3401:=zb 8 0 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3436:=zb 11 3 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3471:=zb 15 2 (by decide)
  have Z3472:=zb 15 3 (by decide)
  have Z3473:=zb 15 4 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3493:=zb 17 3 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3503:=zb 18 3 (by decide)
  have Z3505:=zb 18 4 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3512:=zb 19 3 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3521:=zb 20 2 (by decide)
  have Z3522:=zb 20 3 (by decide)
  have Z3524:=zb 20 4 (by decide)
  have Z3555:=zb 24 1 (by decide)
  have Z3557:=zb 24 2 (by decide)
  have Z3559:=zb 24 3 (by decide)
  have Z3564:=zb 25 1 (by decide)
  have Z3572:=zb 26 0 (by decide)
  have Z3574:=zb 26 1 (by decide)
  have Z3578:=zb 26 4 (by decide)
  have Z3579:=zb 26 5 (by decide)
  have Z3581:=zb 27 0 (by decide)
  have Z3582:=zb 27 1 (by decide)
  have Z3585:=zb 27 3 (by decide)
  have Z3589:=zb 28 0 (by decide)
  have Z3609:=zb 30 2 (by decide)
  have Z3610:=zb 30 3 (by decide)
  have Z3611:=zb 30 4 (by decide)
  have Z3613:=m.conC 5 (by decide)
  have Z3614:=zb 31 0 (by decide)
  have Z3616:=zb 31 2 (by decide)
  have Z3617:=zb 31 3 (by decide)
  have Z3619:=zb 31 5 (by decide)
  have Z3620:=m.conC 11 (by decide)
  have Z3632:=zb 33 0 (by decide)
  have Z3633:=zb 33 1 (by decide)
  have Z3635:=zb 33 2 (by decide)
  have Z3637:=zb 33 3 (by decide)
  have Z3639:=zb 33 4 (by decide)
  have Z3641:=zb 33 5 (by decide)
  have Z3653:=zb 35 1 (by decide)
  have Z3654:=zb 35 2 (by decide)
  have Z3656:=zb 35 3 (by decide)
  have Z3671:=zb 37 0 (by decide)
  have Z3672:=zb 37 1 (by decide)
  have Z3675:=zb 37 3 (by decide)
  have Z3677:=zb 37 4 (by decide)
  have Z3680:=zb 38 0 (by decide)
  have Z3683:=zb 38 2 (by decide)
  have Z3684:=zb 38 3 (by decide)
  have Z3686:=zb 38 4 (by decide)
  have Z3688:=zb 38 5 (by decide)
  intro h16 h22 h56 h63 h70 h78 h81 h90 h94 h102 h120 h124 h126 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u86 := (R u22 (m.sepC 21 (by decide)) 22)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u110 := (R u126 (R u109 (R u78 (zu 45 1 [44,61,13] (by decide)) 78) 109) 126)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u62 := (R u126 (m.sepC 61 (by decide)) 126)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s29952 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 41 0 (by decide)),(zp false [39,54,57] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨Z967,(zp true [14,22,31] [] 0 0 (by decide)),Z967,Z967⟩,⟨(R u22 Z1521 22),(zp false [17,27] [46] 0 1 (by decide)),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨bk113.1.1.1.2.1,(zp false [17,23,54] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨Z176,(R (R (zp true [14,62] [32] 0 1 (by decide)) u63 63) u127 127),Z176,Z176⟩,⟨Z1083,(zp true [19,28,41] [] 0 0 (by decide)),Z1083,Z1083⟩,⟨(R Z1779 u102 102),(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z353,(R (zp true [7,19,37] [] 0 0 (by decide)) u102 102),Z353,Z353⟩,⟨(R u56 Z1208 56),(R (zp true [25,31,38] [] 0 0 (by decide)) u90 90),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2026,(R (zp false [3,27,29] [] 0 0 (by decide)) u94 94),Z2026,Z2026⟩,⟨bk43.2.2.2.1.2.1,(zp false [23,27,39] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨Z607,(zp true [11,22,31] [] 0 0 (by decide)),Z607,Z607⟩,⟨Z1389,(R (zp true [31,37,38] [] 0 0 (by decide)) u102 102),Z1389,Z1389⟩,⟨bk107.2.1.1.1.1,(zp false [9,17,23] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3439,(zp false [27,30,51] [] 0 0 (by decide)),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z35,(m.conC 10 (by decide)),Z35,Z35⟩,⟨Z992,(zp true [14,26,31] [] 0 0 (by decide)),Z992,Z992⟩,⟨Z1599,(zp false [20,23] [46] 0 1 (by decide)),Z1599,Z1599⟩,⟨bk49.1.2.2.1.2.2,(zp false [17,27,54] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨Z193,(R (R (zp true [28,62] [32] 0 1 (by decide)) u63 63) u127 127),Z193,Z193⟩,⟨Z1148,(R (zp true [19,38,59] [] 0 0 (by decide)) u124 124),Z1148,Z1148⟩,⟨Z1849,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),Z1849,Z1849⟩,⟨Z2832,(zp false [20,23,54] [] 0 0 (by decide)),Z2832,Z2832⟩⟩,⟨⟨(R u70 Z391 70),(zp true [7,26,41] [] 0 0 (by decide)),(R u70 Z391 70),(R u70 Z391 70)⟩,⟨(R Z1252 u120 120),(R (zp true [25,41,47] [] 0 0 (by decide)) u90 90),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2054,(zp false [3,30,63] [] 0 0 (by decide)),Z2054,Z2054⟩,⟨(R u126 bk109.2.2.1.2.2.2 126),(zp false [23,30,57] [] 0 0 (by decide)),(R u126 bk109.2.2.1.2.2.2 126),(R u126 bk109.2.2.1.2.2.2 126)⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [11,26,31] [] 0 0 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1413,(zp true [35,38,47] [] 0 0 (by decide)),Z1413,Z1413⟩,⟨bk43.2.1.2.1.1,(zp false [9,24,27] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3503,(R (zp false [29,30,51] [] 0 0 (by decide)) u94 94),Z3503,Z3503⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 55 4 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1008,(R (R (zp true [14,31,62] [] 0 0 (by decide)) u63 63) u127 127),Z1008,Z1008⟩,⟨Z1625,(zp false [20,57] [40] 1 0 (by decide)),Z1625,Z1625⟩,⟨Z2575,(zp false [17,33,39] [] 0 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨Z309,(zp true [41,47] [32] 0 1 (by decide)),Z309,Z309⟩,⟨Z1166,(zp true [22,26,28] [] 0 0 (by decide)),Z1166,Z1166⟩,⟨Z1877,(zp false [3,17,51] [] 0 0 (by decide)),Z1877,Z1877⟩,⟨(R u56 Z2851 56),(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨(R Z484 u14 14),(R (R (zp true [7,35,62] [] 0 0 (by decide)) u63 63) u127 127),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1310,(zp true [26,35,47] [] 0 0 (by decide)),Z1310,Z1310⟩,⟨Z2093,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),Z2093,Z2093⟩,⟨(R u126 Z3306 126),(zp false [24,27,39] [] 0 0 (by decide)),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u16 Z783 16),(R (zp true [11,31,59] [] 0 0 (by decide)) u124 124),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1434,(R (R (R (zp true [38,59,62] [] 0 0 (by decide)) u63 63) u124 124) u127 127),Z1434,Z1434⟩,⟨bk45.1.2.2.1.1,(R (zp false [9,29,57] [] 0 0 (by decide)) u94 94),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3579,(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z141,(m.conC 6 (by decide)),Z141,Z141⟩,⟨Z1029,(zp true [19,22,47] [] 0 0 (by decide)),Z1029,Z1029⟩,⟨(R Z1673 u94 94),(R (zp false [27,29] [46] 0 1 (by decide)) u94 94),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u56 Z2647 56),(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z334,(R (zp true [7,11,59] [] 0 0 (by decide)) u124 124),Z334,Z334⟩,⟨Z1188,(R (zp true [22,47,59] [] 0 0 (by decide)) u124 124),Z1188,Z1188⟩,⟨(R Z1939 u102 102),(zp false [3,20,33] [] 0 0 (by decide)),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨bk113.2.2.2.1.2.2,(zp false [20,39,63] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [11,14,28] [] 0 0 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1326,(R (zp true [28,35,59] [] 0 0 (by decide)) u124 124),Z1326,Z1326⟩,⟨Z2179,(R (zp false [6,27,29] [] 0 0 (by decide)) u94 94),Z2179,Z2179⟩,⟨Z3355,(zp false [24,39,57] [] 0 0 (by decide)),Z3355,Z3355⟩⟩,⟨⟨Z883,(R (R (zp true [11,41,62] [] 0 0 (by decide)) u63 63) u127 127),Z883,Z883⟩,⟨Z1467,(zp false [6,17] [40] 1 0 (by decide)),Z1467,Z1467⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [17,20,30] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3635,(zp false [30,51,63] [] 0 0 (by decide)),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 42 0 (by decide)),(zp false [51,53,63] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨Z971,(R (R (zp true [14,22,62] [] 0 0 (by decide)) u63 63) u127 127),Z971,Z971⟩,⟨Z1573,(zp false [17,39] [40] 1 0 (by decide)),Z1573,Z1573⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨Z181,(zp true [19,47] [32] 0 1 (by decide)),Z181,Z181⟩,⟨(R (R Z1093 u81 81) u86 86),(R (zp true [19,31,37] [] 0 0 (by decide)) u102 102),(R (R Z1093 u81 81) u86 86),(R (R Z1093 u81 81) u86 86)⟩,⟨Z1784,(R (zp false [29,63] [46] 0 1 (by decide)) u94 94),Z1784,Z1784⟩,⟨bk113.2.2.1.2.2.1,(zp false [18,30,53] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R u16 Z361 16),(zp true [7,22,38] [] 0 0 (by decide)),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R u56 (R u22 Z1216 22) 56),(R (R (R (zp true [25,31,62] [] 0 0 (by decide)) u63 63) u90 90) u127 127),(R u56 (R u22 Z1216 22) 56),(R u56 (R u22 Z1216 22) 56)⟩,⟨Z2034,(zp false [3,27,63] [] 0 0 (by decide)),Z2034,Z2034⟩,⟨Z3065,(zp false [23,27,63] [] 0 0 (by decide)),Z3065,Z3065⟩⟩,⟨⟨(R Z614 u80 80),(R (zp true [11,22,59] [] 0 0 (by decide)) u124 124),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1393,(R (R (R (zp true [31,37,62] [] 0 0 (by decide)) u63 63) u102 102) u127 127),Z1393,Z1393⟩,⟨bk107.1.2.2.1.1,(zp false [9,17,30] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z3471,(zp false [27,39,51] [] 0 0 (by decide)),Z3471,Z3471⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 51 0 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z996,(zp true [14,26,47] [] 0 0 (by decide)),Z996,Z996⟩,⟨Z1604,(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),Z1604,Z1604⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.1 70),(R (R (zp true [31,62] [32] 0 1 (by decide)) u63 63) u127 127),(R u70 bk65.2.2.1.1.2.1 70),(R u70 bk65.2.2.1.1.2.1 70)⟩,⟨Z1153,(R (zp true [19,47,59] [] 0 0 (by decide)) u124 124),Z1153,Z1153⟩,⟨Z1853,(zp false [3,6,54] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨(R (R Z2838 u120 120) u127 127),(zp false [20,24,39] [] 0 0 (by decide)),(R (R Z2838 u120 120) u127 127),(R (R Z2838 u120 120) u127 127)⟩⟩,⟨⟨(R Z404 u80 80),(zp true [7,28,41] [] 0 0 (by decide)),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1266,(R (R (R (zp true [25,47,62] [] 0 0 (by decide)) u63 63) u90 90) u127 127),Z1266,Z1266⟩,⟨(R u56 Z2059 56),(zp false [3,33,63] [] 0 0 (by decide)),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u126 Z3186 126),(zp false [23,39,53] [] 0 0 (by decide)),(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩,⟨⟨Z724,(R (zp true [11,26,59] [] 0 0 (by decide)) u124 124),Z724,Z724⟩,⟨Z1417,(R (zp true [35,47,59] [] 0 0 (by decide)) u124 124),Z1417,Z1417⟩,⟨bk43.2.1.1.2.2.2,(zp false [9,24,53] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3517,(R (zp false [29,30,63] [] 0 0 (by decide)) u94 94),Z3517,Z3517⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 57 4 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1017,(R (zp true [14,37,47] [] 0 0 (by decide)) u102 102),Z1017,Z1017⟩,⟨(R u16 Z1633 16),(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨bk49.2.1.1.1.1,(zp false [17,39,53] [] 0 0 (by decide)),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩⟩,⟨⟨Z320,(R (zp true [47,59] [32] 0 1 (by decide)) u124 124),Z320,Z320⟩,⟨Z1176,(zp true [22,28,31] [] 0 0 (by decide)),Z1176,Z1176⟩,⟨Z1882,(zp false [3,17,63] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨(R u56 Z2855 56),(zp false [20,30,39] [] 0 0 (by decide)),(R u56 Z2855 56),(R u56 Z2855 56)⟩⟩,⟨⟨(R u78 Z496 78),(R (R (R (zp true [7,37,62] [] 0 0 (by decide)) u63 63) u102 102) u127 127),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1314,(R (R (R (zp true [26,37,62] [] 0 0 (by decide)) u63 63) u102 102) u127 127),Z1314,Z1314⟩,⟨(R (R Z2101 u102 102) u120 120),(zp false [6,17,63] [] 0 0 (by decide)),(R (R Z2101 u102 102) u120 120),(R (R Z2101 u102 102) u120 120)⟩,⟨Z3320,(R (zp false [24,29,30] [] 0 0 (by decide)) u94 94),Z3320,Z3320⟩⟩,⟨⟨(R u16 Z787 16),(zp true [11,35,47] [] 0 0 (by decide)),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1439,(R (R (R (zp true [47,59,62] [] 0 0 (by decide)) u63 63) u124 124) u127 127),Z1439,Z1439⟩,⟨bk109.2.1.1.1.2,(zp false [17,18,20] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3589,(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z160,(R (zp true [7,37] [32] 0 1 (by decide)) u102 102),Z160,Z160⟩,⟨Z1033,(R (zp true [19,25,31] [] 0 0 (by decide)) u90 90),Z1033,Z1033⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [27,51] [46] 0 1 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨Z2670,(zp false [18,23,39] [] 0 0 (by decide)),Z2670,Z2670⟩⟩,⟨⟨Z341,(R (zp true [7,14,25] [] 0 0 (by decide)) u90 90),Z341,Z341⟩,⟨Z1192,(R (zp true [25,26,31] [] 0 0 (by decide)) u90 90),Z1192,Z1192⟩,⟨(R Z1966 u6 6),(zp false [3,20,54] [] 0 0 (by decide)),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2946,(zp false [20,53,57] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [11,14,41] [] 0 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1360,(R (zp true [28,37,47] [] 0 0 (by decide)) u102 102),Z1360,Z1360⟩,⟨(R Z2203 u110 110),(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z3384,(zp false [24,53,63] [] 0 0 (by decide)),Z3384,Z3384⟩⟩,⟨⟨(R (R (R Z930 u81 81) u86 86) u90 90),(R (zp true [14,19,25] [] 0 0 (by decide)) u90 90),(R (R (R Z930 u81 81) u86 86) u90 90),(R (R (R Z930 u81 81) u86 86) u90 90)⟩,⟨Z1477,(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),Z1477,Z1477⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [17,20,53] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3653,(zp false [33,39,53] [] 0 0 (by decide)),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 42 5 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R Z983 u81 81),(R (zp true [14,25,35] [] 0 0 (by decide)) u90 90),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1578,(zp false [17,53] [40] 1 0 (by decide)),Z1578,Z1578⟩,⟨bk113.1.1.2.2.2.2,(zp false [17,24,54] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨Z185,(R (zp true [25,31] [32] 0 1 (by decide)) u90 90),Z185,Z185⟩,⟨(R u22 Z1099 22),(R (zp true [19,31,59] [] 0 0 (by decide)) u124 124),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨bk107.1.1.2.2.1.1,(zp false [39,54] [46] 0 1 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨(R u56 (R u22 Z2750 22) 56),(zp false [20,23,24] [] 0 0 (by decide)),(R u56 (R u22 Z2750 22) 56),(R u56 (R u22 Z2750 22) 56)⟩⟩,⟨⟨(R u16 Z371 16),(R (zp true [7,25,26] [] 0 0 (by decide)) u90 90),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u56 Z1221 56),(R (R (R (zp true [25,35,62] [] 0 0 (by decide)) u63 63) u90 90) u127 127),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2044,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),Z2044,Z2044⟩,⟨Z3074,(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),Z3074,Z3074⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [11,25,35] [] 0 0 (by decide)) u90 90),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1401,(R (R (zp true [31,41,62] [] 0 0 (by decide)) u63 63) u127 127),Z1401,Z1401⟩,⟨bk107.1.2.1.2.2.2,(zp false [9,17,63] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3489,(zp false [27,51,53] [] 0 0 (by decide)),Z3489,Z3489⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 51 5 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1000,(R (zp true [14,28,37] [] 0 0 (by decide)) u102 102),Z1000,Z1000⟩,⟨Z1612,(zp false [20,39] [40] 1 0 (by decide)),Z1612,Z1612⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (R (zp true [35,62] [32] 0 1 (by decide)) u63 63) u127 127),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1158,(R (zp true [22,25,28] [] 0 0 (by decide)) u90 90),Z1158,Z1158⟩,⟨Z1862,(zp false [3,17,20] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨(R u56 Z2843 56),(zp false [20,27,51] [] 0 0 (by decide)),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (zp true [7,31,37] [] 0 0 (by decide)) u102 102),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1293,(zp true [26,28,41] [] 0 0 (by decide)),Z1293,Z1293⟩,⟨(R u56 Z2063 56),(zp false [3,39,57] [] 0 0 (by decide)),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u126 (R (R Z3208 u94 94) u110 110) 126),(zp false [23,51,53] [] 0 0 (by decide)),(R u126 (R (R Z3208 u94 94) u110 110) 126),(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩⟩,⟨⟨Z764,(zp true [11,28,41] [] 0 0 (by decide)),Z764,Z764⟩,⟨Z1423,(R (R (R (zp true [37,38,62] [] 0 0 (by decide)) u63 63) u102 102) u127 127),Z1423,Z1423⟩,⟨bk107.2.1.2.1.2.1,(zp false [9,27,39] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3524,(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),Z3524,Z3524⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 59 2 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1021,(zp true [14,41,47] [] 0 0 (by decide)),Z1021,Z1021⟩,⟨(R u16 Z1641 16),(zp false [23,51] [40] 1 0 (by decide)),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨bk113.2.1.2.1.1,(zp false [17,51,53] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z325,(zp true [7,11,19] [] 0 0 (by decide)),Z325,Z325⟩,⟨Z1180,(zp true [22,31,47] [] 0 0 (by decide)),Z1180,Z1180⟩,⟨Z1886,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),Z1886,Z1886⟩,⟨(R u56 Z2859 56),(zp false [20,33,39] [] 0 0 (by decide)),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z512,(R (zp true [7,41,59] [] 0 0 (by decide)) u124 124),Z512,Z512⟩,⟨Z1318,(R (zp true [26,47,59] [] 0 0 (by decide)) u124 124),Z1318,Z1318⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [6,20,23] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z3326,(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),Z3326,Z3326⟩⟩,⟨⟨(R u16 Z797 16),(R (zp true [11,37,41] [] 0 0 (by decide)) u102 102),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1456,(zp false [3,27] [46] 0 1 (by decide)),Z1456,Z1456⟩,⟨bk109.1.2.1.2.1,(zp false [17,18,39] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3613,(R (zp false [29,54,63] [] 0 0 (by decide)) u94 94),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z164,(R (R (zp true [11,62] [32] 0 1 (by decide)) u63 63) u127 127),Z164,Z164⟩,⟨Z1037,(R (zp true [19,25,41] [] 0 0 (by decide)) u90 90),Z1037,Z1037⟩,⟨Z1731,(R (zp false [29,30] [40] 1 0 (by decide)) u94 94),Z1731,Z1731⟩,⟨(R Z2678 u124 124),(zp false [18,24,51] [] 0 0 (by decide)),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z345,(zp true [7,14,38] [] 0 0 (by decide)),Z345,Z345⟩,⟨Z1196,(R (R (zp true [25,26,59] [] 0 0 (by decide)) u90 90) u124 124),Z1196,Z1196⟩,⟨Z2006,(zp false [3,23,30] [] 0 0 (by decide)),Z2006,Z2006⟩,⟨Z2962,(zp false [23,24,33] [] 0 0 (by decide)),Z2962,Z2962⟩⟩,⟨⟨(R u16 Z577 16),(R (zp true [11,19,25] [] 0 0 (by decide)) u90 90),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1368,(R (zp true [28,41,59] [] 0 0 (by decide)) u124 124),Z1368,Z1368⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z3401,(R (zp false [27,29,33] [] 0 0 (by decide)) u94 94),Z3401,Z3401⟩⟩,⟨⟨(R (R (R Z934 u81 81) u86 86) u90 90),(zp true [14,19,38] [] 0 0 (by decide)),(R (R (R Z934 u81 81) u86 86) u90 90),(R (R (R Z934 u81 81) u86 86) u90 90)⟩,⟨Z1507,(zp false [9,20] [40] 1 0 (by decide)),Z1507,Z1507⟩,⟨(R (R Z2483 u80 80) u110 110),(zp false [17,23,24] [] 0 0 (by decide)),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,⟨Z3672,(zp false [33,53,57] [] 0 0 (by decide)),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 47 1 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R Z988 u81 81),(R (zp true [14,25,47] [] 0 0 (by decide)) u90 90),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1586,(zp false [18,23] [46] 0 1 (by decide)),Z1586,Z1586⟩,⟨bk49.1.2.1.2.2.2,(zp false [17,27,30] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨Z189,(R (R (R (zp true [25,62] [32] 0 1 (by decide)) u63 63) u90 90) u127 127),Z189,Z189⟩,⟨(R u22 Z1106 22),(zp true [19,35,47] [] 0 0 (by decide)),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z1833,(zp false [51,63] [46] 0 1 (by decide)),Z1833,Z1833⟩,⟨(R u56 Z2793 56),(zp false [20,23,33] [] 0 0 (by decide)),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨(R u70 Z383 70),(R (zp true [7,25,41] [] 0 0 (by decide)) u90 90),(R u70 Z383 70),(R u70 Z383 70)⟩,⟨Z1244,(R (R (R (R (zp true [25,37,62] [] 0 0 (by decide)) u63 63) u90 90) u102 102) u127 127),Z1244,Z1244⟩,⟨Z2049,(R (zp false [3,29,63] [] 0 0 (by decide)) u94 94),Z2049,Z2049⟩,⟨Z3078,(R (zp false [23,29,63] [] 0 0 (by decide)) u94 94),Z3078,Z3078⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (zp true [11,25,47] [] 0 0 (by decide)) u90 90),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1408,(R (zp true [35,37,38] [] 0 0 (by decide)) u102 102),Z1408,Z1408⟩,⟨Z2242,(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),Z2242,Z2242⟩,⟨Z3496,(zp false [27,53,63] [] 0 0 (by decide)),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.2.2 70),(zb 55 1 (by decide)),(R u70 bk65.1.2.1.2.2.2 70),(R u70 bk65.1.2.1.2.2.2 70)⟩,⟨Z1004,(R (R (zp true [14,28,62] [] 0 0 (by decide)) u63 63) u127 127),Z1004,Z1004⟩,⟨(R Z1621 u127 127),(zp false [20,53] [40] 1 0 (by decide)),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨bk113.2.1.1.1.1,(zp false [17,30,51] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),(R (R (zp true [37,59] [32] 0 1 (by decide)) u102 102) u124 124),(R u78 (R u70 Z284 70) 78),(R u78 (R u70 Z284 70) 78)⟩,⟨Z1162,(R (zp true [22,25,38] [] 0 0 (by decide)) u90 90),Z1162,Z1162⟩,⟨Z1870,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),Z1870,Z1870⟩,⟨(R u56 Z2847 56),(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z475,(R (zp true [7,35,37] [] 0 0 (by decide)) u102 102),Z475,Z475⟩,⟨(R (R Z1305 u81 81) u90 90),(zp true [26,31,41] [] 0 0 (by decide)),(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨(R u56 Z2069 56),(R (zp false [6,9,29] [] 0 0 (by decide)) u94 94),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u56 Z3281 56),(zp false [23,53,54] [] 0 0 (by decide)),(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩,⟨⟨(R Z774 u80 80),(R (zp true [11,31,37] [] 0 0 (by decide)) u102 102),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1429,(R (R (R (zp true [37,47,62] [] 0 0 (by decide)) u63 63) u102 102) u127 127),Z1429,Z1429⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [9,29,39] [] 0 0 (by decide)) u94 94),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3564,(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),Z3564,Z3564⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 59 5 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1025,(R (R (zp true [14,47,62] [] 0 0 (by decide)) u63 63) u127 127),Z1025,Z1025⟩,⟨Z1658,(zp false [23,53] [46] 0 1 (by decide)),Z1658,Z1658⟩,⟨bk113.2.1.1.1.2.1,(zp false [17,53,57] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z330,(zp true [7,11,35] [] 0 0 (by decide)),Z330,Z330⟩,⟨Z1184,(R (zp true [22,37,47] [] 0 0 (by decide)) u102 102),Z1184,Z1184⟩,⟨Z1890,(zp false [3,18,54] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨(R u56 Z2865 56),(zp false [20,39,51] [] 0 0 (by decide)),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (R (R (zp true [7,59,62] [] 0 0 (by decide)) u63 63) u124 124) u127 127),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1322,(R (zp true [28,31,37] [] 0 0 (by decide)) u102 102),Z1322,Z1322⟩,⟨Z2175,(zp false [6,23,51] [] 0 0 (by decide)),Z2175,Z2175⟩,⟨Z3339,(zp false [24,30,53] [] 0 0 (by decide)),Z3339,Z3339⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [11,38,47] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R (R Z1463 u90 90) u124 124),(zp false [3,39] [40] 1 0 (by decide)),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨bk45.2.2.1.1.2.1,(zp false [17,20,23] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3619,(zp false [30,39,53] [] 0 0 (by decide)),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z172,(zp true [14,35] [32] 0 1 (by decide)),Z172,Z172⟩,⟨Z1041,(zp true [19,26,41] [] 0 0 (by decide)),Z1041,Z1041⟩,⟨Z1756,(R (zp false [29,39] [46] 0 1 (by decide)) u94 94),Z1756,Z1756⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z349,(R (R (zp true [7,14,62] [] 0 0 (by decide)) u63 63) u127 127),Z349,Z349⟩,⟨Z1200,(R (zp true [25,28,47] [] 0 0 (by decide)) u90 90),Z1200,Z1200⟩,⟨Z2020,(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),Z2020,Z2020⟩,⟨(R u126 Z2978 126),(zp false [23,24,63] [] 0 0 (by decide)),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z593,(zp true [11,19,47] [] 0 0 (by decide)),Z593,Z593⟩,⟨Z1383,(R (R (R (zp true [28,59,62] [] 0 0 (by decide)) u63 63) u124 124) u127 127),Z1383,Z1383⟩,⟨(R u43 Z2225 43),(zp false [6,39,53] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3432,(R (zp false [27,29,54] [] 0 0 (by decide)) u94 94),Z3432,Z3432⟩⟩,⟨⟨Z958,(R (R (zp true [14,19,62] [] 0 0 (by decide)) u63 63) u127 127),Z958,Z958⟩,⟨(R Z1515 u94 94),(zp false [17,23] [40] 1 0 (by decide)),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨bk49.1.1.1.1.2.2,(zp false [17,23,33] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3683,(zp false [39,51,63] [] 0 0 (by decide)),Z3683,Z3683⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 41 1 (by decide)),(zp false [39,54,63] [] 0 0 (by decide)),bk1.1.1.1.2.1⟩,⟨Z968,(zp true [14,22,35] [] 0 0 (by decide)),Z968,Z968⟩,⟨(R u22 Z1524 22),(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),(R u22 Z1524 22),(R u22 Z1524 22)⟩,⟨bk113.1.1.1.2.2.1,(zp false [17,23,57] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨Z177,(R (zp true [19,25] [32] 0 1 (by decide)) u90 90),Z177,Z177⟩,⟨(R (R Z1089 u81 81) u86 86),(zp true [19,28,47] [] 0 0 (by decide)),(R (R Z1089 u81 81) u86 86),(R (R Z1089 u81 81) u86 86)⟩,⟨(R Z1780 u102 102),(R (zp false [29,54] [40] 1 0 (by decide)) u94 94),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨bk113.2.2.1.1.1,(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨(R u16 Z358 16),(zp true [7,19,47] [] 0 0 (by decide)),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u56 Z1210 56),(R (zp true [25,31,41] [] 0 0 (by decide)) u90 90),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2028,(zp false [3,27,39] [] 0 0 (by decide)),Z2028,Z2028⟩,⟨bk107.2.2.1.2.2.2,(zp false [23,27,51] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z611,(zp true [11,22,35] [] 0 0 (by decide)),Z611,Z611⟩,⟨Z1390,(R (zp true [31,37,41] [] 0 0 (by decide)) u102 102),Z1390,Z1390⟩,⟨bk107.1.2.2.2.1.1,(zp false [9,17,24] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z3460,(zp false [27,30,53] [] 0 0 (by decide)),Z3460,Z3460⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 48 1 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z993,(zp true [14,26,35] [] 0 0 (by decide)),Z993,Z993⟩,⟨Z1600,(zp false [20,24] [40] 1 0 (by decide)),Z1600,Z1600⟩,⟨bk49.1.2.2.1.2.1,(zp false [17,27,57] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨Z194,(zp true [31,47] [32] 0 1 (by decide)),Z194,Z194⟩,⟨Z1149,(R (R (zp true [19,38,62] [] 0 0 (by decide)) u63 63) u127 127),Z1149,Z1149⟩,⟨Z1850,(zp false [3,6,30] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨(R (R Z2834 u120 120) u127 127),(zp false [20,23,57] [] 0 0 (by decide)),(R (R Z2834 u120 120) u127 127),(R (R Z2834 u120 120) u127 127)⟩⟩,⟨⟨(R u70 Z392 70),(zp true [7,26,47] [] 0 0 (by decide)),(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R (R Z1253 u86 86) u120 120),(R (R (zp true [25,41,59] [] 0 0 (by decide)) u90 90) u124 124),(R (R Z1253 u86 86) u120 120),(R (R Z1253 u86 86) u120 120)⟩,⟨(R u56 Z2055 56),(zp false [3,33,39] [] 0 0 (by decide)),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨bk109.2.2.1.2.2.1,(zp false [23,33,39] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [11,26,35] [] 0 0 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1414,(R (R (zp true [35,38,62] [] 0 0 (by decide)) u63 63) u127 127),Z1414,Z1414⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [9,24,29] [] 0 0 (by decide)) u94 94),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z3505,(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z88,(zb 57 0 (by decide)),Z88,Z88⟩,⟨Z1009,(zp true [14,35,41] [] 0 0 (by decide)),Z1009,Z1009⟩,⟨Z1626,(zp false [20,63] [40] 1 0 (by decide)),Z1626,Z1626⟩,⟨bk49.2.1.2.1.2.1,(zp false [17,33,51] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z310,(R (R (zp true [41,62] [16] 0 0 (by decide)) u63 63) u127 127),Z310,Z310⟩,⟨Z1167,(zp true [22,26,31] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨Z1879,(zp false [3,17,53] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨(R u56 Z2852 56),(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R Z485 u14 14),(R (zp true [7,37,38] [] 0 0 (by decide)) u102 102),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1311,(R (R (zp true [26,35,62] [] 0 0 (by decide)) u63 63) u127 127),Z1311,Z1311⟩,⟨(R (R Z2096 u102 102) u120 120),(zp false [6,17,39] [] 0 0 (by decide)),(R (R Z2096 u102 102) u120 120),(R (R Z2096 u102 102) u120 120)⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),(zp false [24,27,53] [] 0 0 (by decide)),(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u16 Z784 16),(R (R (zp true [11,31,62] [] 0 0 (by decide)) u63 63) u127 127),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1435,(R (zp true [41,47,59] [] 0 0 (by decide)) u124 124),Z1435,Z1435⟩,⟨(R u45 Z2312 45),(R (zp false [9,29,63] [] 0 0 (by decide)) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3581,(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),Z3581,Z3581⟩⟩⟩,⟨⟨⟨Z157,(zp true [7,11] [32] 0 1 (by decide)),Z157,Z157⟩,⟨Z1030,(R (zp true [19,22,59] [] 0 0 (by decide)) u124 124),Z1030,Z1030⟩,⟨(R (R Z1674 u80 80) u94 94),(zp false [27,30] [40] 0 0 (by decide)),(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨Z2648,(zp false [18,20,53] [] 0 0 (by decide)),Z2648,Z2648⟩⟩,⟨⟨Z335,(R (R (zp true [7,11,62] [] 0 0 (by decide)) u63 63) u127 127),Z335,Z335⟩,⟨Z1189,(R (R (zp true [22,47,62] [] 0 0 (by decide)) u63 63) u127 127),Z1189,Z1189⟩,⟨Z1955,(zp false [3,20,39] [] 0 0 (by decide)),Z1955,Z1955⟩,⟨bk113.2.2.2.1.2.1,(zp false [20,51,53] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [11,14,31] [] 0 0 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1327,(R (R (zp true [28,35,62] [] 0 0 (by decide)) u63 63) u127 127),Z1327,Z1327⟩,⟨Z2197,(zp false [6,27,53] [] 0 0 (by decide)),Z2197,Z2197⟩,⟨Z3357,(zp false [24,39,63] [] 0 0 (by decide)),Z3357,Z3357⟩⟩,⟨⟨(R u22 Z894 22),(R (zp true [11,47,59] [] 0 0 (by decide)) u124 124),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1468,(zp false [6,20] [40] 1 0 (by decide)),Z1468,Z1468⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [17,20,33] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3637,(zp false [30,53,57] [] 0 0 (by decide)),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 42 2 (by decide)),(zp false [51,57,63] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨Z972,(R (zp true [14,25,26] [] 0 0 (by decide)) u90 90),Z972,Z972⟩,⟨Z1574,(zp false [17,39] [46] 0 1 (by decide)),Z1574,Z1574⟩,⟨bk113.1.1.2.2.1,(zp false [17,24,30] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨Z182,(zp true [22,47] [32] 0 1 (by decide)),Z182,Z182⟩,⟨(R Z1094 u81 81),(zp true [19,31,38] [] 0 0 (by decide)),(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨bk43.1.1.2.1.2.2,(zp false [30,54] [40] 1 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.2.1.2.2.2.2,(zp false [18,39,51] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R u16 Z362 16),(zp true [7,22,47] [] 0 0 (by decide)),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R u56 (R u22 Z1217 22) 56),(R (R (zp true [25,35,37] [] 0 0 (by decide)) u90 90) u102 102),(R u56 (R u22 Z1217 22) 56),(R u56 (R u22 Z1217 22) 56)⟩,⟨Z2035,(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),Z2035,Z2035⟩,⟨Z3067,(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),Z3067,Z3067⟩⟩,⟨⟨Z615,(R (R (zp true [11,22,62] [] 0 0 (by decide)) u63 63) u127 127),Z615,Z615⟩,⟨Z1394,(zp true [31,38,47] [] 0 0 (by decide)),Z1394,Z1394⟩,⟨bk107.2.1.1.1.2.2,(zp false [9,17,39] [] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z3472,(zp false [27,39,53] [] 0 0 (by decide)),Z3472,Z3472⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 51 1 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z997,(R (zp true [14,26,59] [] 0 0 (by decide)) u124 124),Z997,Z997⟩,⟨Z1606,(zp false [20,30] [40] 1 0 (by decide)),Z1606,Z1606⟩,⟨bk113.1.2.2.1.1,(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.2 70),(R (zp true [35,37] [32] 0 1 (by decide)) u102 102),(R u70 bk65.2.2.1.1.2.2 70),(R u70 bk65.2.2.1.1.2.2 70)⟩,⟨Z1154,(R (R (zp true [19,47,62] [] 0 0 (by decide)) u63 63) u127 127),Z1154,Z1154⟩,⟨Z1856,(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),Z1856,Z1856⟩,⟨(R Z2839 u127 127),(zp false [20,24,53] [] 0 0 (by decide)),(R Z2839 u127 127),(R Z2839 u127 127)⟩⟩,⟨⟨Z406,(zp true [7,28,47] [] 0 0 (by decide)),Z406,Z406⟩,⟨Z1276,(R (R (R (R (zp true [25,59,62] [] 0 0 (by decide)) u63 63) u90 90) u124 124) u127 127),Z1276,Z1276⟩,⟨Z2060,(zp false [3,39,51] [] 0 0 (by decide)),Z2060,Z2060⟩,⟨(R u126 Z3189 126),(zp false [23,39,54] [] 0 0 (by decide)),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨(R u16 Z729 16),(R (R (zp true [11,26,62] [] 0 0 (by decide)) u63 63) u127 127),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1419,(R (R (zp true [35,47,62] [] 0 0 (by decide)) u63 63) u127 127),Z1419,Z1419⟩,⟨bk43.2.1.1.2.2.1,(zp false [9,24,57] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3519,(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),Z3519,Z3519⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(m.conC 2 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨Z1018,(R (R (zp true [14,37,59] [] 0 0 (by decide)) u102 102) u124 124),Z1018,Z1018⟩,⟨Z1636,(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),Z1636,Z1636⟩,⟨bk113.2.1.2.1.2.2,(zp false [17,39,54] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z321,(R (R (zp true [47,62] [32] 0 1 (by decide)) u63 63) u127 127),Z321,Z321⟩,⟨Z1177,(zp true [22,28,47] [] 0 0 (by decide)),Z1177,Z1177⟩,⟨Z1883,(zp false [3,18,23] [] 0 0 (by decide)),Z1883,Z1883⟩,⟨(R u56 Z2856 56),(zp false [20,30,51] [] 0 0 (by decide)),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u78 Z498 78),(zp true [7,38,47] [] 0 0 (by decide)),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1315,(R (R (zp true [26,38,62] [] 0 0 (by decide)) u63 63) u127 127),Z1315,Z1315⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z3322,(R (zp false [24,29,33] [] 0 0 (by decide)) u94 94),Z3322,Z3322⟩⟩,⟨⟨(R u16 Z794 16),(R (zp true [11,35,59] [] 0 0 (by decide)) u124 124),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1444,(zp false [3,17] [40] 1 0 (by decide)),Z1444,Z1444⟩,⟨bk109.1.2.1.2.2.2,(zp false [17,18,23] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3609,(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z161,(zp true [7,47] [32] 0 1 (by decide)),Z161,Z161⟩,⟨Z1034,(R (zp true [19,25,35] [] 0 0 (by decide)) u90 90),Z1034,Z1034⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [27,53] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨(R (R Z2675 u120 120) u124 124),(zp false [18,23,51] [] 0 0 (by decide)),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z342,(zp true [7,14,28] [] 0 0 (by decide)),Z342,Z342⟩,⟨Z1193,(R (R (zp true [25,26,37] [] 0 0 (by decide)) u90 90) u102 102),Z1193,Z1193⟩,⟨(R Z1967 u6 6),(zp false [3,20,63] [] 0 0 (by decide)),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2950,(zp false [20,53,63] [] 0 0 (by decide)),Z2950,Z2950⟩⟩,⟨⟨Z559,(zp true [11,14,47] [] 0 0 (by decide)),Z559,Z559⟩,⟨Z1361,(R (R (zp true [28,37,59] [] 0 0 (by decide)) u102 102) u124 124),Z1361,Z1361⟩,⟨(R Z2204 u110 110),(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z3385,(zp false [24,54,57] [] 0 0 (by decide)),Z3385,Z3385⟩⟩,⟨⟨(R (R (R Z931 u81 81) u86 86) u90 90),(zp true [14,19,31] [] 0 0 (by decide)),(R (R (R Z931 u81 81) u86 86) u90 90),(R (R (R Z931 u81 81) u86 86) u90 90)⟩,⟨Z1490,(zp false [6,30] [40] 1 0 (by decide)),Z1490,Z1490⟩,⟨Z2435,(zp false [17,20,54] [] 0 0 (by decide)),Z2435,Z2435⟩,⟨Z3654,(zp false [33,39,63] [] 0 0 (by decide)),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 44 0 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R Z984 u81 81),(R (R (zp true [14,25,37] [] 0 0 (by decide)) u90 90) u102 102),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1580,(zp false [17,53] [46] 0 1 (by decide)),Z1580,Z1580⟩,⟨bk113.1.2.1.1.2.2,(zp false [17,24,57] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨Z186,(R (zp true [25,35] [32] 0 1 (by decide)) u90 90),Z186,Z186⟩,⟨(R u22 Z1100 22),(R (R (zp true [19,31,62] [] 0 0 (by decide)) u63 63) u127 127),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨bk107.1.1.2.2.2.2,(zp false [39,63] [46] 0 1 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨(R (R (R Z2783 u86 86) u102 102) u120 120),(zp false [20,23,27] [] 0 0 (by decide)),(R (R (R Z2783 u86 86) u102 102) u120 120),(R (R (R Z2783 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u16 Z373 16),(R (zp true [7,25,28] [] 0 0 (by decide)) u90 90),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1232,(R (R (zp true [25,37,38] [] 0 0 (by decide)) u90 90) u102 102),Z1232,Z1232⟩,⟨Z2046,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),Z2046,Z2046⟩,⟨Z3075,(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),Z3075,Z3075⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R (zp true [11,25,37] [] 0 0 (by decide)) u90 90) u102 102),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1403,(R (zp true [31,47,59] [] 0 0 (by decide)) u124 124),Z1403,Z1403⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [9,18,29] [] 0 0 (by decide)) u94 94),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3491,(zp false [27,51,63] [] 0 0 (by decide)),Z3491,Z3491⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 54 0 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1001,(zp true [14,28,41] [] 0 0 (by decide)),Z1001,Z1001⟩,⟨Z1615,(zp false [20,39] [46] 0 1 (by decide)),Z1615,Z1615⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(R (zp true [37,38] [32] 0 1 (by decide)) u102 102),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1159,(R (zp true [22,25,31] [] 0 0 (by decide)) u90 90),Z1159,Z1159⟩,⟨Z1863,(zp false [3,17,23] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨(R u56 Z2844 56),(zp false [20,27,53] [] 0 0 (by decide)),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [7,31,47] [] 0 0 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R (R Z1301 u81 81) u90 90),(zp true [26,28,47] [] 0 0 (by decide)),(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨(R u56 Z2065 56),(zp false [3,51,53] [] 0 0 (by decide)),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u126 (R (R Z3209 u94 94) u110 110) 126),(zp false [23,51,54] [] 0 0 (by decide)),(R u126 (R (R Z3209 u94 94) u110 110) 126),(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩⟩,⟨⟨Z767,(zp true [11,28,47] [] 0 0 (by decide)),Z767,Z767⟩,⟨Z1425,(R (zp true [37,41,47] [] 0 0 (by decide)) u102 102),Z1425,Z1425⟩,⟨bk107.2.1.2.1.1,(zp false [9,27,57] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3555,(R (zp false [29,33,57] [] 0 0 (by decide)) u94 94),Z3555,Z3555⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(m.conC 8 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1022,(R (zp true [14,41,59] [] 0 0 (by decide)) u124 124),Z1022,Z1022⟩,⟨(R u16 Z1642 16),(zp false [23,51] [46] 0 1 (by decide)),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨bk113.2.1.1.2.2.1,(zp false [17,51,54] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨Z326,(R (zp true [7,11,25] [] 0 0 (by decide)) u90 90),Z326,Z326⟩,⟨Z1181,(R (zp true [22,31,59] [] 0 0 (by decide)) u124 124),Z1181,Z1181⟩,⟨Z1887,(zp false [3,18,39] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨(R u56 Z2860 56),(zp false [20,33,51] [] 0 0 (by decide)),(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (R (zp true [7,41,62] [] 0 0 (by decide)) u63 63) u127 127),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1319,(R (R (zp true [26,47,62] [] 0 0 (by decide)) u63 63) u127 127),Z1319,Z1319⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z3333,(R (zp false [24,29,54] [] 0 0 (by decide)) u94 94),Z3333,Z3333⟩⟩,⟨⟨(R u16 (R Z798 u14 14) 16),(R (zp true [11,37,47] [] 0 0 (by decide)) u102 102),(R u16 (R Z798 u14 14) 16),(R u16 (R Z798 u14 14) 16)⟩,⟨(R Z1460 u90 90),(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨bk109.1.2.1.1.2,(zp false [17,18,51] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3614,(R (zp false [29,57,63] [] 0 0 (by decide)) u94 94),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z165,(R (zp true [14,25] [32] 0 1 (by decide)) u90 90),Z165,Z165⟩,⟨Z1038,(R (zp true [19,25,47] [] 0 0 (by decide)) u90 90),Z1038,Z1038⟩,⟨Z1742,(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),Z1742,Z1742⟩,⟨(R (R Z2679 u120 120) u124 124),(R (zp false [18,27,29] [] 0 0 (by decide)) u94 94),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z346,(zp true [7,14,41] [] 0 0 (by decide)),Z346,Z346⟩,⟨Z1197,(R (R (R (zp true [25,26,62] [] 0 0 (by decide)) u63 63) u90 90) u127 127),Z1197,Z1197⟩,⟨Z2015,(zp false [3,23,39] [] 0 0 (by decide)),Z2015,Z2015⟩,⟨(R Z2968 u62 62),(zp false [23,24,39] [] 0 0 (by decide)),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨Z579,(zp true [11,19,31] [] 0 0 (by decide)),Z579,Z579⟩,⟨Z1369,(R (R (zp true [28,41,62] [] 0 0 (by decide)) u63 63) u127 127),Z1369,Z1369⟩,⟨bk43.2.1.1.1.1,(R (zp false [6,29,63] [] 0 0 (by decide)) u94 94),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z3412,(R (zp false [27,29,39] [] 0 0 (by decide)) u94 94),Z3412,Z3412⟩⟩,⟨⟨Z936,(zp true [14,19,41] [] 0 0 (by decide)),Z936,Z936⟩,⟨Z1510,(zp false [17,18] [46] 0 1 (by decide)),Z1510,Z1510⟩,⟨(R (R Z2484 u80 80) u110 110),(zp false [17,23,27] [] 0 0 (by decide)),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨Z3675,(zp false [39,51,53] [] 0 0 (by decide)),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 47 2 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z989,(R (R (zp true [14,25,59] [] 0 0 (by decide)) u90 90) u124 124),Z989,Z989⟩,⟨Z1589,(R (zp false [18,29] [46] 0 1 (by decide)) u94 94),Z1589,Z1589⟩,⟨bk49.1.2.2.1.1,(zp false [17,27,39] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨Z190,(zp true [26,41] [32] 0 1 (by decide)),Z190,Z190⟩,⟨(R u22 Z1108 22),(R (R (zp true [19,35,62] [] 0 0 (by decide)) u63 63) u127 127),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1837,(zp false [54,63] [46] 0 1 (by decide)),Z1837,Z1837⟩,⟨(R u56 Z2797 56),(zp false [20,23,39] [] 0 0 (by decide)),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z385,(R (zp true [7,25,47] [] 0 0 (by decide)) u90 90),Z385,Z385⟩,⟨(R (R Z1249 u86 86) u120 120),(R (zp true [25,38,47] [] 0 0 (by decide)) u90 90),(R (R Z1249 u86 86) u120 120),(R (R Z1249 u86 86) u120 120)⟩,⟨Z2050,(zp false [3,30,39] [] 0 0 (by decide)),Z2050,Z2050⟩,⟨Z3105,(zp false [23,30,33] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (R (zp true [11,25,59] [] 0 0 (by decide)) u90 90) u124 124),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1409,(R (zp true [35,37,47] [] 0 0 (by decide)) u102 102),Z1409,Z1409⟩,⟨bk43.2.1.2.1.2.2,(zp false [9,20,39] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3498,(zp false [27,54,63] [] 0 0 (by decide)),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.1 70),(zb 55 2 (by decide)),(R u70 bk65.1.2.2.1.1 70),(R u70 bk65.1.2.2.1.1 70)⟩,⟨Z1005,(R (zp true [14,31,37] [] 0 0 (by decide)) u102 102),Z1005,Z1005⟩,⟨(R Z1622 u127 127),(zp false [20,53] [46] 0 0 (by decide)),(R Z1622 u127 127),(R Z1622 u127 127)⟩,⟨bk113.1.2.2.2.2.2,(zp false [17,30,53] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨(R (R (R u70 Z296 70) u86 86) u102 102),(R (R (R (zp true [37,62] [32] 0 1 (by decide)) u63 63) u102 102) u127 127),(R (R (R u70 Z296 70) u86 86) u102 102),(R (R (R u70 Z296 70) u86 86) u102 102)⟩,⟨Z1163,(R (zp true [22,25,41] [] 0 0 (by decide)) u90 90),Z1163,Z1163⟩,⟨Z1873,(zp false [3,17,30] [] 0 0 (by decide)),Z1873,Z1873⟩,⟨(R u56 Z2848 56),(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),(R u56 Z2848 56),(R u56 Z2848 56)⟩⟩,⟨⟨Z479,(zp true [7,35,38] [] 0 0 (by decide)),Z479,Z479⟩,⟨(R Z1306 u81 81),(R (zp true [26,31,59] [] 0 0 (by decide)) u124 124),(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨Z2080,(zp false [6,17,20] [] 0 0 (by decide)),Z2080,Z2080⟩,⟨(R u56 Z3282 56),(zp false [23,53,57] [] 0 0 (by decide)),(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩,⟨⟨(R Z775 u80 80),(zp true [11,31,38] [] 0 0 (by decide)),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1431,(R (R (R (R (zp true [37,59,62] [] 0 0 (by decide)) u63 63) u102 102) u124 124) u127 127),Z1431,Z1431⟩,⟨(R Z2294 u124 124),(R (zp false [9,29,51] [] 0 0 (by decide)) u94 94),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3572,(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),Z3572,Z3572⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(m.conC 0 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1026,(R (R (R (zp true [14,59,62] [] 0 0 (by decide)) u63 63) u124 124) u127 127),Z1026,Z1026⟩,⟨Z1660,(R (zp false [24,29] [46] 0 1 (by decide)) u94 94),Z1660,Z1660⟩,⟨Z2628,(zp false [17,53,63] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨Z331,(R (zp true [7,11,37] [] 0 0 (by decide)) u102 102),Z331,Z331⟩,⟨Z1185,(R (R (R (zp true [22,37,62] [] 0 0 (by decide)) u63 63) u102 102) u127 127),Z1185,Z1185⟩,⟨bk45.1.1.2.2.1,(zp false [3,20,23] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R u56 Z2866 56),(zp false [20,39,53] [] 0 0 (by decide)),(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [11,14,19] [] 0 0 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1323,(zp true [28,31,41] [] 0 0 (by decide)),Z1323,Z1323⟩,⟨Z2176,(zp false [6,23,53] [] 0 0 (by decide)),Z2176,Z2176⟩,⟨Z3351,(zp false [24,30,57] [] 0 0 (by decide)),Z3351,Z3351⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [11,38,62] [] 0 0 (by decide)) u63 63) u127 127),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R Z1464 u124 124),(zp false [3,39] [46] 0 0 (by decide)),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨bk45.2.2.1.1.1,(zp false [17,20,24] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3620,(zp false [30,39,63] [] 0 0 (by decide)),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z173,(R (zp true [14,37] [32] 0 1 (by decide)) u102 102),Z173,Z173⟩,⟨(R u22 Z1044 22),(zp true [19,26,47] [] 0 0 (by decide)),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z1771,(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),Z1771,Z1771⟩,⟨bk49.2.2.1.2.1,(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z350,(R (zp true [7,19,25] [] 0 0 (by decide)) u90 90),Z350,Z350⟩,⟨Z1201,(R (R (R (zp true [25,28,62] [] 0 0 (by decide)) u63 63) u90 90) u127 127),Z1201,Z1201⟩,⟨Z2021,(zp false [3,24,39] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨(R u126 Z2989 126),(R (zp false [23,27,29] [] 0 0 (by decide)) u94 94),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z594,(R (zp true [11,19,59] [] 0 0 (by decide)) u124 124),Z594,Z594⟩,⟨Z1385,(zp true [31,35,41] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨bk107.1.2.2.2.2.1,(zp false [6,39,63] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z3433,(R (zp false [27,29,57] [] 0 0 (by decide)) u94 94),Z3433,Z3433⟩⟩,⟨⟨Z959,(R (zp true [14,22,25] [] 0 0 (by decide)) u90 90),Z959,Z959⟩,⟨(R Z1516 u94 94),(zp false [17,23] [46] 0 1 (by decide)),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨bk49.1.1.2.1.2.1,(zp false [17,23,39] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3684,(zp false [39,53,54] [] 0 0 (by decide)),Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 41 3 (by decide)),(zp false [39,57,63] [] 0 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨Z969,(zp true [14,22,47] [] 0 0 (by decide)),Z969,Z969⟩,⟨(R u22 Z1530 22),(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),(R u22 Z1530 22),(R u22 Z1530 22)⟩,⟨bk113.1.1.1.2.2.2,(zp false [17,23,63] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨Z178,(zp true [19,26] [32] 0 1 (by decide)),Z178,Z178⟩,⟨(R (R Z1090 u81 81) u86 86),(R (R (zp true [19,28,62] [] 0 0 (by decide)) u63 63) u127 127),(R (R Z1090 u81 81) u86 86),(R (R Z1090 u81 81) u86 86)⟩,⟨Z1781,(R (zp false [29,57] [46] 0 1 (by decide)) u94 94),Z1781,Z1781⟩,⟨bk113.2.2.2.1.1,(R (zp false [18,29,57] [] 0 0 (by decide)) u94 94),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z359,(R (R (zp true [7,19,62] [] 0 0 (by decide)) u63 63) u127 127),Z359,Z359⟩,⟨(R u56 Z1211 56),(R (zp true [25,31,47] [] 0 0 (by decide)) u90 90),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z2029,(zp false [3,27,51] [] 0 0 (by decide)),Z2029,Z2029⟩,⟨bk107.2.2.1.2.2.1,(zp false [23,27,53] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨(R Z612 u80 80),(R (zp true [11,22,37] [] 0 0 (by decide)) u102 102),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1391,(R (zp true [31,37,47] [] 0 0 (by decide)) u102 102),Z1391,Z1391⟩,⟨bk107.1.2.2.1.2.1,(zp false [9,17,27] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z3464,(zp false [27,30,57] [] 0 0 (by decide)),Z3464,Z3464⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 48 2 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z994,(R (zp true [14,26,37] [] 0 0 (by decide)) u102 102),Z994,Z994⟩,⟨Z1601,(zp false [20,27] [40] 1 0 (by decide)),Z1601,Z1601⟩,⟨bk49.1.2.2.2.2.2,(zp false [17,27,63] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(R (R (zp true [31,62] [16] 0 0 (by decide)) u63 63) u127 127),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1151,(zp true [19,41,47] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨Z1851,(zp false [3,6,33] [] 0 0 (by decide)),Z1851,Z1851⟩,⟨(R (R Z2835 u120 120) u127 127),(zp false [20,23,63] [] 0 0 (by decide)),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R u70 Z395 70),(R (zp true [7,26,59] [] 0 0 (by decide)) u124 124),(R u70 Z395 70),(R u70 Z395 70)⟩,⟨Z1255,(R (R (R (zp true [25,41,62] [] 0 0 (by decide)) u63 63) u90 90) u127 127),Z1255,Z1255⟩,⟨(R u56 Z2057 56),(zp false [3,33,53] [] 0 0 (by decide)),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨bk109.2.2.1.2.1,(zp false [23,33,53] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(zp true [11,26,41] [] 0 0 (by decide)),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1415,(zp true [35,41,47] [] 0 0 (by decide)),Z1415,Z1415⟩,⟨bk43.2.1.2.2.2.2,(zp false [9,24,30] [] 0 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z3506,(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),Z3506,Z3506⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 57 1 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1014,(R (zp true [14,35,59] [] 0 0 (by decide)) u124 124),Z1014,Z1014⟩,⟨(R u16 Z1628 16),(zp false [23,24] [40] 0 0 (by decide)),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨bk49.2.1.1.2.2.2,(zp false [17,33,53] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z315,(R (R (zp true [41,62] [32] 0 0 (by decide)) u63 63) u127 127),Z315,Z315⟩,⟨Z1168,(zp true [22,26,47] [] 0 0 (by decide)),Z1168,Z1168⟩,⟨Z1880,(zp false [3,17,54] [] 0 0 (by decide)),Z1880,Z1880⟩,⟨(R u56 Z2853 56),(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u78 Z486 78),(R (zp true [7,37,47] [] 0 0 (by decide)) u102 102),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1312,(R (zp true [26,37,47] [] 0 0 (by decide)) u102 102),Z1312,Z1312⟩,⟨(R (R Z2098 u102 102) u120 120),(zp false [6,17,51] [] 0 0 (by decide)),(R (R Z2098 u102 102) u120 120),(R (R Z2098 u102 102) u120 120)⟩,⟨Z3317,(zp false [24,27,54] [] 0 0 (by decide)),Z3317,Z3317⟩⟩,⟨⟨(R u16 Z785 16),(R (zp true [11,35,37] [] 0 0 (by decide)) u102 102),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1437,(R (R (zp true [41,47,62] [] 0 0 (by decide)) u63 63) u127 127),Z1437,Z1437⟩,⟨bk109.2.1.1.2.1,(zp false [9,30,57] [] 0 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3582,(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),Z3582,Z3582⟩⟩⟩,⟨⟨⟨Z158,(zp true [7,14] [32] 0 1 (by decide)),Z158,Z158⟩,⟨Z1031,(R (R (zp true [19,22,62] [] 0 0 (by decide)) u63 63) u127 127),Z1031,Z1031⟩,⟨(R (R Z1675 u80 80) u94 94),(zp false [27,30] [46] 0 1 (by decide)),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨Z2652,(zp false [18,23,27] [] 0 0 (by decide)),Z2652,Z2652⟩⟩,⟨⟨Z336,(zp true [7,14,19] [] 0 0 (by decide)),Z336,Z336⟩,⟨Z1190,(R (R (R (zp true [22,59,62] [] 0 0 (by decide)) u63 63) u124 124) u127 127),Z1190,Z1190⟩,⟨Z1964,(zp false [3,20,51] [] 0 0 (by decide)),Z1964,Z1964⟩,⟨bk113.2.2.2.2.1.2,(zp false [20,51,63] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [11,14,35] [] 0 0 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1329,(R (zp true [28,37,38] [] 0 0 (by decide)) u102 102),Z1329,Z1329⟩,⟨Z2201,(zp false [6,27,57] [] 0 0 (by decide)),Z2201,Z2201⟩,⟨Z3359,(zp false [24,51,57] [] 0 0 (by decide)),Z3359,Z3359⟩⟩,⟨⟨(R u22 Z901 22),(R (R (zp true [11,47,62] [] 0 0 (by decide)) u63 63) u127 127),(R u22 Z901 22),(R u22 Z901 22)⟩,⟨Z1471,(zp false [6,20] [46] 0 1 (by decide)),Z1471,Z1471⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [17,20,39] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3639,(zp false [30,54,63] [] 0 0 (by decide)),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 42 3 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z979,(R (zp true [14,25,28] [] 0 0 (by decide)) u90 90),Z979,Z979⟩,⟨Z1575,(zp false [17,51] [40] 1 0 (by decide)),Z1575,Z1575⟩,⟨bk113.1.1.2.1.2.1,(zp false [17,24,39] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨Z183,(R (R (zp true [22,62] [32] 0 1 (by decide)) u63 63) u127 127),Z183,Z183⟩,⟨(R u22 Z1096 22),(zp true [19,31,41] [] 0 0 (by decide)),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨bk107.1.1.2.1.2.2,(zp false [30,54] [46] 0 1 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.2.1.2.2.2.1,(zp false [18,51,53] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z363,(R (zp true [7,22,59] [] 0 0 (by decide)) u124 124),Z363,Z363⟩,⟨(R u56 Z1219 56),(R (zp true [25,35,47] [] 0 0 (by decide)) u90 90),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2041,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),Z2041,Z2041⟩,⟨Z3070,(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),Z3070,Z3070⟩⟩,⟨⟨(R Z616 u80 80),(R (zp true [11,25,26] [] 0 0 (by decide)) u90 90),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1395,(R (R (zp true [31,38,62] [] 0 0 (by decide)) u63 63) u127 127),Z1395,Z1395⟩,⟨bk107.2.1.1.2.1.1,(zp false [9,17,54] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z3473,(zp false [27,39,57] [] 0 0 (by decide)),Z3473,Z3473⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 51 3 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z998,(R (R (zp true [14,26,62] [] 0 0 (by decide)) u63 63) u127 127),Z998,Z998⟩,⟨Z1609,(zp false [20,30] [46] 0 1 (by decide)),Z1609,Z1609⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.1 70),(zp true [35,38] [32] 0 1 (by decide)),(R u70 bk65.2.2.1.2.1.1 70),(R u70 bk65.2.2.1.2.1.1 70)⟩,⟨Z1155,(R (R (R (zp true [19,59,62] [] 0 0 (by decide)) u63 63) u124 124) u127 127),Z1155,Z1155⟩,⟨Z1858,(zp false [3,9,39] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨(R u56 Z2841 56),(R (zp false [20,27,29] [] 0 0 (by decide)) u94 94),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp true [7,28,59] [] 0 0 (by decide)) u124 124),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1279,(zp true [26,28,31] [] 0 0 (by decide)),Z1279,Z1279⟩,⟨(R u56 Z2061 56),(zp false [3,39,53] [] 0 0 (by decide)),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u126 Z3195 126),(zp false [23,39,57] [] 0 0 (by decide)),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u16 Z732 16),(zp true [11,28,35] [] 0 0 (by decide)),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1420,(R (R (R (zp true [35,59,62] [] 0 0 (by decide)) u63 63) u124 124) u127 127),Z1420,Z1420⟩,⟨bk43.2.2.1.1.1,(zp false [9,24,63] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3521,(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),Z3521,Z3521⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 59 0 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1019,(R (R (R (zp true [14,37,62] [] 0 0 (by decide)) u63 63) u102 102) u127 127),Z1019,Z1019⟩,⟨(R u16 Z1637 16),(zp false [23,39] [40] 1 0 (by decide)),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨bk113.2.1.2.2.1,(zp false [17,39,57] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z323,(R (R (R (zp true [59,62] [32] 0 1 (by decide)) u63 63) u124 124) u127 127),Z323,Z323⟩,⟨Z1178,(R (zp true [22,28,59] [] 0 0 (by decide)) u124 124),Z1178,Z1178⟩,⟨Z1884,(zp false [3,18,24] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨(R u56 Z2857 56),(zp false [20,30,53] [] 0 0 (by decide)),(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨(R u78 Z503 78),(R (R (zp true [7,38,62] [] 0 0 (by decide)) u63 63) u127 127),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1316,(zp true [26,41,47] [] 0 0 (by decide)),Z1316,Z1316⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(zp false [6,18,39] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨Z3324,(R (zp false [24,29,39] [] 0 0 (by decide)) u94 94),Z3324,Z3324⟩⟩,⟨⟨(R u16 Z795 16),(R (R (zp true [11,35,62] [] 0 0 (by decide)) u63 63) u127 127),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1445,(zp false [3,17] [46] 0 1 (by decide)),Z1445,Z1445⟩,⟨bk109.1.2.2.1.1,(zp false [17,18,27] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3610,(R (zp false [29,53,63] [] 0 0 (by decide)) u94 94),Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z162,(R (R (zp true [7,62] [32] 0 1 (by decide)) u63 63) u127 127),Z162,Z162⟩,⟨Z1035,(R (R (zp true [19,25,37] [] 0 0 (by decide)) u90 90) u102 102),Z1035,Z1035⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [27,54] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨(R (R Z2676 u120 120) u124 124),(zp false [18,23,53] [] 0 0 (by decide)),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z343,(zp true [7,14,31] [] 0 0 (by decide)),Z343,Z343⟩,⟨Z1194,(R (zp true [25,26,41] [] 0 0 (by decide)) u90 90),Z1194,Z1194⟩,⟨(R Z1969 u6 6),(zp false [3,23,27] [] 0 0 (by decide)),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2956,(zp false [23,24,27] [] 0 0 (by decide)),Z2956,Z2956⟩⟩,⟨⟨Z565,(R (zp true [11,14,59] [] 0 0 (by decide)) u124 124),Z565,Z565⟩,⟨Z1362,(R (R (R (zp true [28,37,62] [] 0 0 (by decide)) u63 63) u102 102) u127 127),Z1362,Z1362⟩,⟨(R Z2206 u110 110),(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z3386,(zp false [24,57,63] [] 0 0 (by decide)),Z3386,Z3386⟩⟩,⟨⟨(R (R Z932 u81 81) u86 86),(zp true [14,19,35] [] 0 0 (by decide)),(R (R Z932 u81 81) u86 86),(R (R Z932 u81 81) u86 86)⟩,⟨Z1503,(zp false [6,30] [46] 0 1 (by decide)),Z1503,Z1503⟩,⟨Z2456,(zp false [17,20,57] [] 0 0 (by decide)),Z2456,Z2456⟩,⟨Z3656,(zp false [33,51,53] [] 0 0 (by decide)),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(m.conC 4 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R Z985 u81 81),(R (zp true [14,25,38] [] 0 0 (by decide)) u90 90),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1583,(zp false [17,57] [46] 0 1 (by decide)),Z1583,Z1583⟩,⟨(R u113 (R Z2521 u81 81) 113),(zp false [17,24,63] [] 0 0 (by decide)),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩⟩,⟨⟨Z187,(R (zp true [25,47] [32] 0 1 (by decide)) u90 90),Z187,Z187⟩,⟨(R u22 Z1102 22),(R (zp true [19,35,37] [] 0 0 (by decide)) u102 102),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨bk107.1.1.2.2.2.1,(zp false [51,63] [40] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨Z2787,(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),Z2787,Z2787⟩⟩,⟨⟨(R u70 Z380 70),(R (zp true [7,25,31] [] 0 0 (by decide)) u90 90),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1233,(R (R (zp true [25,37,47] [] 0 0 (by decide)) u90 90) u102 102),Z1233,Z1233⟩,⟨Z2047,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),Z2047,Z2047⟩,⟨Z3076,(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),Z3076,Z3076⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (zp true [11,25,38] [] 0 0 (by decide)) u90 90),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1404,(R (R (zp true [31,47,62] [] 0 0 (by decide)) u63 63) u127 127),Z1404,Z1404⟩,⟨bk107.2.1.1.2.1.2,(zp false [9,20,23] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3493,(zp false [27,53,54] [] 0 0 (by decide)),Z3493,Z3493⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(m.conC 3 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1002,(zp true [14,28,47] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨Z1619,(zp false [20,51] [40] 1 0 (by decide)),Z1619,Z1619⟩,⟨bk113.1.2.2.2.1,(R (zp false [17,29,63] [] 0 0 (by decide)) u94 94),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (zp true [37,41] [32] 0 1 (by decide)) u102 102),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1160,(R (zp true [22,25,35] [] 0 0 (by decide)) u90 90),Z1160,Z1160⟩,⟨Z1866,(zp false [3,17,24] [] 0 0 (by decide)),Z1866,Z1866⟩,⟨(R u56 Z2845 56),(zp false [20,27,57] [] 0 0 (by decide)),(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (zp true [7,31,59] [] 0 0 (by decide)) u124 124),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R (R Z1302 u81 81) u90 90),(R (R (zp true [26,28,62] [] 0 0 (by decide)) u63 63) u127 127),(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨(R u56 Z2066 56),(zp false [3,51,54] [] 0 0 (by decide)),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(zp false [23,51,57] [] 0 0 (by decide)),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨(R Z772 u80 80),(R (zp true [11,28,59] [] 0 0 (by decide)) u124 124),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1426,(R (R (R (zp true [37,41,62] [] 0 0 (by decide)) u63 63) u102 102) u127 127),Z1426,Z1426⟩,⟨bk107.2.1.2.2.2.1,(R (zp false [9,29,30] [] 0 0 (by decide)) u94 94),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3557,(R (zp false [29,33,63] [] 0 0 (by decide)) u94 94),Z3557,Z3557⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 59 3 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1023,(R (R (zp true [14,41,62] [] 0 0 (by decide)) u63 63) u127 127),Z1023,Z1023⟩,⟨Z1647,(zp false [23,53] [40] 0 0 (by decide)),Z1647,Z1647⟩,⟨bk113.2.1.1.1.2.2,(zp false [17,51,63] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z328,(zp true [7,11,28] [] 0 0 (by decide)),Z328,Z328⟩,⟨Z1182,(R (R (zp true [22,31,62] [] 0 0 (by decide)) u63 63) u127 127),Z1182,Z1182⟩,⟨Z1888,(zp false [3,18,51] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨(R u56 Z2861 56),(zp false [20,33,53] [] 0 0 (by decide)),(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [7,47,59] [] 0 0 (by decide)) u124 124),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1320,(R (R (R (zp true [26,59,62] [] 0 0 (by decide)) u63 63) u124 124) u127 127),Z1320,Z1320⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [6,20,53] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z3335,(R (zp false [24,29,57] [] 0 0 (by decide)) u94 94),Z3335,Z3335⟩⟩,⟨⟨(R u16 (R Z801 u14 14) 16),(R (R (zp true [11,37,59] [] 0 0 (by decide)) u102 102) u124 124),(R u16 (R Z801 u14 14) 16),(R u16 (R Z801 u14 14) 16)⟩,⟨(R (R Z1461 u90 90) u124 124),(R (zp false [3,29] [46] 0 1 (by decide)) u94 94),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨bk109.2.1.2.1.1,(zp false [17,18,53] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3616,(zp false [30,33,39] [] 0 0 (by decide)),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z166,(zp true [14,26] [32] 0 1 (by decide)),Z166,Z166⟩,⟨Z1039,(R (R (zp true [19,25,59] [] 0 0 (by decide)) u90 90) u124 124),Z1039,Z1039⟩,⟨Z1754,(R (zp false [29,33] [46] 0 1 (by decide)) u94 94),Z1754,Z1754⟩,⟨(R (R Z2680 u120 120) u124 124),(zp false [18,27,51] [] 0 0 (by decide)),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z347,(zp true [7,14,47] [] 0 0 (by decide)),Z347,Z347⟩,⟨Z1198,(R (zp true [25,28,35] [] 0 0 (by decide)) u90 90),Z1198,Z1198⟩,⟨Z2017,(zp false [3,23,51] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨(R Z2971 u62 62),(zp false [23,24,53] [] 0 0 (by decide)),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R u16 Z582 16),(zp true [11,19,35] [] 0 0 (by decide)),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1371,(R (zp true [28,47,59] [] 0 0 (by decide)) u124 124),Z1371,Z1371⟩,⟨bk43.1.2.1.2.2.2,(zp false [6,33,39] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z3417,(R (zp false [27,29,51] [] 0 0 (by decide)) u94 94),Z3417,Z3417⟩⟩,⟨⟨Z941,(zp true [14,19,47] [] 0 0 (by decide)),Z941,Z941⟩,⟨(R Z1513 u94 94),(zp false [17,20] [40] 1 0 (by decide)),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R (R Z2485 u80 80) u110 110),(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,⟨Z3677,(zp false [39,51,54] [] 0 0 (by decide)),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(zb 47 3 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z990,(R (R (R (zp true [14,25,62] [] 0 0 (by decide)) u63 63) u90 90) u127 127),Z990,Z990⟩,⟨Z1593,(zp false [18,51] [46] 0 1 (by decide)),Z1593,Z1593⟩,⟨bk49.1.2.1.2.2.1,(zp false [17,27,51] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨Z191,(zp true [28,47] [32] 0 1 (by decide)),Z191,Z191⟩,⟨(R u22 Z1110 22),(R (zp true [19,37,47] [] 0 0 (by decide)) u102 102),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z1840,(zp false [3,6,17] [] 0 0 (by decide)),Z1840,Z1840⟩,⟨(R Z2813 u63 63),(zp false [20,23,51] [] 0 0 (by decide)),(R Z2813 u63 63),(R Z2813 u63 63)⟩⟩,⟨⟨Z386,(R (R (zp true [7,25,59] [] 0 0 (by decide)) u90 90) u124 124),Z386,Z386⟩,⟨(R (R Z1250 u86 86) u120 120),(R (R (zp true [25,38,59] [] 0 0 (by decide)) u90 90) u124 124),(R (R Z1250 u86 86) u120 120),(R (R Z1250 u86 86) u120 120)⟩,⟨Z2051,(zp false [3,30,51] [] 0 0 (by decide)),Z2051,Z2051⟩,⟨(R u126 bk109.2.2.2.1.2.1 126),(zp false [23,30,51] [] 0 0 (by decide)),(R u126 bk109.2.2.2.1.2.1 126),(R u126 bk109.2.2.2.1.2.1 126)⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (R (R (zp true [11,25,62] [] 0 0 (by decide)) u63 63) u90 90) u127 127),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1410,(R (R (zp true [35,37,59] [] 0 0 (by decide)) u102 102) u124 124),Z1410,Z1410⟩,⟨bk43.2.1.2.1.2.1,(zp false [9,20,54] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3500,(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),Z3500,Z3500⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 55 3 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1006,(zp true [14,31,47] [] 0 0 (by decide)),Z1006,Z1006⟩,⟨(R Z1623 u127 127),(zp false [20,54] [40] 1 0 (by decide)),(R Z1623 u127 127),(R Z1623 u127 127)⟩,⟨bk113.1.2.1.2.1,(zp false [17,30,57] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z300,(zp true [38,47] [32] 0 1 (by decide)),Z300,Z300⟩,⟨Z1164,(R (zp true [22,25,47] [] 0 0 (by decide)) u90 90),Z1164,Z1164⟩,⟨Z1875,(zp false [3,17,33] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨(R u56 Z2849 56),(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨(R Z480 u14 14),(zp true [7,35,47] [] 0 0 (by decide)),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1308,(R (R (zp true [26,31,62] [] 0 0 (by decide)) u63 63) u127 127),Z1308,Z1308⟩,⟨Z2082,(zp false [6,17,23] [] 0 0 (by decide)),Z2082,Z2082⟩,⟨Z3283,(zp false [23,53,63] [] 0 0 (by decide)),Z3283,Z3283⟩⟩,⟨⟨Z776,(zp true [11,31,41] [] 0 0 (by decide)),Z776,Z776⟩,⟨Z1432,(R (R (zp true [38,41,62] [] 0 0 (by decide)) u63 63) u127 127),Z1432,Z1432⟩,⟨bk45.1.2.2.2.2.2,(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,⟨Z3574,(R (zp false [29,39,57] [] 0 0 (by decide)) u94 94),Z3574,Z3574⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(m.conC 1 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1027,(R (zp true [19,22,25] [] 0 0 (by decide)) u90 90),Z1027,Z1027⟩,⟨Z1669,(zp false [24,57] [46] 0 1 (by decide)),Z1669,Z1669⟩,⟨(R u56 Z2645 56),(zp false [17,57,63] [] 0 0 (by decide)),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨Z332,(zp true [7,11,41] [] 0 0 (by decide)),Z332,Z332⟩,⟨Z1186,(R (R (zp true [22,38,62] [] 0 0 (by decide)) u63 63) u127 127),Z1186,Z1186⟩,⟨bk109.1.1.2.2.2.2,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2893,(zp false [20,39,54] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [11,14,22] [] 0 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1324,(R (R (zp true [28,31,62] [] 0 0 (by decide)) u63 63) u127 127),Z1324,Z1324⟩,⟨Z2177,(zp false [6,24,39] [] 0 0 (by decide)),Z2177,Z2177⟩,⟨Z3352,(zp false [24,30,63] [] 0 0 (by decide)),Z3352,Z3352⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [11,41,47] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R (R Z1465 u90 90) u124 124),(zp false [3,39] [46] 0 1 (by decide)),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨bk45.2.1.2.2.1,(zp false [17,20,27] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3632,(zp false [30,51,53] [] 0 0 (by decide)),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z174,(zp true [14,47] [32] 0 1 (by decide)),Z174,Z174⟩,⟨Z1068,(R (R (zp true [19,26,62] [] 0 0 (by decide)) u63 63) u127 127),Z1068,Z1068⟩,⟨Z1772,(R (zp false [29,51] [46] 0 1 (by decide)) u94 94),Z1772,Z1772⟩,⟨bk113.2.2.1.2.1,(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z351,(zp true [7,19,31] [] 0 0 (by decide)),Z351,Z351⟩,⟨(R u22 Z1203 22),(R (zp true [25,31,35] [] 0 0 (by decide)) u90 90),(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨Z2023,(zp false [3,24,51] [] 0 0 (by decide)),Z2023,Z2023⟩,⟨(R (R Z2996 u90 90) u124 124),(zp false [23,27,30] [] 0 0 (by decide)),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨Z599,(R (R (zp true [11,19,62] [] 0 0 (by decide)) u63 63) u127 127),Z599,Z599⟩,⟨Z1387,(R (zp true [31,35,59] [] 0 0 (by decide)) u124 124),Z1387,Z1387⟩,⟨bk107.1.2.2.2.2.2,(zp false [6,51,57] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z3436,(R (zp false [27,29,63] [] 0 0 (by decide)) u94 94),Z3436,Z3436⟩⟩,⟨⟨Z960,(zp true [14,22,26] [] 0 0 (by decide)),Z960,Z960⟩,⟨(R Z1517 u94 94),(zp false [17,24] [40] 1 0 (by decide)),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨bk49.1.1.2.2.2.2,(zp false [17,23,51] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨Z3686,(zp false [39,53,57] [] 0 0 (by decide)),Z3686,Z3686⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.2.1.1.1,(zb 41 5 (by decide)),(zp false [51,53,54] [] 0 0 (by decide)),bk1.1.2.1.1.1⟩,⟨Z970,(R (zp true [14,22,59] [] 0 0 (by decide)) u124 124),Z970,Z970⟩,⟨Z1572,(zp false [17,30] [40] 1 0 (by decide)),Z1572,Z1572⟩,⟨bk113.1.1.1.1.2.2,(zp false [17,24,27] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨Z179,(zp true [19,28] [32] 0 1 (by decide)),Z179,Z179⟩,⟨(R (R Z1091 u81 81) u86 86),(zp true [19,31,35] [] 0 0 (by decide)),(R (R Z1091 u81 81) u86 86),(R (R Z1091 u81 81) u86 86)⟩,⟨(R Z1782 u102 102),(R (zp false [29,63] [40] 1 0 (by decide)) u94 94),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [18,29,63] [] 0 0 (by decide)) u94 94),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z360,(R (zp true [7,22,25] [] 0 0 (by decide)) u90 90),Z360,Z360⟩,⟨(R u56 (R u22 Z1214 22) 56),(R (R (zp true [25,31,59] [] 0 0 (by decide)) u90 90) u124 124),(R u56 (R u22 Z1214 22) 56),(R u56 (R u22 Z1214 22) 56)⟩,⟨Z2032,(zp false [3,27,53] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨(R (R Z3047 u124 124) u127 127),(zp false [23,27,57] [] 0 0 (by decide)),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R Z613 u80 80),(zp true [11,22,47] [] 0 0 (by decide)),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1392,(R (R (zp true [31,37,59] [] 0 0 (by decide)) u102 102) u124 124),Z1392,Z1392⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z3465,(zp false [27,33,63] [] 0 0 (by decide)),Z3465,Z3465⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 48 4 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z995,(zp true [14,26,41] [] 0 0 (by decide)),Z995,Z995⟩,⟨Z1603,(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),Z1603,Z1603⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.2 70),(R (R (zp true [31,62] [32] 0 0 (by decide)) u63 63) u127 127),(R u70 bk65.2.2.1.2.1.2 70),(R u70 bk65.2.2.1.2.1.2 70)⟩,⟨Z1152,(R (R (zp true [19,41,62] [] 0 0 (by decide)) u63 63) u127 127),Z1152,Z1152⟩,⟨Z1852,(zp false [3,6,39] [] 0 0 (by decide)),Z1852,Z1852⟩,⟨(R (R Z2837 u120 120) u127 127),(R (zp false [20,24,29] [] 0 0 (by decide)) u94 94),(R (R Z2837 u120 120) u127 127),(R (R Z2837 u120 120) u127 127)⟩⟩,⟨⟨Z398,(R (R (zp true [7,26,62] [] 0 0 (by decide)) u63 63) u127 127),Z398,Z398⟩,⟨Z1260,(R (R (zp true [25,47,59] [] 0 0 (by decide)) u90 90) u124 124),Z1260,Z1260⟩,⟨Z2058,(zp false [3,33,54] [] 0 0 (by decide)),Z2058,Z2058⟩,⟨(R u126 Z3185 126),(zp false [23,39,51] [] 0 0 (by decide)),(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩,⟨⟨(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(zp true [11,26,47] [] 0 0 (by decide)),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110)⟩,⟨Z1416,(R (R (zp true [35,41,62] [] 0 0 (by decide)) u63 63) u127 127),Z1416,Z1416⟩,⟨bk43.2.1.2.2.1.2,(zp false [9,24,39] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3512,(R (zp false [29,30,57] [] 0 0 (by decide)) u94 94),Z3512,Z3512⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 57 3 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1016,(R (R (zp true [14,35,62] [] 0 0 (by decide)) u63 63) u127 127),Z1016,Z1016⟩,⟨(R u16 Z1631 16),(zp false [23,27] [46] 0 1 (by decide)),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨bk49.2.1.1.1.2.1,(zp false [17,39,51] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z318,(R (R (zp true [41,62] [32] 0 1 (by decide)) u63 63) u127 127),Z318,Z318⟩,⟨Z1175,(R (R (zp true [22,26,62] [] 0 0 (by decide)) u63 63) u127 127),Z1175,Z1175⟩,⟨Z1881,(zp false [3,17,57] [] 0 0 (by decide)),Z1881,Z1881⟩,⟨(R u56 Z2854 56),(R (zp false [20,29,63] [] 0 0 (by decide)) u94 94),(R u56 Z2854 56),(R u56 Z2854 56)⟩⟩,⟨⟨(R u78 Z492 78),(R (R (zp true [7,37,59] [] 0 0 (by decide)) u102 102) u124 124),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1313,(R (R (zp true [26,37,59] [] 0 0 (by decide)) u102 102) u124 124),Z1313,Z1313⟩,⟨(R (R Z2099 u102 102) u120 120),(zp false [6,17,53] [] 0 0 (by decide)),(R (R Z2099 u102 102) u120 120),(R (R Z2099 u102 102) u120 120)⟩,⟨Z3318,(zp false [24,27,57] [] 0 0 (by decide)),Z3318,Z3318⟩⟩,⟨⟨(R u16 Z786 16),(zp true [11,35,41] [] 0 0 (by decide)),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1438,(R (R (R (zp true [41,59,62] [] 0 0 (by decide)) u63 63) u124 124) u127 127),Z1438,Z1438⟩,⟨bk109.2.1.1.2.2.2,(zp false [9,51,63] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3585,(R (zp false [29,51,63] [] 0 0 (by decide)) u94 94),Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z159,(zp true [7,31] [32] 0 1 (by decide)),Z159,Z159⟩,⟨Z1032,(R (zp true [19,25,26] [] 0 0 (by decide)) u90 90),Z1032,Z1032⟩,⟨(R (R Z1677 u80 80) u94 94),(zp false [27,39] [40] 1 0 (by decide)),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨Z2664,(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),Z2664,Z2664⟩⟩,⟨⟨Z340,(zp true [7,14,22] [] 0 0 (by decide)),Z340,Z340⟩,⟨Z1191,(R (zp true [25,26,28] [] 0 0 (by decide)) u90 90),Z1191,Z1191⟩,⟨(R Z1965 u6 6),(zp false [3,20,53] [] 0 0 (by decide)),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨bk113.2.2.2.2.2.2,(zp false [20,53,54] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [11,14,37] [] 0 0 (by decide)) u102 102),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1330,(R (zp true [28,37,41] [] 0 0 (by decide)) u102 102),Z1330,Z1330⟩,⟨(R Z2202 u110 110),(R (zp false [6,29,30] [] 0 0 (by decide)) u94 94),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z3382,(zp false [24,51,63] [] 0 0 (by decide)),Z3382,Z3382⟩⟩,⟨⟨Z907,(R (R (R (zp true [11,59,62] [] 0 0 (by decide)) u63 63) u124 124) u127 127),Z907,Z907⟩,⟨Z1475,(zp false [6,27] [46] 0 1 (by decide)),Z1475,Z1475⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [17,20,51] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3641,(zp false [30,57,63] [] 0 0 (by decide)),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 42 4 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z980,(R (zp true [14,25,31] [] 0 0 (by decide)) u90 90),Z980,Z980⟩,⟨Z1577,(zp false [17,51] [46] 0 1 (by decide)),Z1577,Z1577⟩,⟨bk113.1.2.1.1.1,(zp false [17,24,53] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z184,(R (zp true [25,26] [32] 0 1 (by decide)) u90 90),Z184,Z184⟩,⟨(R u22 Z1097 22),(zp true [19,31,47] [] 0 0 (by decide)),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨bk107.1.1.2.2.1.2,(zp false [39,51] [46] 0 1 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨Z2734,(zp false [18,51,54] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨(R u16 Z370 16),(R (R (zp true [7,22,62] [] 0 0 (by decide)) u63 63) u127 127),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R u56 Z1220 56),(R (R (zp true [25,35,59] [] 0 0 (by decide)) u90 90) u124 124),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2043,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),Z2043,Z2043⟩,⟨Z3073,(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),Z3073,Z3073⟩⟩,⟨⟨(R Z617 u80 80),(R (zp true [11,25,31] [] 0 0 (by decide)) u90 90),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1397,(R (zp true [31,41,59] [] 0 0 (by decide)) u124 124),Z1397,Z1397⟩,⟨bk107.2.1.1.1.2.1,(zp false [9,17,57] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z3488,(zp false [27,39,63] [] 0 0 (by decide)),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.1.2 70),(zb 51 4 (by decide)),(R u70 bk65.1.2.1.2.1.2 70),(R u70 bk65.1.2.1.2.1.2 70)⟩,⟨Z999,(zp true [14,28,31] [] 0 0 (by decide)),Z999,Z999⟩,⟨Z1610,(zp false [20,33] [40] 1 0 (by decide)),Z1610,Z1610⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zp true [35,47] [32] 0 1 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1156,(R (zp true [22,25,26] [] 0 0 (by decide)) u90 90),Z1156,Z1156⟩,⟨Z1859,(zp false [3,17,18] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨(R u56 Z2842 56),(zp false [20,27,30] [] 0 0 (by decide)),(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨Z429,(R (R (zp true [7,28,62] [] 0 0 (by decide)) u63 63) u127 127),Z429,Z429⟩,⟨Z1280,(R (zp true [26,28,37] [] 0 0 (by decide)) u102 102),Z1280,Z1280⟩,⟨Z2062,(zp false [3,39,54] [] 0 0 (by decide)),Z2062,Z2062⟩,⟨(R u126 (R (R Z3207 u94 94) u110 110) 126),(zp false [23,39,63] [] 0 0 (by decide)),(R u126 (R (R Z3207 u94 94) u110 110) 126),(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩⟩,⟨⟨Z750,(R (zp true [11,28,37] [] 0 0 (by decide)) u102 102),Z750,Z750⟩,⟨Z1422,(R (zp true [37,38,47] [] 0 0 (by decide)) u102 102),Z1422,Z1422⟩,⟨bk107.2.1.2.1.2.2,(R (zp false [9,27,29] [] 0 0 (by decide)) u94 94),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z3522,(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),Z3522,Z3522⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 59 1 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1020,(R (R (zp true [14,38,62] [] 0 0 (by decide)) u63 63) u127 127),Z1020,Z1020⟩,⟨(R u16 Z1639 16),(zp false [23,39] [46] 0 1 (by decide)),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨bk113.2.1.2.1.2.1,(zp false [17,39,63] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z324,(zp true [7,11,14] [] 0 0 (by decide)),Z324,Z324⟩,⟨Z1179,(R (R (zp true [22,28,62] [] 0 0 (by decide)) u63 63) u127 127),Z1179,Z1179⟩,⟨Z1885,(zp false [3,18,27] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨(R u56 Z2858 56),(zp false [20,30,63] [] 0 0 (by decide)),(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨(R Z509 u90 90),(zp true [7,41,47] [] 0 0 (by decide)),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1317,(R (R (zp true [26,41,62] [] 0 0 (by decide)) u63 63) u127 127),Z1317,Z1317⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [6,18,53] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z3325,(R (zp false [24,29,51] [] 0 0 (by decide)) u94 94),Z3325,Z3325⟩⟩,⟨⟨(R u16 Z796 16),(R (zp true [11,37,38] [] 0 0 (by decide)) u102 102),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1447,(zp false [3,20] [40] 1 0 (by decide)),Z1447,Z1447⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3611,(R (zp false [29,54,57] [] 0 0 (by decide)) u94 94),Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z163,(zp true [11,47] [32] 0 1 (by decide)),Z163,Z163⟩,⟨Z1036,(R (zp true [19,25,38] [] 0 0 (by decide)) u90 90),Z1036,Z1036⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [27,63] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨(R Z2677 u120 120),(R (zp false [18,24,29] [] 0 0 (by decide)) u94 94),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z344,(R (zp true [7,14,37] [] 0 0 (by decide)) u102 102),Z344,Z344⟩,⟨Z1195,(R (zp true [25,26,47] [] 0 0 (by decide)) u90 90),Z1195,Z1195⟩,⟨Z1996,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),Z1996,Z1996⟩,⟨Z2961,(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),Z2961,Z2961⟩⟩,⟨⟨(R u16 Z576 16),(R (R (zp true [11,14,62] [] 0 0 (by decide)) u63 63) u127 127),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1365,(zp true [28,41,47] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨bk43.1.2.2.2.2.2,(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨Z3388,(R (zp false [27,29,30] [] 0 0 (by decide)) u94 94),Z3388,Z3388⟩⟩,⟨⟨(R (R Z933 u81 81) u90 90),(R (zp true [14,19,37] [] 0 0 (by decide)) u102 102),(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,⟨Z1506,(zp false [6,54] [46] 0 1 (by decide)),Z1506,Z1506⟩,⟨Z2478,(zp false [17,20,63] [] 0 0 (by decide)),Z2478,Z2478⟩,⟨Z3671,(zp false [33,51,63] [] 0 0 (by decide)),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 47 0 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R Z986 u81 81),(R (zp true [14,25,41] [] 0 0 (by decide)) u90 90),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1584,(zp false [18,20] [40] 1 0 (by decide)),Z1584,Z1584⟩,⟨Z2522,(R (zp false [17,27,29] [] 0 0 (by decide)) u94 94),Z2522,Z2522⟩⟩,⟨⟨Z188,(R (R (zp true [25,59] [32] 0 1 (by decide)) u90 90) u124 124),Z188,Z188⟩,⟨(R u22 Z1104 22),(zp true [19,35,41] [] 0 0 (by decide)),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨bk107.1.2.1.1.1,(zp false [51,63] [40] 1 0 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨(R u56 Z2790 56),(zp false [20,23,30] [] 0 0 (by decide)),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R u70 Z382 70),(R (R (zp true [7,25,37] [] 0 0 (by decide)) u90 90) u102 102),(R u70 Z382 70),(R u70 Z382 70)⟩,⟨Z1235,(R (R (R (zp true [25,37,59] [] 0 0 (by decide)) u90 90) u102 102) u124 124),Z1235,Z1235⟩,⟨Z2048,(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),Z2048,Z2048⟩,⟨Z3077,(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),Z3077,Z3077⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (zp true [11,25,41] [] 0 0 (by decide)) u90 90),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1407,(R (R (R (zp true [31,59,62] [] 0 0 (by decide)) u63 63) u124 124) u127 127),Z1407,Z1407⟩,⟨(R u107 Z2241 107),(zp false [9,20,27] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3495,(zp false [27,53,57] [] 0 0 (by decide)),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.2.1 70),(zb 55 0 (by decide)),(R u70 bk65.1.2.2.1.2.1 70),(R u70 bk65.1.2.2.1.2.1 70)⟩,⟨Z1003,(R (zp true [14,28,59] [] 0 0 (by decide)) u124 124),Z1003,Z1003⟩,⟨(R Z1620 u127 127),(zp false [20,53] [40] 0 0 (by decide)),(R Z1620 u127 127),(R Z1620 u127 127)⟩,⟨bk113.1.2.2.1.2.2,(zp false [17,30,39] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),(R (zp true [37,47] [32] 0 1 (by decide)) u102 102),(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨Z1161,(R (R (zp true [22,25,37] [] 0 0 (by decide)) u90 90) u102 102),Z1161,Z1161⟩,⟨Z1869,(zp false [3,17,27] [] 0 0 (by decide)),Z1869,Z1869⟩,⟨(R u56 Z2846 56),(zp false [20,27,63] [] 0 0 (by decide)),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z459,(R (R (zp true [7,31,62] [] 0 0 (by decide)) u63 63) u127 127),Z459,Z459⟩,⟨(R (R Z1304 u81 81) u90 90),(R (zp true [26,31,37] [] 0 0 (by decide)) u102 102),(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨(R u56 Z2068 56),(zp false [3,51,63] [] 0 0 (by decide)),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨Z3264,(zp false [23,51,63] [] 0 0 (by decide)),Z3264,Z3264⟩⟩,⟨⟨(R Z773 u80 80),(R (R (zp true [11,28,62] [] 0 0 (by decide)) u63 63) u127 127),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1428,(R (R (zp true [37,47,59] [] 0 0 (by decide)) u102 102) u124 124),Z1428,Z1428⟩,⟨bk107.2.1.2.2.1.2,(R (zp false [9,29,33] [] 0 0 (by decide)) u94 94),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨Z3559,(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),Z3559,Z3559⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 59 4 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1024,(R (zp true [14,47,59] [] 0 0 (by decide)) u124 124),Z1024,Z1024⟩,⟨Z1656,(zp false [23,53] [40] 1 0 (by decide)),Z1656,Z1656⟩,⟨bk113.2.1.1.2.2.2,(zp false [17,53,54] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z329,(zp true [7,11,31] [] 0 0 (by decide)),Z329,Z329⟩,⟨Z1183,(R (R (zp true [22,35,62] [] 0 0 (by decide)) u63 63) u127 127),Z1183,Z1183⟩,⟨Z1889,(zp false [3,18,53] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨(R u56 Z2864 56),(zp false [20,33,63] [] 0 0 (by decide)),(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (zp true [7,47,62] [] 0 0 (by decide)) u63 63) u127 127),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1321,(zp true [28,31,35] [] 0 0 (by decide)),Z1321,Z1321⟩,⟨Z2155,(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),Z2155,Z2155⟩,⟨Z3337,(R (zp false [24,29,63] [] 0 0 (by decide)) u94 94),Z3337,Z3337⟩⟩,⟨⟨(R u16 (R Z803 u14 14) 16),(R (R (R (zp true [11,37,62] [] 0 0 (by decide)) u63 63) u102 102) u127 127),(R u16 (R Z803 u14 14) 16),(R u16 (R Z803 u14 14) 16)⟩,⟨(R (R Z1462 u90 90) u124 124),(zp false [3,39] [40] 0 0 (by decide)),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R (R u109 Z2328 109) u110 110),(zp false [17,18,54] [] 0 0 (by decide)),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3617,(zp false [30,39,51] [] 0 0 (by decide)),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z167,(zp true [14,28] [32] 0 1 (by decide)),Z167,Z167⟩,⟨Z1040,(R (R (R (zp true [19,25,62] [] 0 0 (by decide)) u63 63) u90 90) u127 127),Z1040,Z1040⟩,⟨Z1755,(R (zp false [29,39] [40] 1 0 (by decide)) u94 94),Z1755,Z1755⟩,⟨Z2681,(zp false [18,27,53] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨Z348,(R (zp true [7,14,59] [] 0 0 (by decide)) u124 124),Z348,Z348⟩,⟨Z1199,(R (zp true [25,28,38] [] 0 0 (by decide)) u90 90),Z1199,Z1199⟩,⟨Z2018,(zp false [3,23,53] [] 0 0 (by decide)),Z2018,Z2018⟩,⟨(R Z2972 u62 62),(zp false [23,24,57] [] 0 0 (by decide)),(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩,⟨⟨Z589,(R (zp true [11,19,37] [] 0 0 (by decide)) u102 102),Z589,Z589⟩,⟨Z1382,(R (R (zp true [28,47,62] [] 0 0 (by decide)) u63 63) u127 127),Z1382,Z1382⟩,⟨bk43.1.2.1.2.2.1,(zp false [6,39,51] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z3418,(R (zp false [27,29,53] [] 0 0 (by decide)) u94 94),Z3418,Z3418⟩⟩,⟨⟨Z957,(R (zp true [14,19,59] [] 0 0 (by decide)) u124 124),Z957,Z957⟩,⟨(R Z1514 u94 94),(zp false [17,20] [46] 0 1 (by decide)),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R Z2486 u80 80),(zp false [17,23,30] [] 0 0 (by decide)),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3680,(zp false [39,51,57] [] 0 0 (by decide)),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(zb 47 4 (by decide)),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z991,(zp true [14,26,28] [] 0 0 (by decide)),Z991,Z991⟩,⟨(R Z1597 u63 63),(zp false [20,23] [40] 1 0 (by decide)),(R Z1597 u63 63),(R Z1597 u63 63)⟩,⟨bk49.1.2.1.2.1,(zp false [17,27,53] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨Z192,(R (zp true [28,59] [32] 0 1 (by decide)) u124 124),Z192,Z192⟩,⟨(R u22 Z1113 22),(R (R (R (zp true [19,37,62] [] 0 0 (by decide)) u63 63) u102 102) u127 127),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1841,(zp false [3,6,20] [] 0 0 (by decide)),Z1841,Z1841⟩,⟨Z2829,(zp false [20,23,53] [] 0 0 (by decide)),Z2829,Z2829⟩⟩,⟨⟨Z389,(R (R (R (zp true [7,25,62] [] 0 0 (by decide)) u63 63) u90 90) u127 127),Z389,Z389⟩,⟨(R (R Z1251 u86 86) u120 120),(R (R (R (zp true [25,38,62] [] 0 0 (by decide)) u63 63) u90 90) u127 127),(R (R Z1251 u86 86) u120 120),(R (R Z1251 u86 86) u120 120)⟩,⟨(R u56 Z2052 56),(zp false [3,30,54] [] 0 0 (by decide)),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u126 bk109.2.2.2.1.1 126),(zp false [23,30,53] [] 0 0 (by decide)),(R u126 bk109.2.2.2.1.1 126),(R u126 bk109.2.2.2.1.1 126)⟩⟩,⟨⟨bk109.1.1.1.1.1,(zp true [11,26,28] [] 0 0 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1411,(R (R (R (zp true [35,37,62] [] 0 0 (by decide)) u63 63) u102 102) u127 127),Z1411,Z1411⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z3501,(R (zp false [29,30,39] [] 0 0 (by decide)) u94 94),Z3501,Z3501⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(m.conC 9 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1007,(R (zp true [14,31,59] [] 0 0 (by decide)) u124 124),Z1007,Z1007⟩,⟨(R Z1624 u127 127),(zp false [20,54] [46] 0 1 (by decide)),(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨Z2574,(zp false [17,30,63] [] 0 0 (by decide)),Z2574,Z2574⟩⟩,⟨⟨Z308,(R (R (zp true [38,62] [32] 0 1 (by decide)) u63 63) u127 127),Z308,Z308⟩,⟨Z1165,(R (R (R (zp true [22,25,62] [] 0 0 (by decide)) u63 63) u90 90) u127 127),Z1165,Z1165⟩,⟨Z1876,(zp false [3,17,39] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨(R u56 Z2850 56),(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R Z481 u14 14),(R (zp true [7,35,59] [] 0 0 (by decide)) u124 124),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1309,(R (zp true [26,35,37] [] 0 0 (by decide)) u102 102),Z1309,Z1309⟩,⟨Z2084,(zp false [6,17,27] [] 0 0 (by decide)),Z2084,Z2084⟩,⟨(R u56 Z3284 56),(R (zp false [24,27,29] [] 0 0 (by decide)) u94 94),(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩,⟨⟨(R u16 Z782 16),(zp true [11,31,47] [] 0 0 (by decide)),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1433,(R (R (zp true [38,47,62] [] 0 0 (by decide)) u63 63) u127 127),Z1433,Z1433⟩,⟨bk45.1.2.2.2.1,(R (zp false [9,29,54] [] 0 0 (by decide)) u94 94),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3578,(R (zp false [29,39,63] [] 0 0 (by decide)) u94 94),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z139,(m.conC 7 (by decide)),Z139,Z139⟩,⟨Z1028,(zp true [19,22,31] [] 0 0 (by decide)),Z1028,Z1028⟩,⟨(R (R Z1672 u80 80) u94 94),(zp false [24,63] [40] 0 0 (by decide)),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u56 Z2646 56),(zp false [18,20,23] [] 0 0 (by decide)),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨Z333,(zp true [7,11,47] [] 0 0 (by decide)),Z333,Z333⟩,⟨Z1187,(R (R (zp true [22,41,62] [] 0 0 (by decide)) u63 63) u127 127),Z1187,Z1187⟩,⟨bk109.1.1.2.2.2.1,(zp false [3,20,30] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨bk49.2.2.2.1.1,(zp false [20,39,57] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [11,14,25] [] 0 0 (by decide)) u90 90),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1325,(zp true [28,35,41] [] 0 0 (by decide)),Z1325,Z1325⟩,⟨Z2178,(zp false [6,24,57] [] 0 0 (by decide)),Z2178,Z2178⟩,⟨Z3353,(zp false [24,33,54] [] 0 0 (by decide)),Z3353,Z3353⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [11,41,59] [] 0 0 (by decide)) u124 124),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1466,(zp false [3,51] [46] 0 1 (by decide)),Z1466,Z1466⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3633,(zp false [30,51,57] [] 0 0 (by decide)),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z175,(R (zp true [14,59] [32] 0 1 (by decide)) u124 124),Z175,Z175⟩,⟨Z1082,(zp true [19,28,35] [] 0 0 (by decide)),Z1082,Z1082⟩,⟨(R Z1778 u102 102),(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z352,(zp true [7,19,35] [] 0 0 (by decide)),Z352,Z352⟩,⟨(R u56 (R u22 Z1205 22) 56),(R (R (zp true [25,31,37] [] 0 0 (by decide)) u90 90) u102 102),(R u56 (R u22 Z1205 22) 56),(R u56 (R u22 Z1205 22) 56)⟩,⟨Z2025,(zp false [3,24,57] [] 0 0 (by decide)),Z2025,Z2025⟩,⟨bk43.2.2.2.2.1.1,(zp false [23,27,33] [] 0 0 (by decide)),bk43.2.2.2.2.1.1,bk43.2.2.2.2.1.1⟩⟩,⟨⟨Z605,(R (zp true [11,22,25] [] 0 0 (by decide)) u90 90),Z605,Z605⟩,⟨Z1388,(R (R (zp true [31,35,62] [] 0 0 (by decide)) u63 63) u127 127),Z1388,Z1388⟩,⟨bk107.1.2.2.2.1.2,(zp false [9,17,20] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z3437,(zp false [27,30,39] [] 0 0 (by decide)),Z3437,Z3437⟩⟩,⟨⟨Z962,(zp true [14,22,28] [] 0 0 (by decide)),Z962,Z962⟩,⟨Z1520,(zp false [17,24] [46] 0 1 (by decide)),Z1520,Z1520⟩,⟨(R u49 Z2505 49),(zp false [17,23,53] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3688,(zp false [39,53,63] [] 0 0 (by decide)),Z3688,Z3688⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
