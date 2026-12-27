import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def s31734 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 819744752580083736) (lf 103365099716644) (lf 57349)) (node (lf 12550627467) (lf 9371783742546483036184) (lf 12550627467) (lf 12550627467)) (node (lf 9224227824150619963546) (lf 8265096208204882935862) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 942187) (lf 846766899026231304) (lf 942187) (lf 942187))) (node (node (lf 79791760605869319544422404) (lf 918833290969448500) (lf 104466222563378) (lf 79791760605869319544422404)) (node (lf 6912663591) (lf 837769590141796380) (lf 6912663591) (lf 6912663591)) (node (lf 936859236700815496) (lf 1144046260975550548) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 110016824868412175078228012) (lf 8781388846397831544844) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1171471) (lf 1135030264486920288) (lf 1171471) (lf 1171471)) (node (lf 130304812884139) (lf 9371846796239801221150) (lf 130304812884139) (lf 130304812884139)) (node (lf 53331750412361) (lf 116009618112550) (lf 53331750412361) (lf 53331750412361)) (node (lf 8523849851) (lf 1062953975194419214) (lf 8523849851) (lf 8523849851))) (node (node (lf 1220629) (lf 9371873810140984098832) (lf 1220629) (lf 1220629)) (node (lf 8929061901273753084066) (lf 9298059827641410191404) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 5973385241) (lf 116010288742448) (lf 5973385241) (lf 5973385241)) (node (lf 3195173) (lf 882798996190953514) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597579) (lf 1144021517937393688) (lf 6567833615037838524454) (lf 1597579)) (node (lf 105014166282383) (lf 9298113859841822457880) (lf 105014166282383) (lf 105014166282383)) (node (lf 105015844192414) (lf 1080980471284400186) (lf 105015844192414) (lf 105015844192414)) (node (lf 1876069) (lf 855780695350837256) (lf 1876069) (lf 1876069))) (node (node (lf 6198790635083801870468) (lf 131954483052598) (lf 1062963873886077008) (lf 6198790635083801870468)) (node (lf 57727649128487) (lf 1135017065582231580) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535388872717) (lf 116011094310920) (lf 44535388872717) (lf 44535388872717)) (node (lf 9298226494919463764140) (lf 7674647252368028483596) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 927828394321764486) (lf 9371630615761105649680) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 8707709974640019669132) (lf 6715389554328785485864) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 132505178595473) (lf 129756533358700) (lf 132505178595473) (lf 132505178595473)) (node (lf 68727664967772) (lf 104464343269396) (lf 68727664967772) (lf 68727664967772))) (node (node (lf 117110136283269) (lf 837753097467166744) (lf 117110136283269) (lf 117110136283269)) (node (lf 12685058197) (lf 1080963978207084596) (lf 12685058197) (lf 12685058197)) (node (lf 1827019) (lf 14161510504) (lf 1827019) (lf 1827019)) (node (lf 3195205) (lf 104465551327282) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10000343173) (lf 123151745048604) (lf 1071947978162110502) (lf 10000343173)) (node (lf 123156108083344) (lf 1134993975837704220) (lf 123156108083344) (lf 123156108083344)) (node (lf 125907840344261) (lf 9371900862525073948744) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449944167) (lf 8707800026287440527368) (lf 7449944167) (lf 7449944167))) (node (node (lf 13624270987) (lf 927851487487967304) (lf 13624270987) (lf 13624270987)) (node (lf 792726454291169416) (lf 1144030862041055260) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 130306960629957) (lf 116009215311886) (lf 130306960629957) (lf 130306960629957)) (node (lf 1080995317913796814) (lf 103364831592462) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 88520417992845) (lf 1080950781651435536) (lf 88520417992845) (lf 88520417992845)) (node (lf 3288702993) (lf 7600959370658021179432) (lf 3288702993) (lf 3288702993)) (node (lf 696403) (lf 122606553202724) (lf 696403) (lf 696403)) (node (lf 17114718399) (lf 855781795667787796) (lf 17114718399) (lf 17114718399))) (node (node (lf 10671546515) (lf 9297870665461944008728) (lf 10671546515) (lf 10671546515)) (node (lf 105015642841255) (lf 9371864822732938641460) (lf 105015642841255) (lf 105015642841255)) (node (lf 8389369941) (lf 14160920680) (lf 8389369941) (lf 8389369941)) (node (lf 3309929) (lf 114359947558992) (lf 3309929) (lf 3309929)))) (node (node (node (lf 13355786375) (lf 927848736225869854) (lf 936842187961401386) (lf 13355786375)) (node (lf 88255274414894044026257412) (lf 927836086473162780) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 13490512007) (lf 1144046260438679628) (lf 13490512007) (lf 13490512007)) (node (lf 7449960491) (lf 792721504743063564) (lf 7449960491) (lf 7449960491))) (node (node (lf 81000834017453136398098442) (lf 1008919579315667022) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 59926672416811) (lf 7600869293167915466782) (lf 59926672416811) (lf 59926672416811)) (node (lf 4058707078016750108686) (lf 1071972719321268238) (lf 4058707078016750108686) (lf 4058707078016750108686)) (node (lf 16846315699) (lf 8781397854696597929998) (lf 16846315699) (lf 16846315699))) (node (node (lf 114909770817673) (lf 7822239221555506102288) (lf 114909770817673) (lf 114909770817673)) (node (lf 1080961228892078224) (lf 9372080988917983051816) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 729159) (lf 950357389318963242) (lf 729159) (lf 729159)) (node (lf 3285391) (lf 1071946882005975076) (lf 3285391) (lf 3285391))) (node (node (lf 10805780629) (lf 9297933715856727310360) (lf 10805780629) (lf 10805780629)) (node (lf 549471593488007194) (lf 8264979114614571089974) (lf 549471593488007194) (lf 549471593488007194)) (node (lf 1827023) (lf 8707502788712033533960) (lf 1827023) (lf 1827023)) (node (lf 3219847) (lf 7674611236765148987428) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 77978150488493595035746308) (lf 900827138058944536) (lf 104464611344420) (lf 77978150488493595035746308)) (node (lf 50579481247764) (lf 9298059816646293913624) (lf 50579481247764) (lf 50579481247764)) (node (lf 139100906021045) (lf 1080987068085829686) (lf 139100906021045) (lf 139100906021045)) (node (lf 1892581) (lf 6494001586253917896712) (lf 1892581) (lf 1892581))) (node (node (lf 92918464454791) (lf 1008905279020490804) (lf 1071954575231877170) (lf 92918464454791)) (node (lf 127004935774343) (lf 1008906378532012060) (lf 127004935774343) (lf 127004935774343)) (node (lf 1663051) (lf 9372081019704308629600) (lf 1663051) (lf 1663051)) (node (lf 130307900154029) (lf 6494019602851450667020) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 5301854223) (lf 1144037463741677664) (lf 5301854223) (lf 5301854223)) (node (lf 130304007577765) (lf 1080977170870419486) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535388905489) (lf 116010289201200) (lf 44535388905489) (lf 44535388905489)) (node (lf 8523833403) (lf 936826794798612494) (lf 8523833403) (lf 8523833403))) (node (node (lf 29139004497941) (lf 9371900831738748370960) (lf 29139004497941) (lf 29139004497941)) (node (lf 1482805) (lf 9298086849239174463532) (lf 1482805) (lf 1482805)) (node (lf 761931) (lf 122607358607408) (lf 761931) (lf 761931)) (node (lf 3326245) (lf 1071950180540858410) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1089541) (lf 98966985670684) (lf 792724801667334182) (lf 1089541)) (node (lf 8191210140627843104918) (lf 9371954879332323426328) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 139650796011678) (lf 9298167921729048674362) (lf 139650796011678) (lf 139650796011678)) (node (lf 7047258149) (lf 846774595607740424) (lf 7047258149) (lf 7047258149))) (node (node (lf 7379454317793767399558) (lf 1144021519950659638) (lf 1071986466303623276) (lf 7379454317793767399558)) (node (lf 57727112224777) (lf 1008918473160097820) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912724082885) (lf 122604674154504) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523735143) (lf 103363489103884) (lf 8523735143) (lf 8523735143))) (node (node (lf 26939175854093) (lf 810727101253779472) (lf 26939175854093) (lf 26939175854093)) (node (lf 7449485355) (lf 9371720700947792756776) (lf 7449485355) (lf 7449485355)) (node (lf 123709085556881) (lf 950350791846445092) (lf 123709085556881) (lf 123709085556881)) (node (lf 16980484317) (lf 1062937482922655764) (lf 16980484317) (lf 16980484317))) (node (node (lf 7822230218758660702340) (lf 954846689523630104) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1499191) (lf 8264979113515059462196) (lf 1499191) (lf 1499191)) (node (lf 2056403) (lf 130856045215854) (lf 2056403) (lf 2056403)) (node (lf 3342661) (lf 12752224416) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11074117765) (lf 16106414108) (lf 8707655929791062081578) (lf 11074117765)) (node (lf 417827) (lf 900812289282998300) (lf 417827) (lf 417827)) (node (lf 125908377247941) (lf 1144046260170244168) (lf 125908377247941) (lf 125908377247941)) (node (lf 15503777959) (lf 720654015100207116) (lf 15503777959) (lf 15503777959))) (node (node (lf 1155085) (lf 1135017068199903304) (lf 1155085) (lf 1155085)) (node (lf 7181131819) (lf 138554572242972) (lf 7181131819) (lf 7181131819)) (node (lf 8707854109071898132676) (lf 950350790370050062) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175194349) (lf 87970460532750) (lf 16175194349) (lf 16175194349))) (node (node (lf 97316511015049) (lf 7600815242275805528080) (lf 97316511015049) (lf 97316511015049)) (node (lf 3288703017) (lf 9298077839840896450600) (lf 3288703017) (lf 3288703017)) (node (lf 1728659) (lf 950352991003951142) (lf 1728659) (lf 1728659)) (node (lf 2089201) (lf 103364026073108) (lf 2089201) (lf 2089201))) (node (node (lf 12282159239) (lf 7822176175558769311768) (lf 12282159239) (lf 12282159239)) (node (lf 1499317) (lf 8265096207105371308084) (lf 1499317) (lf 1499317)) (node (lf 8389369885) (lf 6272523563778688778248) (lf 8389369885) (lf 8389369885)) (node (lf 3244397) (lf 1071986464424575084) (lf 3244397) (lf 3244397)))) (node (node (node (lf 11208417415) (lf 131954482855966) (lf 801737498480230448) (lf 11208417415)) (node (lf 99517145063557) (lf 1135001672419213340) (lf 99517145063557) (lf 99517145063557)) (node (lf 8486430125394151096454) (lf 9298113889528636407886) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906726059) (lf 882793497290637324) (lf 15906726059) (lf 15906726059))) (node (node (lf 112709673787531) (lf 1008922871206674499) (lf 112709673787531) (lf 112709673787531)) (node (lf 26941055082509) (lf 7379517371482252951582) (lf 26941055082509) (lf 26941055082509)) (node (lf 131405666967695) (lf 950349691261059092) (lf 131405666967695) (lf 131405666967695)) (node (lf 68727329300565) (lf 846773496498749454) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 7674566190327676371080) (lf 9371765723749927010320) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 63225878470707) (lf 1080962878158569516) (lf 63225878470707) (lf 63225878470707)) (node (lf 679959) (lf 950367284923760682) (lf 679959) (lf 679959)) (node (lf 3350935) (lf 801732003874881574) (lf 3350935) (lf 3350935))) (node (node (lf 1269787) (lf 8264952076524132401176) (lf 1269787) (lf 1269787)) (node (lf 138001528627387) (lf 1080973873946099766) (lf 138001528627387) (lf 138001528627387)) (node (lf 436900847076180048) (lf 747685508200841224) (lf 436900847076180048) (lf 436900847076180048)) (node (lf 878301992559493136) (lf 6567833613938326896676) (lf 878301992559493136) (lf 878301992559493136))))) (node (node (node (node (lf 1335429) (lf 1008889885857439768) (lf 8781532974780047196196) (lf 1335429)) (node (lf 423355409148067854) (lf 9371864807339775852568) (lf 423355409148067854) (lf 423355409148067854)) (node (lf 138551150198964) (lf 1144046258962284598) (lf 138551150198964) (lf 138551150198964)) (node (lf 1925351) (lf 747672311913824264) (lf 1925351) (lf 1925351))) (node (node (lf 84122371432581) (lf 954870335600754742) (lf 129755124301932) (lf 84122371432581)) (node (lf 1035920284480454790) (lf 1008908577555300380) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15772262603) (lf 116009215262728) (lf 15772262603) (lf 15772262603)) (node (lf 139104396091565) (lf 8707628891700623392780) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 113809185431687) (lf 139654084452478) (lf 113809185431687) (lf 113809185431687)) (node (lf 103915460010125) (lf 9298113863140357341214) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912858317001) (lf 12617777235) (lf 114912858317001) (lf 114912858317001)) (node (lf 16980598971) (lf 8781713106670514438158) (lf 16980598971) (lf 16980598971))) (node (node (lf 83418980840614172431630340) (lf 1135039057157390352) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 64324987297813) (lf 9298167914032467279916) (lf 64324987297813) (lf 64324987297813)) (node (lf 614427) (lf 950373882530496562) (lf 614427) (lf 614427)) (node (lf 3260715) (lf 104465417109552) (lf 3260715) (lf 3260715)))) (node (node (node (lf 4630585349) (lf 107214866432028) (lf 882808892198256678) (lf 4630585349)) (node (lf 88521357598865) (lf 756691601501437980) (lf 88521357598865) (lf 88521357598865)) (node (lf 1630403) (lf 9372080998813587701818) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 103363220668424) (lf 7852564549) (lf 7852564549))) (node (node (lf 2885787659) (lf 1008913531397734458) (lf 114356994768976) (lf 2885787659)) (node (lf 92919941079177) (lf 954876376337989660) (lf 92919941079177) (lf 92919941079177)) (node (lf 112713566560397) (lf 950352989259120652) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507192090831) (lf 8781532961585907662860) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 44533509398543) (lf 918813493921284112) (lf 44533509398543) (lf 44533509398543)) (node (lf 2886000655) (lf 8264952085320225423400) (lf 2886000655) (lf 2886000655)) (node (lf 132505178546321) (lf 950357388916310052) (lf 132505178546321) (lf 132505178546321)) (node (lf 1139548160517701820) (lf 846766899831537684) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1677910035) (lf 1143997876691763224) (lf 1677910035) (lf 1677910035)) (node (lf 531454995955236886) (lf 7527172400960118521908) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 2056347) (lf 14161526888) (lf 2056347) (lf 2056347)) (node (lf 3318163) (lf 129754989854828) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221798021) (lf 138549404860444) (lf 882808892466692138) (lf 13221798021)) (node (lf 1466531) (lf 1008898681950502940) (lf 1466531) (lf 1466531)) (node (lf 7822338331541218279556) (lf 8265096220299510841420) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13282128667113555558440) (lf 7674485122781442850828) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 24740957921293) (lf 927853686511222860) (lf 24740957921293) (lf 24740957921293)) (node (lf 837764100167843978) (lf 7822176178857304195102) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8707854107422429315212) (lf 116011094360078) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507191877809) (lf 846766899428884494) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 114910844559503) (lf 9297915697060171284496) (lf 114910844559503) (lf 114910844559503)) (node (lf 97318390276241) (lf 1080980470076440616) (lf 97318390276241) (lf 97318390276241)) (node (lf 4280059004650550607892) (lf 116011228774438) (lf 4280059004650550607892) (lf 4280059004650550607892)) (node (lf 2072801) (lf 792723705108496420) (lf 2072801) (lf 2072801))) (node (node (lf 396330512580509704) (lf 6641602569237720039448) (lf 396330512580509704) (lf 396330512580509704)) (node (lf 12148088985) (lf 1080987067951611956) (lf 12148088985) (lf 12148088985)) (node (lf 16980353237) (lf 7674476113383164837896) (lf 16980353237) (lf 16980353237)) (node (lf 3285391) (lf 846768000416923684) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13745036271623) (lf 1008898686447255592) (lf 103365905023024) (lf 13745036271623)) (node (lf 125906229436549) (lf 900818886352863260) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729259970569) (lf 9371954909019137376334) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846250155) (lf 1071944681640542220) (lf 16846250155) (lf 16846250155))) (node (node (lf 112711552868493) (lf 131955624009812) (lf 112711552868493) (lf 112711552868493)) (node (lf 486415151055273996) (lf 8264961087021922041886) (lf 486415151055273996) (lf 486415151055273996)) (node (lf 8781650092566125297862) (lf 950357387842568212) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13724936101522781798452) (lf 8781451897892126474254) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 7674638256168252833928) (lf 9371783738148436525072) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 92487031319405306755432466) (lf 8264961094718503436332) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 974871) (lf 1071972721200316458) (lf 974871) (lf 974871)) (node (lf 3326217) (lf 91270203375654) (lf 3326217) (lf 3326217))) (node (node (lf 3959660571) (lf 8264961083723387158552) (lf 3959660571) (lf 3959660571)) (node (lf 105015911276715) (lf 1080976072969388086) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101304993) (lf 103364831543304) (lf 15101304993) (lf 15101304993)) (node (lf 1135014318145765392) (lf 792723701350400036) (lf 1135014318145765392) (lf 1135014318145765392))))) (node (node (node (node (lf 1335431) (lf 131954482806808) (lf 1071946878650482724) (lf 1335431)) (node (lf 88521357615255) (lf 9298086838244058185752) (lf 88521357615255) (lf 88521357615255)) (node (lf 105015911309471) (lf 1080976073237823546) (lf 105015911309471) (lf 105015911309471)) (node (lf 1925315) (lf 7231889363602151653384) (lf 1925315) (lf 1925315))) (node (node (lf 92919001391241) (lf 1008913531129298998) (lf 107764756840516) (lf 92919001391241)) (node (lf 26940786663461) (lf 918844280247222300) (lf 26940786663461) (lf 26940786663461)) (node (lf 8634004080183119200394) (lf 950352988990685192) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9298240007368016167116) (lf 7231916387398939181068) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 711647915559436422) (lf 7822104113566684741648) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 6936768500368374268044) (lf 9371954882630858309662) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 123709085573321) (lf 14966833312) (lf 123709085573321) (lf 123709085573321)) (node (lf 16846315707) (lf 765699907515662356) (lf 16846315707) (lf 16846315707))) (node (node (lf 117108257235091) (lf 756688302966538264) (lf 117108257235091) (lf 117108257235091)) (node (lf 12148170901) (lf 6863008549512073887796) (lf 12148170901) (lf 12148170901)) (node (lf 1810643) (lf 116010423058482) (lf 1810643) (lf 1810643)) (node (lf 3309875) (lf 1062946279820984368) (lf 3309875) (lf 3309875)))) (node (node (node (lf 2483200005) (lf 113260637044764) (lf 1071960076548161574) (lf 2483200005)) (node (lf 88521290481808) (lf 927828389891653660) (lf 88521290481808) (lf 88521290481808)) (node (lf 97926681079912863791333380) (lf 9371864833728054919240) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676901) (lf 936853185225162760) (lf 15906676901) (lf 15906676901))) (node (node (lf 11476770955) (lf 1135014320964337722) (lf 11476770955) (lf 11476770955)) (node (lf 11879653541) (lf 1144027563506122780) (lf 11879653541) (lf 11879653541)) (node (lf 114912724033677) (lf 950373879980359692) (lf 114912724033677) (lf 114912724033677)) (node (lf 140203773485263) (lf 738678309348737038) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 44533509398537) (lf 1134986279256293392) (lf 44533509398537) (lf 44533509398537)) (node (lf 60476361064462) (lf 1080963977401778216) (lf 60476361064462) (lf 60476361064462)) (node (lf 8855446076609906966672) (lf 122608298524708) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 69826908110942) (lf 846773496901402644) (lf 69826908110942) (lf 69826908110942))) (node (node (lf 10268893331) (lf 7526983234382605828120) (lf 10268893331) (lf 10268893331)) (node (lf 12282388631) (lf 7822338320538517733428) (lf 12282388631) (lf 12282388631)) (node (lf 6510321741) (lf 1062965523690389572) (lf 6510321741) (lf 6510321741)) (node (lf 3342691) (lf 12751994984) (lf 3342691) (lf 3342691)))) (node (node (node (lf 2617319431) (lf 819744752982736926) (lf 1071960076816597034) (lf 2617319431)) (node (lf 88253503491431971867082756) (lf 810742494416699420) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1630279) (lf 1080987069562224716) (lf 1630279) (lf 1630279)) (node (lf 1925227) (lf 846758103201513484) (lf 1925227) (lf 1925227))) (node (node (lf 42334217805837) (lf 131955087138892) (lf 42334217805837) (lf 42334217805837)) (node (lf 1053944578863022218) (lf 7822194193255813709854) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 4058707078566841499718) (lf 1004417075643023374) (lf 4058707078566841499718) (lf 4058707078566841499718)) (node (lf 16174948529) (lf 8781388847497343172622) (lf 16174948529) (lf 16174948529))) (node (node (lf 97317584773261) (lf 9297933711458680799248) (lf 97317584773261) (lf 97317584773261)) (node (lf 97318323159184) (lf 9298167911833444024360) (lf 97318323159184) (lf 97318323159184)) (node (lf 990909030104334484) (lf 1062965521677123622) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3162371) (lf 882795697656070180) (lf 3162371) (lf 3162371))) (node (node (lf 10268893333) (lf 7600833261072361553944) (lf 10268893333) (lf 10268893333)) (node (lf 100067639099544) (lf 1144046258828066868) (lf 100067639099544) (lf 100067639099544)) (node (lf 778319) (lf 6051171642093026263048) (lf 778319) (lf 778319)) (node (lf 3309941) (lf 8781397866791225835556) (lf 3309941) (lf 3309941)))) (node (node (node (lf 40134926016521) (lf 1008900885470511148) (lf 104465416650800) (lf 40134926016521)) (node (lf 8412526037914533249156) (lf 1008905279020367900) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 110514274869385) (lf 1080987070099095636) (lf 110514274869385) (lf 110514274869385)) (node (lf 68726792478765) (lf 6567779557548658819084) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 7527046280383705464964) (lf 131956428505155) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130304007577771) (lf 7822257243650597011486) (lf 130304007577771) (lf 130304007577771)) (node (lf 8781650092016033906830) (lf 1071972719723921428) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8523800679) (lf 103363623321614) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013707411) (lf 8265060158517142978576) (lf 12013707411) (lf 12013707411)) (node (lf 133603213631667) (lf 7527172396562072010796) (lf 133603213631667) (lf 133603213631667)) (node (lf 1630359) (lf 116011094638640) (lf 1630359) (lf 1630359)) (node (lf 3326221) (lf 792727003643379754) (lf 3326221) (lf 3326221))) (node (node (lf 10671579283) (lf 7822257240352062128152) (lf 10671579283) (lf 10671579283)) (node (lf 138001260109995) (lf 8265069186607118663734) (lf 138001260109995) (lf 138001260109995)) (node (lf 876645) (lf 1071944681372106760) (lf 876645) (lf 876645)) (node (lf 107212584484888) (lf 846774597486788644) (lf 107212584484888) (lf 107212584484888)))))) (node (node (node (node (node (lf 90117) (lf 878301993096364056) (lf 1062952877159186468) (lf 90117)) (node (lf 837756402512576650) (lf 7600959361861928157208) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 9224218816401005428890) (lf 1080980471015964726) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 876611) (lf 7674584199774221926408) (lf 876611) (lf 876611))) (node (node (lf 79791760605869320014209030) (lf 927848737702264884) (lf 103366039339058) (lf 79791760605869320014209030)) (node (lf 88859811120682653817520134) (lf 900819985864507420) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 110514207752328) (lf 9372081013107238862932) (lf 110514207752328) (lf 110514207752328)) (node (lf 13429788191944442740780) (lf 738667312487628812) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 2080514063) (lf 1144037459110920227) (lf 2080514063) (lf 2080514063)) (node (lf 130303739125901) (lf 1080976071358775326) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535523123217) (lf 122606687879206) (lf 44535523123217) (lf 44535523123217)) (node (lf 8389615723) (lf 7674728318260832927758) (lf 8389615723) (lf 8389615723))) (node (node (lf 15944596496403) (lf 8265096187314162008080) (lf 15944596496403) (lf 15944596496403)) (node (lf 8929043885775664726162) (lf 7822338316140471222316) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510288969) (lf 122607358509104) (lf 6510288969) (lf 6510288969)) (node (lf 3227941) (lf 936842191719497770) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1335443) (lf 107212987154460) (lf 846773498109362214) (lf 1335443)) (node (lf 105014032031887) (lf 9371900836136794882072) (lf 105014032031887) (lf 105014032031887)) (node (lf 139650796044470) (lf 9298113878533520130106) (lf 139650796044470) (lf 139650796044470)) (node (lf 7315726437) (lf 7231916385199915925512) (lf 7315726437) (lf 7315726437))) (node (node (lf 7379382255801213173892) (lf 1135007172595253302) (lf 1071971073140834384) (lf 7379382255801213173892)) (node (lf 57727112241161) (lf 1144024264971190300) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928820162573) (lf 122608164077576) (lf 59928820162573) (lf 59928820162573)) (node (lf 9298240007367613317292) (lf 104466222252044) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 927828394254614662) (lf 711647907975233552) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 8707709976289488437388) (lf 8264916056523206393896) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 123709085556937) (lf 130856044986478) (lf 123709085556937) (lf 123709085556937)) (node (lf 68727664902236) (lf 882793497827508244) (lf 68727664902236) (lf 68727664902236))) (node (node (lf 810731505810817156) (lf 900803493189877784) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12148056213) (lf 9297978767246163886132) (lf 12148056213) (lf 12148056213)) (node (lf 2056415) (lf 14966816872) (lf 2056415) (lf 2056415)) (node (lf 3227973) (lf 936846589766008882) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11074084997) (lf 123156241842204) (lf 1071947978564812838) (lf 11074084997)) (node (lf 303139) (lf 1144001175226662940) (lf 303139) (lf 303139)) (node (lf 112713432342661) (lf 1080987069293789256) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047274535) (lf 8781587002582412951560) (lf 7047274535) (lf 7047274535))) (node (node (lf 11476885643) (lf 954873083104755784) (lf 11476885643) (lf 11476885643)) (node (lf 1400875) (lf 131956428505116) (lf 1400875) (lf 1400875)) (node (lf 121509793800333) (lf 122606285078542) (lf 121509793800333) (lf 121509793800333)) (node (lf 1144046262788374734) (lf 104464343220238) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 97316511015053) (lf 9297870661063897497616) (lf 97316511015053) (lf 97316511015053)) (node (lf 401449) (lf 7822320299542938452008) (lf 401449) (lf 401449)) (node (lf 1745107) (lf 1062965521542905892) (lf 1745107) (lf 1745107)) (node (lf 1148555359906676926) (lf 104466222317588) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 12282159251) (lf 9371657641756916432920) (lf 12282159251) (lf 12282159251)) (node (lf 855784546461073558) (lf 8265069185507607035956) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6241820701) (lf 1071986467847127148) (lf 6241820701) (lf 6241820701)) (node (lf 3342697) (lf 114359947657296) (lf 3342697) (lf 3342697)))) (node (node (node (lf 10134610055) (lf 954870333990141982) (lf 93466273841194) (lf 10134610055)) (node (lf 99517413531813) (lf 954857684640038940) (lf 99517413531813) (lf 99517413531813)) (node (lf 15503843527) (lf 9372081008709192351820) (lf 15503843527) (lf 15503843527)) (node (lf 16040960235) (lf 801728703997820940) (lf 16040960235) (lf 16040960235))) (node (node (lf 81000834017453136196747268) (lf 1135020368882270286) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 24741897609229) (lf 8264952079822667284510) (lf 24741897609229) (lf 24741897609229)) (node (lf 131405666967755) (lf 1071979316391034894) (lf 131405666967755) (lf 131405666967755)) (node (lf 137455262646450) (lf 846770197963816974) (lf 137455262646450) (lf 137455262646450))) (node (node (lf 114910844559497) (lf 8264961079325340647440) (lf 114910844559497) (lf 114910844559497)) (node (lf 32439284441139) (lf 6715425585324827770924) (lf 32439284441139) (lf 32439284441139)) (node (lf 974937) (lf 116011094589482) (lf 974937) (lf 974937)) (node (lf 3293443) (lf 90170691846180) (lf 3293443) (lf 3293443))) (node (node (lf 10268876937) (lf 9371720692151699734552) (lf 10268876937) (lf 10268876937)) (node (lf 549471593488007194) (lf 1080966177364590646) (lf 549471593488007194) (lf 549471593488007194)) (node (lf 2089183) (lf 8781289765007005958152) (lf 2089183) (lf 2089183)) (node (lf 878285499884830736) (lf 765702103586127908) (lf 878285499884830736) (lf 878285499884830736))))) (node (node (node (node (lf 1106053) (lf 918841536568459288) (lf 1071961175925571620) (lf 1106053)) (node (lf 50579481247756) (lf 9371846792941266337816) (lf 50579481247756) (lf 50579481247756)) (node (lf 139100906021037) (lf 9298167919530025418806) (lf 139100906021037) (lf 139100906021037)) (node (lf 1925349) (lf 846767998537875464) (lf 1925349) (lf 1925349))) (node (node (lf 110510650499207) (lf 1144013272338382900) (lf 107764891746372) (lf 110510650499207)) (node (lf 127005875298439) (lf 131953609588764) (lf 127005875298439) (lf 127005875298439)) (node (lf 5302231115) (lf 1144052859924365436) (lf 5302231115) (lf 5302231115)) (node (lf 132507057823949) (lf 6567806579146423091212) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 87420906365067) (lf 138554572824700) (lf 87420906365067) (lf 87420906365067)) (node (lf 103915728511117) (lf 9371873817837565493278) (lf 103915728511117) (lf 103915728511117)) (node (lf 53331750395921) (lf 122607358967856) (lf 53331750395921) (lf 53331750395921)) (node (lf 17114833147) (lf 8781587005880947834894) (lf 17114833147) (lf 17114833147))) (node (node (lf 46731190542357) (lf 1080987065535692816) (lf 46731190542357) (lf 46731190542357)) (node (lf 29140480991253) (lf 1080980470344876076) (lf 29140480991253) (lf 29140480991253)) (node (lf 1007709) (lf 116011094655026) (lf 1007709) (lf 1007709)) (node (lf 3162407) (lf 93469226729514) (lf 3162407) (lf 3162407)))) (node (node (node (lf 872488965) (lf 100066497314844) (lf 7674647266661679644710) (lf 872488965)) (node (lf 8191210140627843104910) (lf 1135039057694261272) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 565315) (lf 9371954898024021098554) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 7674647250169005228040) (lf 7852630117) (lf 7852630117))) (node (node (lf 7379454317793767399556) (lf 900827140340645946) (lf 129754989494380) (lf 7379454317793767399556)) (node (lf 57727649128457) (lf 131955086163996) (lf 57727649128457) (lf 57727649128457)) (node (lf 130306155323595) (lf 1062965519663857672) (lf 130306155323595) (lf 130306155323595)) (node (lf 8523735119) (lf 1062952875548573708) (lf 8523735119) (lf 8523735119))) (node (node (lf 44531361898509) (lf 819734300642738192) (lf 44531361898509) (lf 44531361898509)) (node (lf 3288653839) (lf 6862999535715749363752) (lf 3288653839) (lf 3288653839)) (node (lf 132505178579089) (lf 950352990869733412) (lf 132505178579089) (lf 132505178579089)) (node (lf 16980484285) (lf 1071944682177413140) (lf 16980484285) (lf 16980484285))) (node (node (lf 954862087049461892) (lf 1008889885857382424) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 30239925518358) (lf 1080966177230372916) (lf 30239925518358) (lf 30239925518358)) (node (lf 1728667) (lf 14161510516) (lf 1728667) (lf 1728667)) (node (lf 3211601) (lf 107764757299268) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13221601413) (lf 16107462684) (lf 792727000690589738) (lf 13221601413)) (node (lf 1351843) (lf 918826688060915740) (lf 1351843) (lf 1351843)) (node (lf 117111747289221) (lf 9372081006510169096264) (lf 117111747289221) (lf 117111747289221)) (node (lf 130857387475110) (lf 6051171644292049518604) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 15944059559947) (lf 1135017070347386952) (lf 15944059559947) (lf 15944059559947)) (node (lf 90068884532266470469812234) (lf 139654083887132) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8117504253868195217548) (lf 950352989393338382) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507192107217) (lf 1062937482520002574) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 114908697059465) (lf 7822176171160722800656) (lf 114908697059465) (lf 114908697059465)) (node (lf 26941055115281) (lf 9371864816135868874792) (lf 26941055115281) (lf 26941055115281)) (node (lf 1744981) (lf 950356289538883622) (lf 1744981) (lf 1744981)) (node (lf 2089185) (lf 104463537700884) (lf 2089185) (lf 2089185))) (node (node (lf 6715326495144419672198) (lf 1080956279746527256) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12282306713) (lf 1080980470881746996) (lf 12282306713) (lf 12282306713)) (node (lf 15101305045) (lf 6493884492663606050824) (lf 15101305045) (lf 15101305045)) (node (lf 3309933) (lf 129753110446188) (lf 3309933) (lf 3309933)))) (node (node (node (lf 13356032135) (lf 1134996726899245086) (lf 104466222546992) (lf 13356032135)) (node (lf 99517413499013) (lf 1144008871808172060) (lf 99517413499013) (lf 99517413499013)) (node (lf 1646665) (lf 9371900865823608832078) (lf 1646665) (lf 1646665)) (node (lf 16846282987) (lf 936836692819181580) (lf 16846282987) (lf 16846282987))) (node (node (lf 112711552835723) (lf 1008922877850550356) (lf 112711552835723) (lf 112711552835723)) (node (lf 59926672416805) (lf 7527091324072197799966) (lf 59926672416805) (lf 59926672416805)) (node (lf 131405532717255) (lf 950350790772703252) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727329300533) (lf 7674638246268285353998) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 7674638247921714299016) (lf 8264979093723850162192) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 92484965266054652776169490) (lf 9371756731943835041836) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 778263) (lf 950373881993625642) (lf 778263) (lf 778263)) (node (lf 3178761) (lf 103365234393126) (lf 3178761) (lf 3178761))) (node (node (lf 2080612379) (lf 1080962876816392216) (lf 2080612379) (lf 2080612379)) (node (lf 103916399648939) (lf 9298059833138968330294) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332622934104) (lf 765699906710355976) (lf 53332622934104) (lf 53332622934104)) (node (lf 878304191582781456) (lf 846773497975144484) (lf 878304191582781456) (lf 878304191582781456))))) (node (node (node (node (lf 1597573) (lf 1008895936929988632) (lf 936838889426518052) (lf 1597573)) (node (lf 51679127093270) (lf 7822347312344609701912) (lf 51679127093270) (lf 51679127093270)) (node (lf 138551150198956) (lf 9372080996614564446262) (lf 138551150198956) (lf 138551150198956)) (node (lf 1990887) (lf 8781397851398063046664) (lf 1990887) (lf 1990887))) (node (node (lf 92918464454789) (lf 1008906378532012067) (lf 130854635929710) (lf 92918464454789)) (node (lf 8486322021408760414342) (lf 131953878056988) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13758980235) (lf 950349690455752712) (lf 13758980235) (lf 13758980235)) (node (lf 132507057627309) (lf 765688910251900940) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 113810124972175) (lf 1144052856904466556) (lf 113810124972175) (lf 113810124972175)) (node (lf 130304812884133) (lf 9371900839435329765406) (lf 130304812884133) (lf 130304812884133)) (node (lf 123709085573325) (lf 14161510560) (lf 123709085573325) (lf 123709085573325)) (node (lf 17114816755) (lf 1071934784425279502) (lf 17114816755) (lf 17114816755))) (node (node (lf 83418980840616371454885892) (lf 1144046256412147728) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 63775231475732) (lf 9371954890327439704108) (lf 63775231475732) (lf 63775231475732)) (node (lf 1007643) (lf 116010422960178) (lf 1007643) (lf 1007643)) (node (lf 3162419) (lf 882802294725836848) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1409392645) (lf 109964249595932) (lf 936852087726800934) (lf 1409392645)) (node (lf 123705863954585) (lf 810734797835190300) (lf 123705863954585) (lf 123705863954585)) (node (lf 1663171) (lf 7822338331533634011208) (lf 1663171) (lf 1663171)) (node (lf 7852564517) (lf 1062952875280138248) (lf 7852564517) (lf 7852564517))) (node (node (lf 2885804043) (lf 131953878056995) (lf 130849669234792) (lf 2885804043)) (node (lf 11879653543) (lf 1008919572671741980) (lf 11879653543) (lf 11879653543)) (node (lf 130305886871693) (lf 116011094343692) (lf 130305886871693) (lf 130305886871693)) (node (lf 140203907735783) (lf 8781587004781436207116) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 26939175837705) (lf 927820693310242832) (lf 26939175837705) (lf 26939175837705)) (node (lf 7449436199) (lf 1080962877890134056) (lf 7449436199) (lf 7449436199)) (node (lf 132506252353681) (lf 116011094540324) (lf 132506252353681) (lf 132506252353681)) (node (lf 2089087) (lf 855774099086278676) (lf 2089087) (lf 2089087))) (node (node (lf 2080579607) (lf 6641539518842936737816) (lf 2080579607) (lf 2080579607)) (node (lf 64874877337622) (lf 7822320306140008218676) (lf 64874877337622) (lf 64874877337622)) (node (lf 9224371956932425629850) (lf 130856045232238) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3162467) (lf 130854501482606) (lf 3162467) (lf 3162467)))) (node (node (node (lf 7231862348606289805445) (lf 138551552344092) (lf 936852087995236394) (lf 7231862348606289805445)) (node (lf 1351717) (lf 131952669949980) (lf 1351717) (lf 1351717)) (node (lf 8412634141899923931268) (lf 1080980472492359756) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13282128667113555558440) (lf 639588119879991308) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 42333143965709) (lf 954875282128011340) (lf 42333143965709) (lf 42333143965709)) (node (lf 1053944578930204834) (lf 1080956280149180446) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 8707854109071898083468) (lf 116011228577806) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175177937) (lf 855774098683625486) (lf 16175177937) (lf 16175177937))) (node (node (lf 88520417976457) (lf 9371702673355143708688) (lf 88520417976457) (lf 88520417976457)) (node (lf 132503030833321) (lf 9298113868637915480104) (lf 132503030833321) (lf 132503030833321)) (node (lf 4280059003001081724948) (lf 950367284655325222) (lf 4280059003001081724948) (lf 4280059003001081724948)) (node (lf 16980517089) (lf 801730904363253796) (lf 16980517089) (lf 16980517089))) (node (node (lf 48380189523988) (lf 6715389545532692463640) (lf 48380189523988) (lf 48380189523988)) (node (lf 1482921) (lf 9298167918430513791028) (lf 1482921) (lf 1482921)) (node (lf 16980353229) (lf 8781280757807751200776) (lf 16980353229) (lf 16980353229)) (node (lf 3178869) (lf 855775199671664676) (lf 3178869) (lf 3178869)))) (node (node (node (lf 13745036271621) (lf 1144006675268616232) (lf 1062952877964492848) (lf 13745036271621)) (node (lf 6641602578041397330052) (lf 918833285130780700) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 57729796874249) (lf 1135039061318139982) (lf 57729796874249) (lf 57729796874249)) (node (lf 15772246187) (lf 87970326413324) (lf 15772246187) (lf 15772246187))) (node (node (lf 112711552835717) (lf 1135023667417153620) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390292645) (lf 1080963976730689566) (lf 97318390292645) (lf 97318390292645)) (node (lf 8191291231262545068174) (lf 116011094409236) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13724904574675183108148) (lf 104466222268430) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 3422724115) (lf 7822320286348798918672) (lf 3422724115) (lf 3422724115)) (node (lf 102816619602099) (lf 1080963977670213676) (lf 102816619602099) (lf 102816619602099)) (node (lf 1728711) (lf 116009886187562) (lf 1728711) (lf 1728711)) (node (lf 3195149) (lf 1062940782262845478) (lf 3195149) (lf 3195149))) (node (node (lf 2080595987) (lf 1080963976328036376) (lf 2080595987) (lf 2080595987)) (node (lf 105015911211163) (lf 9298077847537477845046) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101206689) (lf 882793497022201864) (lf 15101206689) (lf 15101206689)) (node (lf 1144003925214478352) (lf 8707655926492527198244) (lf 1144003925214478352) (lf 1144003925214478352))))) (node (node (node (node (lf 1597575) (lf 1134996726496591896) (lf 6567806593440074252326) (lf 1597575)) (node (lf 88521357615247) (lf 9371873814539030609944) (lf 88521357615247) (lf 88521357615247)) (node (lf 140200551866551) (lf 1080977172749467706) (lf 140200551866551) (lf 140200551866551)) (node (lf 1925283) (lf 7674611221371986198536) (lf 1925283) (lf 1925283))) (node (node (lf 110511187435657) (lf 131953609588771) (lf 1062957276816310340) (lf 110511187435657)) (node (lf 22542605918217) (lf 954873077803057180) (lf 22542605918217) (lf 22542605918217)) (node (lf 1679437) (lf 950356287525617672) (lf 1679437) (lf 1679437)) (node (lf 9298240007368016167084) (lf 7674638245168773726220) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7600770206283894702214) (lf 8264825971336519286800) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8707709976289488486564) (lf 1135039058096914462) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 132505178595529) (lf 116011631378500) (lf 132505178595529) (lf 132505178595529)) (node (lf 16846250171) (lf 792721505279934484) (lf 16846250171) (lf 16846250171))) (node (node (lf 117110136283283) (lf 774702701744455704) (lf 117110136283283) (lf 117110136283283)) (node (lf 103915996995749) (lf 7527091336166825705524) (lf 103915996995749) (lf 103915996995749)) (node (lf 1810635) (lf 14161526972) (lf 1810635) (lf 1810635)) (node (lf 3326259) (lf 1071953479075741744) (lf 3326259) (lf 3326259)))) (node (node (node (lf 4630683653) (lf 113262784528412) (lf 104464745562150) (lf 4630683653)) (node (lf 123156108132504) (lf 954849988058529820) (lf 123156108132504) (lf 123156108132504)) (node (lf 97926681115941660810297348) (lf 9298086864632337252424) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15369543845) (lf 1071961174046523400) (lf 15369543845) (lf 15369543845))) (node (node (lf 13624254603) (lf 1144016570873266234) (lf 13624254603) (lf 13624254603)) (node (lf 97318121808009) (lf 1008922871206674460) (lf 97318121808009) (lf 97318121808009)) (node (lf 130306960662733) (lf 1062965519932293132) (lf 130306960662733) (lf 130306960662733)) (node (lf 140203773452495) (lf 747685508603494414) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 216182128902242312) (lf 1143993478645252112) (lf 216182128902242312) (lf 216182128902242312)) (node (lf 1450033) (lf 9371765736944066543656) (lf 1450033) (lf 1450033)) (node (lf 8855446076609906933904) (lf 950367284521107492) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 572024230805094494) (lf 855780696156143636) (lf 572024230805094494) (lf 572024230805094494))) (node (node (lf 10671562903) (lf 7822131139562495524888) (lf 10671562903) (lf 10671562903)) (node (lf 12819292327) (lf 8265060178308352278580) (lf 12819292327) (lf 12819292327)) (node (lf 8389402717) (lf 1071972722945146948) (lf 8389402717) (lf 8389402717)) (node (lf 3178857) (lf 129755124072556) (lf 3178857) (lf 3178857)))) (node (node (node (lf 9597689991) (lf 878301993499017246) (lf 103365502468138) (lf 9597689991)) (node (lf 88255274414894044227608610) (lf 819749693805658140) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 5302198343) (lf 9298167931624653324364) (lf 5302198343) (lf 5302198343)) (node (lf 7449976939) (lf 738678309214519308) (lf 7449976939) (lf 7449976939))) (node (node (lf 80999653353768227677749252) (lf 1135019267223158860) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1417261) (lf 8264916051025648255006) (lf 1417261) (lf 1417261)) (node (lf 3468348217263261270030) (lf 116008007041038) (lf 3468348217263261270030) (lf 3468348217263261270030)) (node (lf 1085498367919390896) (lf 846767998940528654) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 114909770817677) (lf 8264952072126085890064) (lf 114909770817677) (lf 114909770817677)) (node (lf 131953275011240) (lf 9371954888128416448552) (lf 131953275011240) (lf 131953275011240)) (node (lf 120960574963860) (lf 1071972720931880998) (lf 120960574963860) (lf 120960574963860)) (node (lf 3187075) (lf 936838893184614436) (lf 3187075) (lf 3187075))) (node (node (lf 10805780631) (lf 7822194189957278826520) (lf 10805780631) (lf 10805780631)) (node (lf 1531963) (lf 7379535399074901999670) (lf 1531963) (lf 1531963)) (node (lf 1040479) (lf 6493893499862860808200) (lf 1040479) (lf 1040479)) (node (lf 3342709) (lf 6494019616045590200356) (lf 3342709) (lf 3342709)))) (node (node (node (lf 40134926082057) (lf 1135001675037114412) (lf 1071953475720249392) (lf 40134926082057)) (node (lf 8412526040113556504708) (lf 131953475354652) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114912455614601) (lf 9298167936022699835476) (lf 114912455614601) (lf 114912455614601)) (node (lf 68726792233005) (lf 846766899294666764) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 918828891648401546) (lf 131956429316192) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 103915460059301) (lf 1080966175753977886) (lf 103915460059301) (lf 103915460059301)) (node (lf 1712209) (lf 116008409792532) (lf 1712209) (lf 1712209)) (node (lf 8523800631) (lf 1062952875682791438) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013723795) (lf 1080976070419251216) (lf 12013723795) (lf 12013723795)) (node (lf 133602945163411) (lf 7822320301741961707564) (lf 133602945163411) (lf 133602945163411)) (node (lf 122059885166742) (lf 122608164405296) (lf 122059885166742) (lf 122059885166742)) (node (lf 3277077) (lf 801734202898137130) (lf 3277077) (lf 3277077))) (node (node (lf 10671579275) (lf 8264979098121896673304) (lf 10671579275) (lf 10671579275)) (node (lf 7010609527555859234970) (lf 1080977172481032246) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 942181) (lf 87970057977864) (lf 942181) (lf 942181)) (node (lf 878288798956634136) (lf 855781796741529636) (lf 878288798956634136) (lf 878288798956634136)))))) (node (node (node (node (node (lf 155655) (lf 837759151089598488) (lf 1071960076413943844) (lf 155655)) (node (lf 15944663597068) (lf 7822320290746845429784) (lf 15944663597068) (lf 15944663597068)) (node (lf 9224227823600260169882) (lf 9298113876334496874550) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942147) (lf 738665112659066888) (lf 942147) (lf 942147))) (node (node (lf 79791760605869320014209028) (lf 1008905279020367907) (lf 104465550966834) (lf 79791760605869320014209028)) (node (lf 100616656707719) (lf 927841584031383580) (lf 100616656707719) (lf 100616656707719)) (node (lf 114362699792520) (lf 1135039062526099552) (lf 114362699792520) (lf 114362699792520)) (node (lf 132507057873101) (lf 846767998806310924) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 43432789811215) (lf 1144037461594194016) (lf 43432789811215) (lf 43432789811215)) (node (lf 103915728511141) (lf 9298077834343338311710) (lf 103915728511141) (lf 103915728511141)) (node (lf 53331750412305) (lf 116009886548010) (lf 53331750412305) (lf 53331750412305)) (node (lf 8389615675) (lf 882783599270068238) (lf 8389615675) (lf 8389615675))) (node (node (lf 46731190509587) (lf 1080980468465827856) (lf 46731190509587) (lf 46731190509587)) (node (lf 8929061900174174208146) (lf 1080976072298299436) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 6510288921) (lf 1062965522348212272) (lf 6510288921) (lf 6510288921)) (node (lf 3260709) (lf 93469226631210) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1597587) (lf 92369915805724) (lf 855780697364103206) (lf 1597587)) (node (lf 105014031999119) (lf 1080987066072563736) (lf 105014031999119) (lf 105014031999119)) (node (lf 1144019321196298398) (lf 9371900854828492554298) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 7852597349) (lf 7674638242969750470664) (lf 7852597349) (lf 7852597349))) (node (node (lf 7379454313395251101828) (lf 1135014320695902262) (lf 129754989428840) (lf 7379454313395251101828)) (node (lf 26940786647049) (lf 927853678659469340) (lf 26940786647049) (lf 26940786647049)) (node (lf 59928551661581) (lf 950367282642059272) (lf 59928551661581) (lf 59928551661581)) (node (lf 1957999) (lf 882808890453426188) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 756683904920027152) (lf 1187857) (lf 1187857)) (node (lf 3288686631) (lf 1080958479843557416) (lf 3288686631) (lf 3288686631)) (node (lf 132505178579145) (lf 14161281140) (lf 132505178579145) (lf 132505178579145)) (node (lf 563017031416119388) (lf 936836693356052500) (lf 563017031416119388) (lf 563017031416119388))) (node (node (lf 954846693886673028) (lf 918817891967795224) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 103915996881045) (lf 9371765743541136310324) (lf 103915996881045) (lf 103915996881045)) (node (lf 1826971) (lf 129756533588076) (lf 1826971) (lf 1826971)) (node (lf 3260741) (lf 97867273142322) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13221568645) (lf 123151745310748) (lf 6567833617236861780010) (lf 13221568645)) (node (lf 319523) (lf 774711497837576220) (lf 319523) (lf 319523)) (node (lf 125908377215173) (lf 9298167929425630068808) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040911047) (lf 936823497069035528) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624500363) (lf 1008916278633300040) (lf 13624500363) (lf 13624500363)) (node (lf 3959791659) (lf 1135030259721961500) (lf 3959791659) (lf 3959791659)) (node (lf 130305886822541) (lf 950349690858405902) (lf 130305886822541) (lf 130305886822541)) (node (lf 1144046262788341966) (lf 882793497424855054) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 114908697059469) (lf 9371657637358869921808) (lf 114908697059469) (lf 114908697059469)) (node (lf 3288670225) (lf 9298059825442386935848) (lf 3288670225) (lf 3288670225)) (node (lf 1728707) (lf 1071972720797663268) (lf 1728707) (lf 1728707)) (node (lf 2089213) (lf 936852086518841364) (lf 2089213) (lf 2089213))) (node (node (lf 10671546503) (lf 6346436649659320827928) (lf 10671546503) (lf 10671546503)) (node (lf 12282405033) (lf 9298086853637220974644) (lf 12282405033) (lf 12282405033)) (node (lf 8389369933) (lf 5239505895649074839560) (lf 8389369933) (lf 8389369933)) (node (lf 3178861) (lf 129753110380648) (lf 3178861) (lf 3178861)))) (node (node (node (lf 11208351879) (lf 1008913529518686238) (lf 801737497674924080) (lf 11208351879)) (node (lf 95119098552453) (lf 1008900880973791260) (lf 95119098552453) (lf 95119098552453)) (node (lf 13893165191) (lf 8265096221399022469198) (lf 13893165191) (lf 13893165191)) (node (lf 16846266603) (lf 103364831576076) (lf 16846266603) (lf 16846266603))) (node (node (lf 81000834017453136398098436) (lf 1144027568137027662) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 59926403964965) (lf 1080962877219045406) (lf 59926403964965) (lf 59926403964965)) (node (lf 131405666967751) (lf 116008007139342) (lf 131405666967751) (lf 131405666967751)) (node (lf 68727329415253) (lf 8707628892800135020558) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 114910844690577) (lf 1080963975791165456) (lf 114910844690577) (lf 114910844690577)) (node (lf 30240126951443) (lf 7527082324569524437036) (lf 30240126951443) (lf 30240126951443)) (node (lf 729111) (lf 122608164356138) (lf 729111) (lf 729111)) (node (lf 3318163) (lf 765703206855852070) (lf 3318163) (lf 3318163))) (node (node (lf 10805780617) (lf 6862999526919656341528) (lf 10805780617) (lf 10805780617)) (node (lf 105016045559987) (lf 9371783759039157452854) (lf 105016045559987) (lf 105016045559987)) (node (lf 1826975) (lf 7674512142180183867400) (lf 1826975) (lf 1826975)) (node (lf 107212047613968) (lf 8707628904894762926116) (lf 107212047613968) (lf 107212047613968))))) (node (node (node (node (lf 1138821) (lf 927848735823216664) (lf 104464611442724) (lf 1138821)) (node (lf 50579481198604) (lf 1080976070956122136) (lf 50579481198604) (lf 50579481198604)) (node (lf 139100905971885) (lf 9371954895824997842998) (lf 139100905971885) (lf 139100905971885)) (node (lf 1990885) (lf 855775197792616456) (lf 1990885) (lf 1990885))) (node (node (lf 110511187370119) (lf 837769597188259894) (lf 114361961513040) (lf 110511187370119)) (node (lf 819747502366670982) (lf 1135007169977434140) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 5302214667) (lf 950337595827666952) (lf 5302214667) (lf 5302214667)) (node (lf 132507057823917) (lf 846770197829599244) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 113809185431691) (lf 139654083887139) (lf 113809185431691) (lf 113809185431691)) (node (lf 130304812916909) (lf 8265096195010743402526) (lf 130304812916909) (lf 130304812916909)) (node (lf 53331750363153) (lf 116010423418930) (lf 53331750363153) (lf 53331750363153)) (node (lf 16980599027) (lf 1062927584633618446) (lf 16980599027) (lf 16980599027))) (node (node (lf 46732801155093) (lf 9298167898639304491024) (lf 46732801155093) (lf 46732801155093)) (node (lf 64324987412517) (lf 9298113870836938735660) (lf 64324987412517) (lf 64324987412517)) (node (lf 761883) (lf 122608164421682) (lf 761883) (lf 761883)) (node (lf 3162411) (lf 801737501433020464) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1409359877) (lf 107214597963804) (lf 8781451911086266007590) (lf 1409359877)) (node (lf 8191210140627843072142) (lf 1144046256949018648) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 614467) (lf 1135039059975962682) (lf 614467) (lf 614467)) (node (lf 7315693637) (lf 882808890184990728) (lf 7315693637) (lf 7315693637))) (node (node (lf 1138699) (lf 954865386523361338) (lf 130854635290728) (lf 1138699)) (node (lf 97318121824421) (lf 1135019264605519900) (lf 97318121824421) (lf 97318121824421)) (node (lf 114912724082829) (lf 116007604486152) (lf 114912724082829) (lf 114912724082829)) (node (lf 13503584176538450182222) (lf 1071960074803331084) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 26939175854089) (lf 837748699420655632) (lf 26939175854089) (lf 26939175854089)) (node (lf 7449485351) (lf 7527082322370501181480) (lf 7449485351) (lf 7449485351)) (node (lf 132506252353737) (lf 950356289404665892) (lf 132506252353737) (lf 132506252353737)) (node (lf 16980353213) (lf 87970863284244) (lf 16980353213) (lf 16980353213))) (node (node (lf 954862087250813060) (lf 131951596109848) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 64874877435942) (lf 9297996781644673400884) (lf 64874877435942) (lf 64874877435942)) (node (lf 2056395) (lf 14966816884) (lf 2056395) (lf 2056395)) (node (lf 3244369) (lf 114361827065936) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11074183301) (lf 16106676252) (lf 801734199140040746) (lf 11074183301)) (node (lf 1368227) (lf 927833887449874460) (lf 1368227) (lf 1368227)) (node (lf 125907840311429) (lf 1080977173957427276) (lf 125907840311429) (lf 125907840311429)) (node (lf 1621353597059760200) (lf 6493893502061884063756) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 42333143932939) (lf 1144024267454660680) (lf 42333143932939) (lf 42333143932939)) (node (lf 102815948431499) (lf 1144052852273938460) (lf 102815948431499) (lf 102815948431499)) (node (lf 8707800064226900869260) (lf 950356287928270862) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175194321) (lf 1071944681774759950) (lf 16175194321) (lf 16175194321))) (node (node (lf 97317584773263) (lf 8264898028930557345808) (lf 97317584773263) (lf 97317584773263)) (node (lf 3288702993) (lf 9371873823335123632168) (lf 3288702993) (lf 3288702993)) (node (lf 64327135043605) (lf 950357389050527782) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114734817) (lf 747687708834709540) (lf 17114734817) (lf 17114734817))) (node (node (lf 1253401) (lf 9297915701458217795608) (lf 1253401) (lf 1253401)) (node (lf 1499305) (lf 9298113875234985246772) (lf 1499305) (lf 1499305)) (node (lf 15101305037) (lf 6567671468958578475016) (lf 15101305037) (lf 15101305037)) (node (lf 3342701) (lf 6272640672762163413028) (lf 3342701) (lf 3342701)))) (node (node (node (lf 7305658333200028598407) (lf 1135014319085289502) (lf 882808892869345328) (lf 7305658333200028598407)) (node (lf 125906229502117) (lf 819754091852234780) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729796874309) (lf 1080987069696442446) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040943819) (lf 87970326315020) (lf 16040943819) (lf 16040943819))) (node (node (lf 95117487743109) (lf 131955623100451) (lf 95117487743109) (lf 95117487743109)) (node (lf 59926672416781) (lf 7600878300367170224158) (lf 59926672416781) (lf 59926672416781)) (node (lf 113813078204559) (lf 950352989795991572) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727329169461) (lf 792711606722494478) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7674638256168252850316) (lf 1080966174814453776) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 92487031319406406334308386) (lf 7379517379178834346028) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 974919) (lf 116009886089258) (lf 974919) (lf 974919)) (node (lf 3211529) (lf 104464746020902) (lf 3211529) (lf 3211529))) (node (node (lf 1946378259) (lf 9371756720948718764056) (lf 1946378259) (lf 1946378259)) (node (lf 103916399648923) (lf 9371846809433940754486) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332622934096) (lf 792721504474628104) (lf 53332622934096) (lf 53332622934096)) (node (lf 1008913528579162128) (lf 855780697229885476) (lf 1008913528579162128) (lf 1008913528579162128))))) (node (node (node (node (lf 1138823) (lf 1008889885857701912) (lf 8707800041680603316260) (lf 1138823)) (node (lf 51679127093262) (lf 8265069170114444247064) (lf 51679127093262) (lf 51679127093262)) (node (lf 1135011022429913260) (lf 1080973874214535226) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1892547) (lf 846770197561163784) (lf 1892547) (lf 1892547))) (node (node (lf 110510650499205) (lf 1008906383028650038) (lf 12752224372) (lf 110510650499205)) (node (lf 1035927981061849222) (lf 1135009369000722460) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15772278987) (lf 1004392885984198664) (lf 15772278987) (lf 15772278987)) (node (lf 130307497500845) (lf 846773496364531724) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 113810124955787) (lf 684626310076760080) (lf 113810124955787) (lf 113810124955787)) (node (lf 130303739076749) (lf 1080987066475216926) (lf 130303739076749) (lf 130303739076749)) (node (lf 132505178595533) (lf 14966816928) (lf 132505178595533) (lf 132505178595533)) (node (lf 17114816747) (lf 738678309751390228) (lf 17114816747) (lf 17114816747))) (node (node (lf 83418980840616371656237060) (lf 9372080975723843518480) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12685058227) (lf 1135039059036438572) (lf 12685058227) (lf 12685058227)) (node (lf 4501428942933141831706) (lf 1062965522482430002) (lf 4501428942933141831706) (lf 4501428942933141831706)) (node (lf 3227955) (lf 936845490254381104) (lf 3227955) (lf 3227955)))) (node (node (node (lf 2483134469) (lf 112161125400604) (lf 103365233934374) (lf 2483134469)) (node (lf 123705863954577) (lf 819741997224149020) (lf 123705863954577) (lf 123705863954577)) (node (lf 1613893) (lf 1080976074177347656) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 1071960074534895624) (lf 6778560549) (lf 6778560549))) (node (node (lf 9597722763) (lf 131953878130746) (lf 9597722763) (lf 9597722763)) (node (lf 97318121824393) (lf 131955220398108) (lf 97318121824393) (lf 97318121824393)) (node (lf 121510062301381) (lf 122608164110348) (lf 121510062301381) (lf 121510062301381)) (node (lf 132507192058063) (lf 936825696092291084) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 44531361882121) (lf 1008885487810871312) (lf 44531361882121) (lf 44531361882121)) (node (lf 7449436175) (lf 9297969753449839362088) (lf 7449436175) (lf 7449436175)) (node (lf 8855446076609906966728) (lf 122608164306980) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 69827176611934) (lf 846770198366470164) (lf 69827176611934) (lf 69827176611934))) (node (node (lf 3691192343) (lf 6715326495137909162008) (lf 3691192343) (lf 3691192343)) (node (lf 12819292339) (lf 8265042163909842763828) (lf 12819292339) (lf 12819292339)) (node (lf 1810525) (lf 14161526900) (lf 1810525) (lf 1810525)) (node (lf 3195235) (lf 12617777268) (lf 3195235) (lf 3195235)))) (node (node (node (lf 1105927) (lf 139648916504604) (lf 103365502369834) (lf 1105927)) (node (lf 29140078370853) (lf 1134999473395925020) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412670170696942895236) (lf 9298113888429124780108) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1621353597059530792) (lf 8781289767206029213708) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 42334217707533) (lf 954875284275494988) (lf 42334217707533) (lf 42334217707533)) (node (lf 1053936882281627786) (lf 9297915704756752678942) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1695823) (lf 950367283044712462) (lf 1695823) (lf 1695823)) (node (lf 16175177905) (lf 738668411193950222) (lf 16175177905) (lf 16175177905))) (node (node (lf 97316510998665) (lf 7527046280379342618640) (lf 97316510998665) (lf 97316510998665)) (node (lf 132503030833297) (lf 9371900844932887904296) (lf 132503030833297) (lf 132503030833297)) (node (lf 121510330671253) (lf 950373881725190182) (lf 121510330671253) (lf 121510330671253)) (node (lf 1974497) (lf 103365100175396) (lf 1974497) (lf 1974497))) (node (node (lf 48380189523976) (lf 7379472332187444281368) (lf 48380189523976) (lf 48380189523976)) (node (lf 1482905) (lf 9371954894725486215220) (lf 1482905) (lf 1482905)) (node (lf 1135030266232471756) (lf 630578722407284744) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3195253) (lf 7674593222366639472676) (lf 3195253) (lf 3195253)))) (node (node (node (lf 22541666230281) (lf 810742501865848876) (lf 1071960077219250224) (lf 22541666230281)) (node (lf 8412526040113757855906) (lf 927840484519739420) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 3246987285079943315464) (lf 1144046260572897358) (lf 3246987285079943315464) (lf 3246987285079943315464)) (node (lf 1941613) (lf 6272631652368769122316) (lf 1941613) (lf 1941613))) (node (node (lf 774698310208405636) (lf 1144030866671910996) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 103915728511147) (lf 9297978755151535980574) (lf 103915728511147) (lf 103915728511147)) (node (lf 8781650092566125297806) (lf 116011228626964) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 112434676543674628493180980) (lf 882808890587643918) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10134659219) (lf 1080973871395962896) (lf 10134659219) (lf 10134659219)) (node (lf 102816485367955) (lf 9371765739143089799212) (lf 102816485367955) (lf 102816485367955)) (node (lf 1728663) (lf 950357389721616432) (lf 1728663) (lf 1728663)) (node (lf 3244301) (lf 1071947981517602854) (lf 3244301) (lf 3244301))) (node (node (lf 2080595979) (lf 9297978751853001097240) (lf 2080595979) (lf 2080595979)) (node (lf 138001528610987) (lf 9371864823832450269238) (lf 138001528610987) (lf 138001528610987)) (node (lf 1013431976714698912) (lf 936836692550746120) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 1144021517400522768) (lf 8781442902787499622436) (lf 1144021517400522768) (lf 1144021517400522768))))) (node (node (node (node (lf 1204363) (lf 1135014318682636312) (lf 846770199574429734) (lf 1204363)) (node (lf 105014166282395) (lf 8265096191712208519192) (lf 105014166282395) (lf 105014166282395)) (node (lf 140200551866527) (lf 9298086856935755857978) (lf 140200551866527) (lf 140200551866527)) (node (lf 1990851) (lf 765686710423339016) (lf 1990851) (lf 1990851))) (node (node (lf 110512261177481) (lf 131953610481718) (lf 1071964476071067716) (lf 110512261177481)) (node (lf 57727112241189) (lf 1008916274136809500) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928551710733) (lf 1004399483054063624) (lf 59928551710733) (lf 59928551710733)) (node (lf 8855504637150434525356) (lf 8707655913298387664908) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 927820697673220230) (lf 1080947483116503056) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 8707655931444491223180) (lf 1144046257351671838) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912858284177) (lf 14161281128) (lf 114912858284177) (lf 114912858284177)) (node (lf 9372081034555501134010) (lf 801728704534691860) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 117108257235077) (lf 810731499300290584) (lf 117108257235077) (lf 117108257235077)) (node (lf 103915996995733) (lf 7600878312461798129716) (lf 103915996995733) (lf 103915996995733)) (node (lf 2056413) (lf 116011631607876) (lf 2056413) (lf 2056413)) (node (lf 3350935) (lf 96767761612848) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630814725) (lf 116559171977244) (lf 936839988938145830) (lf 4630814725)) (node (lf 123156108132496) (lf 1008893184392282140) (lf 123156108132496) (lf 123156108132496)) (node (lf 97926681115943859833552900) (lf 9371873840927309676616) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 129757741613220) (lf 7674728314962298044424) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 10403045515) (lf 1144021520219095098) (lf 10403045515) (lf 10403045515)) (node (lf 11342749833) (lf 131955623100444) (lf 11342749833) (lf 11342749833)) (node (lf 121510062301325) (lf 116007872921612) (lf 121510062301325) (lf 121510062301325)) (node (lf 9372026984762366017742) (lf 765699907113009166) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 360314359609671692) (lf 6198817656675055681552) (lf 360314359609671692) (lf 360314359609671692)) (node (lf 3288703017) (lf 7822257249148155150376) (lf 3288703017) (lf 3288703017)) (node (lf 8855446076609772716176) (lf 950373881590972452) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 17114816751) (lf 792714906062684180) (lf 17114816751) (lf 17114816751))) (node (node (lf 10268893319) (lf 8264852997332330070040) (lf 10268893319) (lf 10268893319)) (node (lf 12819292311) (lf 1080976072835170356) (lf 12819292311) (lf 12819292311)) (node (lf 6510321693) (lf 1062965524495695952) (lf 6510321693) (lf 6510321693)) (node (lf 3211625) (lf 12751994996) (lf 3211625) (lf 3211625)))) (node (node (node (lf 10134560903) (lf 900827138461597726) (lf 7674728333653995716650) (lf 10134560903)) (node (lf 88255274378863047984037892) (lf 900814488306286620) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13893181639) (lf 9371954907919625748556) (lf 13893181639) (lf 13893181639)) (node (lf 7315742763) (lf 747685508469276684) (lf 7315742763) (lf 7315742763))) (node (node (lf 81000833945388945089052676) (lf 1144026466477916236) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055131685) (lf 1080958479172468766) (lf 26941055131685) (lf 26941055131685)) (node (lf 4058707078566841499662) (lf 1062965520066510862) (lf 4058707078566841499662) (lf 4058707078566841499662)) (node (lf 1990771) (lf 747675610448707598) (lf 1990771) (lf 1990771))) (node (node (lf 114910844559501) (lf 1080962876279521296) (lf 114910844559501) (lf 114910844559501)) (node (lf 131953275011216) (lf 1135039058768003112) (lf 131953275011216) (lf 131953275011216)) (node (lf 117112082825364) (lf 116009617752102) (lf 117112082825364) (lf 117112082825364)) (node (lf 3227907) (lf 90170691747876) (lf 3227907) (lf 3227907))) (node (node (lf 10268893321) (lf 8264916047727113371672) (lf 10268893321) (lf 10268893321)) (node (lf 67074169126938) (lf 7527109351664846848054) (lf 67074169126938) (lf 67074169126938)) (node (lf 778271) (lf 846754804398145544) (lf 778271) (lf 778271)) (node (lf 3252619) (lf 846770199440212004) (lf 3252619) (lf 3252619)))) (node (node (node (lf 79790579942186610048679940) (lf 1144008874291871788) (lf 96764808724528) (lf 79790579942186610048679940)) (node (lf 3691323431) (lf 1135006070465789980) (lf 3691323431) (lf 3691323431)) (node (lf 114912455598217) (lf 9371954912317672259668) (lf 114912455598217) (lf 114912455598217)) (node (lf 13429788191944845590572) (lf 7231862344203410636812) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 918828891447050372) (lf 1135030262339436640) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 95119232770189) (lf 1080973872335487006) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750412365) (lf 116009483894820) (lf 53331750412365) (lf 53331750412365)) (node (lf 7986798647) (lf 1071960074937548814) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013756563) (lf 9371864802941729341456) (lf 12013756563) (lf 12013756563)) (node (lf 133603213598867) (lf 8265042159511796252716) (lf 133603213598867) (lf 133603213598867)) (node (lf 6510288981) (lf 116011228856368) (lf 6510288981) (lf 6510288981)) (node (lf 3293461) (lf 103365502828586) (lf 3293461) (lf 3293461))) (node (node (lf 12550660251) (lf 1080966175351324696) (lf 12550660251) (lf 12550660251)) (node (lf 9224227824150620029098) (lf 9298086854736732602422) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 876647) (lf 6125057697579801018376) (lf 876647) (lf 876647)) (node (lf 756694357796782104) (lf 882808892064038948) (lf 756694357796782104) (lf 756694357796782104)))))) (node (node (node (node (node (lf 548871) (lf 878304192119652376) (lf 103365099814948) (lf 548871)) (node (lf 414347110381682700) (lf 1080973871932833816) (lf 414347110381682700) (lf 414347110381682700)) (node (lf 103916399665325) (lf 9371900852629469298742) (lf 103916399665325) (lf 103916399665325)) (node (lf 106994141370981130044981282) (lf 8781388844198808289288) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 84122371432583) (lf 1008905283517022260) (lf 936846586007912498) (lf 84122371432583)) (node (lf 127005875314855) (lf 954863182198259740) (lf 127005875314855) (lf 127005875314855)) (node (lf 114362699776136) (lf 1144046261780856928) (lf 114362699776136) (lf 114362699776136)) (node (lf 132507057873069) (lf 7231871351402665394188) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5301739535) (lf 1144037459110920259) (lf 5301739535) (lf 5301739535)) (node (lf 97318390243469) (lf 9371864810638310735902) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750395977) (lf 122606956314666) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523833459) (lf 8781532962685419290638) (lf 8523833459) (lf 8523833459))) (node (node (lf 15944596496389) (lf 9298113855443775946768) (lf 15944596496389) (lf 15944596496389)) (node (lf 8929061901273685835922) (lf 9298077842039919706156) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5973286937) (lf 116010288840752) (lf 5973286937) (lf 5973286937)) (node (lf 3309861) (lf 1062942981286101034) (lf 3309861) (lf 3309861)))) (node (node (node (lf 7158066364012550996100) (lf 94568939094044) (lf 792724800862027814) (lf 7158066364012550996100)) (node (lf 8191075032088930599054) (lf 9298167903037351002136) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 139650796044446) (lf 1080987068354265146) (lf 139650796044446) (lf 139650796044446)) (node (lf 7047258181) (lf 792708308187611144) (lf 7047258181) (lf 7047258181))) (node (node (lf 7379454317793297612932) (lf 1144014371850010678) (lf 130854501073000) (lf 7379454317793297612932)) (node (lf 57727649128485) (lf 954875276826345500) (lf 57727649128485) (lf 57727649128485)) (node (lf 3394561239868911419404) (lf 116007604387848) (lf 3394561239868911419404) (lf 3394561239868911419404)) (node (lf 8523735147) (lf 936852085981970444) (lf 8523735147) (lf 8523735147))) (node (node (lf 9346855575561) (lf 774698303697944592) (lf 9346855575561) (lf 9346855575561)) (node (lf 3288686607) (lf 9297933724652820332584) (lf 3288686607) (lf 3288686607)) (node (lf 114912724066449) (lf 14966587508) (lf 114912724066449) (lf 114912724066449)) (node (lf 16980599021) (lf 87970863185940) (lf 16980599021) (lf 16980599021))) (node (node (lf 954862087250813074) (lf 927825091356753944) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 846776247694688404) (lf 7600896326860307644468) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1728715) (lf 129757338894444) (lf 1728715) (lf 1728715)) (node (lf 3293509) (lf 97867273240626) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10000375941) (lf 123158389325852) (lf 846773498377797674) (lf 10000375941)) (node (lf 352291) (lf 819747494782369820) (lf 352291) (lf 352291)) (node (lf 117111478853765) (lf 9371954905720602493000) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040911015) (lf 1071931485487693832) (lf 16040911015) (lf 16040911015))) (node (node (lf 7453250302387237781643) (lf 131954818703432) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3959775243) (lf 1144037459110920220) (lf 3959775243) (lf 3959775243)) (node (lf 130306960629901) (lf 1004392886386851854) (lf 130306960629901) (lf 130306960629901)) (node (lf 1144045712696983758) (lf 936836692953399310) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 88520417992841) (lf 7527028265980833103888) (lf 88520417992841) (lf 88520417992841)) (node (lf 401425) (lf 7822338313941447966760) (lf 401425) (lf 401425)) (node (lf 1990867) (lf 116009483534372) (lf 1990867) (lf 1990867)) (node (lf 17114833137) (lf 1062952876085444628) (lf 17114833137) (lf 17114833137))) (node (node (lf 12282224791) (lf 6715371531134182948888) (lf 12282224791) (lf 12282224791)) (node (lf 12282405017) (lf 9371873829932193398836) (lf 12282405017) (lf 12282405017)) (node (lf 6241755165) (lf 720652915320127496) (lf 6241755165) (lf 6241755165)) (node (lf 3195245) (lf 130852622024808) (lf 3195245) (lf 3195245)))) (node (node (node (lf 13355835527) (lf 131952335372318) (lf 8781451916583824146480) (lf 13355835527)) (node (lf 125905692598437) (lf 131952938418204) (lf 125905692598437) (lf 125905692598437)) (node (lf 15503777927) (lf 1080980472626577486) (lf 15503777927) (lf 15503777927)) (node (lf 15906726091) (lf 104464343203852) (lf 15906726091) (lf 15906726091))) (node (node (lf 95117487743115) (lf 1008922871206674467) (lf 95117487743115) (lf 95117487743115)) (node (lf 59926403964941) (lf 9371756724247253647390) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912858267791) (lf 116009215361044) (lf 114912858267791) (lf 114912858267791)) (node (lf 68727329415221) (lf 8781415869095107444750) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 6493974569610265067656) (lf 9297978747454954586128) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 32439284424723) (lf 8264952087519248678956) (lf 32439284424723) (lf 32439284424723)) (node (lf 974931) (lf 116011228807210) (lf 974931) (lf 974931)) (node (lf 3326211) (lf 792724804620124198) (lf 3326211) (lf 3326211))) (node (node (lf 720660063086346376) (lf 7822230218754297856024) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 105016045559979) (lf 8265042165009354391606) (lf 105016045559979) (lf 105016045559979)) (node (lf 1843297) (lf 738678308946083848) (lf 1843297) (lf 1843297)) (node (lf 878288798419763216) (lf 8781415881189735350308) (lf 878288798419763216) (lf 878288798419763216))))) (node (node (node (node (lf 1204357) (lf 954870333587488792) (lf 7674728330355460833316) (lf 1204357)) (node (lf 1302559) (lf 9298077831044803428376) (lf 1302559) (lf 1302559)) (node (lf 103916332548268) (lf 1135039059707527222) (lf 103916332548268) (lf 103916332548268)) (node (lf 1876131) (lf 7674593206973476683784) (lf 1876131) (lf 1876131))) (node (node (lf 110512261111943) (lf 927848737836482614) (lf 12752224360) (lf 110512261111943)) (node (lf 1035927981128999074) (lf 1144014369366392860) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 13893214411) (lf 950340894362599432) (lf 13893214411) (lf 13893214411)) (node (lf 139104396091597) (lf 7231889365801174908940) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 87420906365063) (lf 139654084190334) (lf 87420906365063) (lf 87420906365063)) (node (lf 130304007577741) (lf 1080980469405351966) (lf 130304007577741) (lf 130304007577741)) (node (lf 12396576851988690042896) (lf 122607493185586) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16980599019) (lf 1071934784022577166) (lf 16980599019) (lf 16980599019))) (node (node (lf 46732801187861) (lf 9371954874934276915216) (lf 46732801187861) (lf 46732801187861)) (node (lf 64324987412501) (lf 1080987067414741036) (lf 64324987412501) (lf 64324987412501)) (node (lf 1007691) (lf 950367285460631602) (lf 1007691) (lf 1007691)) (node (lf 3244331) (lf 103365905481776) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2483101701) (lf 102265520603164) (lf 104466222465062) (lf 2483101701)) (node (lf 8191210140077751713934) (lf 9372080980121890029592) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1614019) (lf 1144046259230720058) (lf 1614019) (lf 1614019)) (node (lf 7315693605) (lf 936852085713534984) (lf 7315693605) (lf 7315693605))) (node (node (lf 1006739467) (lf 954870335869190202) (lf 8707800059272789360708) (lf 1006739467)) (node (lf 11342766245) (lf 1144026463994478620) (lf 11342766245) (lf 11342766245)) (node (lf 130305886871749) (lf 116009215295500) (lf 130305886871749) (lf 130305886871749)) (node (lf 140203907735787) (lf 103363489202188) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 44531361898505) (lf 900799095143366672) (lf 44531361898505) (lf 44531361898505)) (node (lf 7449485327) (lf 7822230227550390878248) (lf 7449485327) (lf 7449485327)) (node (lf 123709085524113) (lf 1004399484933111844) (lf 123709085524113) (lf 123709085524113)) (node (lf 139104127525053) (lf 6493992585651732906004) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1237015) (lf 1134990677302804504) (lf 1237015) (lf 1237015)) (node (lf 64874877435926) (lf 9371783757939645825076) (lf 64874877435926) (lf 64874877435926)) (node (lf 1663131) (lf 116012436930640) (lf 1663131) (lf 1663131)) (node (lf 3293521) (lf 12617777256) (lf 3293521) (lf 3293521)))) (node (node (node (lf 13221666949) (lf 16107724828) (lf 104466222497834) (lf 13221666949)) (node (lf 1400995) (lf 954855485616750620) (lf 1400995) (lf 1400995)) (node (lf 8412670172896167502018) (lf 9371873843126332932172) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1621353597059760168) (lf 846754804666581004) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 15944059559941) (lf 1144024269602144328) (lf 15944059559941) (lf 15944059559941)) (node (lf 129205167038635) (lf 7379454321087469649950) (lf 129205167038635) (lf 129205167038635)) (node (lf 8707854109071898132620) (lf 950357387439915022) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175194289) (lf 6125057700878335901710) (lf 16175194289) (lf 16175194289))) (node (node (lf 114909770817679) (lf 1080956279209656336) (lf 114909770817679) (lf 114909770817679)) (node (lf 3288670225) (lf 8265096200508301541416) (lf 3288670225) (lf 3288670225)) (node (lf 3394597273064513765396) (lf 116011094556710) (lf 3394597273064513765396) (lf 3394597273064513765396)) (node (lf 2072817) (lf 765702107344224292) (lf 2072817) (lf 2072817))) (node (node (lf 13745371906056) (lf 9371702677753190219800) (lf 13745371906056) (lf 13745371906056)) (node (lf 1499289) (lf 9371900851529957670964) (lf 1499289) (lf 1499289)) (node (lf 14832804045) (lf 846753704886501384) (lf 14832804045) (lf 14832804045)) (node (lf 3162479) (lf 6494001601647080685604) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1122313) (lf 1144021518340046878) (lf 936852088397889584) (lf 1122313)) (node (lf 125905692565637) (lf 837768490630152220) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120437257) (lf 9298167932724164952142) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943787) (lf 1062937482385784844) (lf 16040943787) (lf 16040943787))) (node (node (lf 112709673787525) (lf 131955623100483) (lf 112709673787525) (lf 112709673787525)) (node (lf 59926403915789) (lf 7822239229252087496734) (lf 59926403915789) (lf 59926403915789)) (node (lf 131405532684431) (lf 950356288330924052) (lf 131405532684431) (lf 131405532684431)) (node (lf 13724936101522781798484) (lf 8781442890692871716878) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 7674638256168252850312) (lf 9297996761853464100880) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 92487031301390908245950482) (lf 7600878308063751618604) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 581655) (lf 1062965521945559082) (lf 581655) (lf 581655)) (node (lf 3293449) (lf 936839992696242214) (lf 3293449) (lf 3293449))) (node (node (lf 1946378251) (lf 7822239225953552613400) (lf 1946378251) (lf 1946378251)) (node (lf 103916399583387) (lf 8265060179407863906358) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332622901328) (lf 801728703729385480) (lf 53332622901328) (lf 53332622901328)) (node (lf 131954482741264) (lf 7674638258362913259556) (lf 131954482741264) (lf 131954482741264))))) (node (node (node (node (lf 1204359) (lf 1008913529116033048) (lf 8781587017975575740452) (lf 1204359)) (node (lf 51679127060494) (lf 1080977170467766296) (lf 51679127060494) (lf 51679127060494)) (node (lf 138551150149804) (lf 9298059835337991585850) (lf 138551150149804) (lf 138551150149804)) (node (lf 1990891) (lf 855777396815904776) (lf 1990891) (lf 1990891))) (node (node (lf 110511187370117) (lf 1008906378532118582) (lf 936856487249707076) (lf 110511187370117)) (node (lf 1384489) (lf 1144016568389681180) (lf 1384489) (lf 1384489)) (node (lf 13893197963) (lf 950350789967396872) (lf 13893197963) (lf 13893197963)) (node (lf 139104127393965) (lf 855780695619272716) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 113810124955783) (lf 7526956208386795044880) (lf 113810124955783) (lf 113810124955783)) (node (lf 130304812884109) (lf 9298167906335885885470) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912858316945) (lf 14161526944) (lf 114912858316945) (lf 114912858316945)) (node (lf 17114816699) (lf 747685509006147604) (lf 17114816699) (lf 17114816699))) (node (node (lf 99516071190675) (lf 711652306021744664) (lf 99516071190675) (lf 99516071190675)) (node (lf 12148170917) (lf 1144046258291195948) (lf 12148170917) (lf 12148170917)) (node (lf 1827037) (lf 1071972721737187378) (lf 1827037) (lf 1827037)) (node (lf 3277107) (lf 96767761514544) (lf 3277107) (lf 3277107)))) (node (node (node (lf 4630618117) (lf 112163272884252) (lf 1062952877293404198) (lf 4630618117)) (node (lf 123705863905425) (lf 918821190502694940) (lf 123705863905425) (lf 123705863905425)) (node (lf 46734412161093) (lf 9298077857433082495048) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676933) (lf 103363220766728) (lf 15906676933) (lf 15906676933))) (node (node (lf 10403029131) (lf 131954483085370) (lf 10403029131) (lf 10403029131)) (node (lf 11342766217) (lf 1135020364117164060) (lf 11342766217) (lf 11342766217)) (node (lf 130306155323589) (lf 950367282910494732) (lf 130306155323589) (lf 130306155323589)) (node (lf 140203907735759) (lf 846758103335731214) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 44533509398541) (lf 131951059238928) (lf 44533509398541) (lf 44533509398541)) (node (lf 7449403407) (lf 8264961092519480180776) (lf 7449403407) (lf 7449403407)) (node (lf 8855378520966094717072) (lf 116011228758052) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 69827176546398) (lf 6567833605142233874452) (lf 69827176546398) (lf 69827176546398))) (node (node (lf 3691241495) (lf 7379409281792660979736) (lf 3691241495) (lf 3691241495)) (node (lf 12282388647) (lf 9371846808334429126708) (lf 12282388647) (lf 12282388647)) (node (lf 6510321749) (lf 950373883738456132) (lf 6510321749) (lf 6510321749)) (node (lf 3309923) (lf 114361961283664) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1006706695) (lf 139651063988252) (lf 1062952877561839658) (lf 1006706695)) (node (lf 55528894308389) (lf 1144006672784883740) (lf 55528894308389) (lf 55528894308389)) (node (lf 8412670172895966150788) (lf 9371900864724097204300) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1621353596925313064) (lf 720657313635139596) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 42333143932933) (lf 1008918479804039244) (lf 42333143932933) (lf 42333143932933)) (node (lf 8633913990596238000266) (lf 9371702681051725103134) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 61028331806735) (lf 950373880114577422) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507057660081) (lf 8707601871202370748430) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 114908697043081) (lf 1080958478232944656) (lf 114908697043081) (lf 114908697043081)) (node (lf 132503030800529) (lf 1080987067146305576) (lf 132503030800529) (lf 132503030800529)) (node (lf 120960574963908) (lf 116009617653798) (lf 120960574963908) (lf 120960574963908)) (node (lf 139654890127584) (lf 104464611803172) (lf 139654890127584) (lf 139654890127584))) (node (node (lf 48380189507592) (lf 7527046284777389129752) (lf 48380189507592) (lf 48380189507592)) (node (lf 1384601) (lf 1135039059573309492) (lf 1384601) (lf 1384601)) (node (lf 794719) (lf 720654014831771656) (lf 794719) (lf 794719)) (node (lf 3277173) (lf 747687705076613156) (lf 3277173) (lf 3277173)))) (node (node (node (lf 40133852274697) (lf 918828892922937388) (lf 103365905121328) (lf 40133852274697)) (node (lf 8412490009117514285188) (lf 954862082686615580) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 114912455614661) (lf 9372081009808703979598) (lf 114912455614661) (lf 114912455614661)) (node (lf 68726792478797) (lf 6493992581253686394892) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 918813498284261508) (lf 131956428505123) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 97318390292621) (lf 9371765731446508404766) (lf 97318390292621) (lf 97318390292621)) (node (lf 8781650092566125265038) (lf 116008409694228) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8523800691) (lf 936852086116188174) (lf 8523800691) (lf 8523800691))) (node (node (lf 10403094675) (lf 9371846788543219826704) (lf 10403094675) (lf 10403094675)) (node (lf 102816619585683) (lf 1080966176693501996) (lf 102816619585683) (lf 102816619585683)) (node (lf 1827015) (lf 1004400585250062384) (lf 1827015) (lf 1827015)) (node (lf 3293453) (lf 91270203473958) (lf 3293453) (lf 3293453))) (node (node (lf 3959676955) (lf 9371765728147973521432) (lf 3959676955) (lf 3959676955)) (node (lf 102816351084699) (lf 7822347328837284118582) (lf 102816351084699) (lf 102816351084699)) (node (lf 843877) (lf 87970057879560) (lf 843877) (lf 843877)) (node (lf 89620398440472) (lf 792723702155706404) (lf 89620398440472) (lf 89620398440472))))) (node (node (node (node (lf 1335435) (lf 1144003925751349272) (lf 765703203903062054) (lf 1335435)) (node (lf 88521357582479) (lf 1080980469002698776) (lf 88521357582479) (lf 88521357582479)) (node (lf 140200551833759) (lf 8265096210403906191418) (lf 140200551833759) (lf 140200551833759)) (node (lf 8929278100447367282850) (lf 846773496096096264) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 110512261243017) (lf 131953609695286) (lf 114361826607184) (lf 110512261243017)) (node (lf 26940786663433) (lf 131954817695772) (lf 26940786663433) (lf 26940786663433)) (node (lf 59928820162629) (lf 950357387037261832) (lf 59928820162629) (lf 59928820162629)) (node (lf 9298240007368015970476) (lf 8781442889593360089100) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 927828394321764490) (lf 9297843639466133225488) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 8707709976289488486540) (lf 9372080983420424912926) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 123709085573265) (lf 14966587496) (lf 123709085573265) (lf 123709085573265)) (node (lf 2072701) (lf 103364831641620) (lf 2072701) (lf 2072701))) (node (node (lf 117110136316053) (lf 819738698689249304) (lf 117110136316053) (lf 117110136316053)) (node (lf 12685058213) (lf 8264961099116549947444) (lf 12685058213) (lf 12685058213)) (node (lf 1810587) (lf 122608701374532) (lf 1810587) (lf 1810587)) (node (lf 3178821) (lf 103366039699506) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9463472261) (lf 116561319460892) (lf 936839989743452198) (lf 9463472261)) (node (lf 1008894837821472912) (lf 131951998779420) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 117111747322053) (lf 9298113886230101524552) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892455) (lf 936823496263729160) (lf 1892455) (lf 1892455))) (node (node (lf 11476787339) (lf 918844288233209928) (lf 11476787339) (lf 11476787339)) (node (lf 11879653513) (lf 1135023662652096540) (lf 11879653513) (lf 11879653513)) (node (lf 130306155323533) (lf 950340894765252622) (lf 130306155323533) (lf 130306155323533)) (node (lf 1144046262788374758) (lf 792721504877281294) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 79724190736521) (lf 6715326490739862650896) (lf 79724190736521) (lf 79724190736521)) (node (lf 401453) (lf 9371783751342576058408) (lf 401453) (lf 401453)) (node (lf 1728595) (lf 116009483436068) (lf 1728595) (lf 1728595)) (node (lf 17114816703) (lf 846774596413046804) (lf 17114816703) (lf 17114816703))) (node (node (lf 12282175639) (lf 1080950782188306456) (lf 12282175639) (lf 12282175639)) (node (lf 12282290327) (lf 9298077846437966217268) (lf 12282290327) (lf 12282290327)) (node (lf 6241820749) (lf 1071972723750453328) (lf 6241820749) (lf 6241820749)) (node (lf 3228009) (lf 1062957274937262148) (lf 3228009) (lf 3228009)))) (node (node (node (lf 11208302727) (lf 918841536971112478) (lf 882798992432857130) (lf 11208302727)) (node (lf 88255274414891845003001860) (lf 918828887084204060) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15503794375) (lf 1135039061183922252) (lf 15503794375) (lf 15503794375)) (node (lf 7449960523) (lf 765699906978791436) (lf 7449960523) (lf 7449960523))) (node (node (lf 81000834017446539126980612) (lf 954876383787122766) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055131661) (lf 9371720695450234617886) (lf 26941055131661) (lf 26941055131661)) (node (lf 4058707078566841466894) (lf 1062972117136277518) (lf 4058707078566841466894) (lf 4058707078566841466894)) (node (lf 7852679219) (lf 8707610878401625505806) (lf 7852679219) (lf 7852679219))) (node (node (lf 97317584773257) (lf 9371756716550672252944) (lf 97317584773257) (lf 97317584773257)) (node (lf 131953274978448) (lf 1144046258022760488) (lf 131953274978448) (lf 131953274978448)) (node (lf 729171) (lf 950356289807319082) (lf 729171) (lf 729171)) (node (lf 3252619) (lf 1062939682751217700) (lf 3252619) (lf 3252619))) (node (node (lf 88520954912905) (lf 1080958478769815576) (lf 88520954912905) (lf 88520954912905)) (node (lf 67074169061402) (lf 7822257256844736544822) (lf 67074169061402) (lf 67074169061402)) (node (lf 1843423) (lf 7674485120582419595272) (lf 1843423) (lf 1843423)) (node (lf 3187075) (lf 7231889378995314442276) (lf 3187075) (lf 3187075)))) (node (node (node (lf 79791760605864921497911300) (lf 900818892459933748) (lf 1071953476122951728) (lf 79791760605864921497911300)) (node (lf 3691307015) (lf 1144013269854748700) (lf 3691307015) (lf 3691307015)) (node (lf 114362699792580) (lf 1135039061720793172) (lf 114362699792580) (lf 114362699792580)) (node (lf 13429720636300764741676) (lf 8707601870102859120652) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 918828891648401540) (lf 1135030259721961539) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 130303739125925) (lf 9298059819944828796958) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535523155985) (lf 122606553661476) (lf 44535523155985) (lf 44535523155985)) (node (lf 2056315) (lf 103363623419918) (lf 2056315) (lf 2056315))) (node (node (lf 7748434236364146507923) (lf 1080977169930895376) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 6863008549520194945170) (lf 1080973873275011116) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 5973385289) (lf 950373882396278832) (lf 5973385289) (lf 5973385289)) (node (lf 3178789) (lf 104465014456362) (lf 3178789) (lf 3178789))) (node (node (lf 12550627475) (lf 9297996766251510611992) (lf 12550627475) (lf 12550627475)) (node (lf 9224227824150620029082) (lf 9371873831031705026614) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 942183) (lf 6493992579054663139336) (lf 942183) (lf 942183)) (node (lf 774708756306296856) (lf 936852087592583204) (lf 774708756306296856) (lf 774708756306296856)))))))
set_option maxRecDepth 524288 in
private def p31734 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c7c70d8e410dea19742a5854d0d02115c71e5149876a38e28a3c179228b011c0d15143896216ca8a0c6430ca5444687d82db081e38ba87dc3951c5d115e24d8456a1db11840134e438856153421d4e259c4a43b488883b704a2450414a86471c860ca487d514180ca377c19390fba1f6386a888d0ed076e4444712513f84a2184430b8295002e0e1a89bc251226d44461289111226f005400e82950c260e1a888c25122220a5400b8065070e377c30b8327226d4446308864705b2390c1948e1aa1db38941288e0f065643b41968ddf1c8638e405f9110a27b196c33e513b815e04a406d513785b2386a895c06b05251f6e324857a84df44ac13747698ed21f6a3dfc7dd0f7d44d6331869aa26708040ff80268ee71f843b947598eb20022898c1ff07fd44b631c869aa247089408c51218ce216ca88fc04904960e7c13d4dd1885e131422b4877885618c42a6843c8efb092c02683a504f51a8e2e8855a84e3130425785b284df09bc1388e2504961a8c16d91051c7a10ac88f827704ea00340148049009a37446f282df05da386c7208e2f0efa19a416b8e2b0812391435086310a9a21da88fc6a305b6441471e842b04de09c471286210c72390472282ed05c2374470d8e2f009242dc05c83a50736379471580fd0a9a00ec43bc49b10ee10f2351c6a31c5d1e4e3ef8792a2371d0421147d98b5a133a3b2c7650fb1442e2178456a18f01ac2bd4b658fa21f5a351c39f0d4521de36f87618f4a1d843eb86f28d4709bc87c8e3d10ee18e472090b71ba2133425286a316c942de1258049062209ca43bc24b04ea1a8e17d86a28f470194148475f851a0a3c00a861105b11a8e70d82711c4a43b419386a300ca377a351ce1b04e2389412590ed06520a443238e4284df39141c486a3049609bc13c804d1bca003c85b911f22660f6c138838f1c5638bc1bf82fb224509be85b9131216e0b6c3518639226e09c47208e4510ee09bc3108609071243e471e842b049600dc252867f0f921d7c3d1843d21da152c2a682911bca005c0d550b78d460e241388e25049609d413986390092390489a90c68d473914351911b1c551a8e157910b04e20e3c6f290ed071242dc026911f22660f6c12582d7017244b4351510b84e2448488547cd8ed21f3289cc7df0f15447e1238e1b224209247158247223e386a89bd121218d44ce1c482711c4a092c895913305b609d413986390092390489ac2ed1ba144ce1c4912b049644cc31c8275062638ba899d12b1c8a431c8908e1b10ee3904315838921f238f489791319ba20c44717512f8162129471d82caa1f3092c028863b04f1431e7228e41071209c4712824b220a09d41398e3d0c12002c024804d1ba213346f284a5071e43e471583b7052921de72083890496196432e8e1b2242431c13947c58f8a19fa351c24b04f618ec71e86391c8209c47128dd1099a129443b86a28f73181c3b487b8a25b0b6c1388e250496003405c827b1ba218e41768e40a25709c488582711c4a092c71c82af1c1e0cb41958e431bbe19bc05f82d907ce38ba894c43100ce13bc3228468a24f1a64892c6650cce16ca891d0ed078238e288dd11b1c36447c890c2fb1c5d447e1c4824b223e182c3068e2f07d60e1400e82d6a23f0e24125827b001a003c87d83850c2e0b5a3bec0491ba200341388e2504960bb47178e4107d61df288ec72b0d41446e161827122170abc8764271a21609c2886c2ad0496446413b86090c16443288cc00b001a0a4430882d4a22f19a416a436b82e60daa3cbc7610f2d445621780510c76114a889c42f00a218ec22a511187e21b123bec66905ad1d963b2877c8f1b1f7c3c6510f8a9a1bca886c29109a7005416a44cd89a6166c266510b860a38ba884c493099d441e3e587778f621dda3adc775082b1f743d142718572092c8828e3d221209c4883827484e301346f280491ba200a4006842b0496182c310863904e2390472284a50a9a10f43cf87a30eb61d7c3c687c905aa386c123865d01620b9c165868107b61c7c20a8e2ea2130ae41258273220f0e7c71751058496014431d8276a2071f24880c7dd0f0543fe317803904c143f633980c505ad43ee1f58e2e90ef02fc43b827b0c160b5287cce0f10ee0cec876832b065a377c72190f7817e43d633782d49c7719fc3c687df0f892556320864e8d47374419d8ddf02d604a44aa469f8b9617d2090c69f0c161a8a08fc11f002a048270bce171c420ca471d4e0d9c2e38341928e20a1e703142d950f1817e19a416c50ef8c8e198c36350ed9c1e38941928e1aa1d71b641af50e98bbe439e2a1857a9c0b0a8414c8e04a1cb177c289848f09e543362f090cca1c702e417b80f4a1c319bc36050df8ce20b5286ec4030e371c6c38c861ea1b7431411790d983f6009a32bc66d0cd616ca32ac6570bee195286bc1fb018d435624584a6a1a73d6415c8f92a1a3396c15c8e608ad715c42b58734a19f178422e848f0a2213ca866c45d09ed432e3888730a193123c26446c58cde0b62361c6c50c221b0a1eec1f107b91eae33985b287df0fbc06182d687fb1e843f087aa87f70ff42d883faa18f003416a50c5838207e411750c38bba07ac85d50c183fa08a285fc363075d42f62eb857d0b6e17aa85dc1b7042542e605b80bb0b6542de30d860b009a09ea85ac24304b9) (ReplayFast.packedGroup 6 0x179411350c18bca4302114c5e5045108ae2f2822aa39b10648e650fd849e43f2886c2f3221943162f290c4a40f06e40f3422f8bca08ba902c45f0af5480e22e851d0909480600b81a8a3ff123c26751fda2fa009a8fdc03f014147e62f0845d0af547de13e8f6aa2fb17948be51f18dda47c28fac5df0b9a148c2fa51f38b92464a703c6ed1c0d47c62e48720a363175c8d851ef8216043c0134e078b92381a8dec1bb237947b61199172a3d7177c11991628ab71d142ad518f8bba463a5bbc5c30316464a2adc74f0ab61d445c7470f8afa477a386c70f0e1a187a2adc74f0ab62ddc5cb91e98e12477c2b18734a3cf06ec118809b03cd47961d0840ea3bf16f42f5c5d70bd51e563ee8794a30346048eec56523a146be38491bea33f179422e851d233d461e3848734a30703bc013454f8a82153a8b8c0d30415156e3a8855aa22f0d0c4e250f5831645ea706c5a70af5156e8ef8d7d0ab5381e0c785509afb16f40f58b298bba2ca2104c18f04111d8e00487b10ec52dd62de85dd22e12db612790f496c706cc0e94adf8302082256ec6d502e12b6e22e91ae95b3026c0b8816f016a03f40258047090215e40f3455b8ea2156a4edce471c0e0a7470949d98e2210248c149d7869e255a0ebc24f222d073e0eb8565039d274e03d8e0c8ab7156c56d874515be16f42eb85eb217a158c56c87350d4606044ea455b95ba10244e98b670e8a2dac2ad91b313a1156e20485bd13ae17942ad49d78bae271420e841916d6461c5b149d58b26162c10449d3a3be175c2de89d3083247348b983cf0482044c8d885ed217a276427e850113b6275c8ee89d493a727145b6874513a62dbe2eb91b113c52db62f28b6d0ab7458c11889c506b20d0c85e8d7d0e9e1cb40f0855b17152db62de85d7138a07f420e83e707ca17ac2b2856316da47645ba4b6d8b7a175c4e285eb0b06158c2b285ed09f61cd439c85930d4a08241a18b6f04422db25b7c1810bae17ac2b187390aca06ec2f2822703ce2dbc1ac8f8d071e3e725b7c11302922dbc7bc8333076547862b285630765155e2a18556a3b7034c27f813ca2bf150c8af4add8e8a2b7287bd0f723412b7656e874f172d2b768ed874f15b947762a185d10aad476e8ed91dd0e2207f420083ff04a247341bb91e1017e0dcc8b989c5079e09040a6814705aa182c13a83431c42409414d8feca3c302fc03291190f46185401351dda3b6477c4e291e113a747742ed89d2a3c317948b18231138a0d648f051e384fa40928f0c34320d5476e8ed91dea38316048e051df8e9e2e3a8edc41903fa476a8ddc5430ba246ea8edc5db138a476c8ee89d3a362274a8eec5bd0bb6461a8edc5bd0bb627148ed91dd044217ac2f685650ac6160c27d87390d4a2db68ec8b6f219a2db28eec359138a0d0c7c751db837616f42f285db0462089c089918716df176c5b786ab0e72158c2f551878df609f48c383b2a3b309f41d951d78a364332109c5dd042547562a191baa3a717740818214a36b17248da50f78e2e106c0fe90f7239947462ed82128e6b176c39a51cf8342066c01351cd8bca071c0fe822ea39707c48da51c9891e16ca8e3c5d70e021cd28b9c5e522e5021e0488087004d47162c99174a38701dc0ea51c18316074a85dc5dd217543de87b8400a37f0d8c1ee51bd8bca107486051bb833e156a8dcc5470b6546de29084f6a36b0624104516783d6082287dc5830a1a17a2351c5430d452ca68c38212964f150c87d4b258b9a14a42fa4b238e0245d2590c70922e92916109858d0bd527165918a4522ce2ca42ed85bd164245c44e24b21a2ce2ca42ed83cf16421bec39a8701164e1d3c59251b38bb646c62de9170a35f1adc27851ad89d21b028d5c7150e26187a8d4c0470346007407e51a78a8e1c4c37151a58bae141c2f4455d8a8615728d1c33520e946862f18717083a1d0a8cfc11309e546762a185cf0ab5466e2a1855a8aaf10fc2ab51999f363de41998f66a32f150c2ab519582f20dfa8c9c1f1041146460f5918f8366084a8c6c1b322d9462e0e280ab88c215ea054c0a9001602aa8c4c5dd0206085a8c3c5650bd546163828720a3070dcc1ff51818bb617aa8bfc5c922c945f60fd810b044d45ee2c085518a8215428bcc5b7031a45aa8bbc1fd0bca43041ff81c1038e0e0a8bac5db0df61cd28b9c419038e43028b8c5850bd52c8e5918755164945be22e8484a2db17740fb8212a2d715042be8550a2d30dcc20b51678e922c928b2c7010e41458e0dd90c08d3f177c34f516183f608a212ec03d04b9457e2e7843f0ab11e2e05c90f48ed701fc3c587df0ed5457633786bea2570934324912a9c8309342bd86491c81456e30b861b02fa0e128acc61b0c22017c14843ef849e0fbc87982d4a2af011c07e51558f261dfa8a9c14301e903fe06185b281f703ec00680fea2a31b3c1ae44d38c8e19bc2698294a29f19a4169514d8cc60c828a5c0630af54526367835ea223088421050fb8b96156a720c06b052138e605f82d49c4b013c0d5445788ae38bc1f28e389c1f16cc85c84b101f91f5e39584168f4f1ec43d34783a2721dfa36ec45f09091a0614e8e0e88af3894128826f1c06090c87d911122920e041bf860d0c3a1b7400781791c8a37943198039072209843c187850fba1f443e487d71c5e103c20882f5061a)) (q (ReplayFast.packedGroup 6 0x10fc9714245848a09241d85327a17203da992d1972642466a991d19b232e05e4990c04f03454c7e2988484a63b14c488a531b8fb60a5298cd0c5262e08bc86d85af08ca13ca98bc579038a13cc98ac497004d4c4e27b84f50af216bc11746678cce1262988cded08e23e4a987c32b1ee94c36023804b0ab14c2e355873aa3df4a748f790d9a53a08b411581c521b14c260498089004d4b5602492d4a60f02d408e53058b0a17aa981c09d02dd4c0632892ff8f3a1e2297ec1fd04554bee232811109e54b8e04e92e2a53b07e40e0822895b71bb456d5227a53a10e2067c1f9244d032e06780caa5f3194403f92f78ede1f0297ac1f90b654bce2748538a5e300fc07b52ef89fa122c26e523d838a48f2976c0d31cad4bae3558ecca5d314bc24250f58b8643d27cfc18d1f3d1dd68808774a5cf19ec39152e5863243c419152e38a62121a96ed2dd25ca4b8c82352e585ba0ba474652e385c63a5296ecfeb25ba3f72970c2dd05d6415a96fc2e520e54b7616f8e7aa5b705d40e552018016480296cc04f22154b5e2c585ea9b5b36b47da52d58c720c5413d52d3836a074a968c4370a9d45ee1ff90df07f53e7e2e0917a9b5b3e7c1c68f549b1b36b469a838d1b194b3e18181d6859f0b3c30f52cd83e2172410552cb9c92375c0998ebea593117428d8484a58f06dc52252c58f361f3433f52c38312074a864c68f219106b62e9868f0991069e0d6800f034d45ee376917aa58314ac0b552bf801a028a065c0d30196002621c87a900114af602480f4a57702fc01347b98f7201c400452b989d214ea95bc70123e144b6334912ca56b02e416a52b38a2a13d28fdc05f23f54ac621985b2a55f16dc2f452ad8df6471a955c673018a0b524ecc1fd13b14aa60fb9180a54f18e4952c04904f54a8e1b992a18e2e0ffa94fc75b08714a763d48788a5371aec35c861ea53318dc229529783f60454113529588d215ea949c05b02394a460828ec6a51f02d407a528d8e2e1d0a945c45d09e14a262458594a50f012c22852858b5e133a941c06505294a0638884090e61432628a90c88f8b181c3e2527f86f21b8a7e0c63b22153dbe7e08f6f053a3d6a93ec1f7217549ee22e8538a4f310d42ae525f81a6497a93bc41f045149d621f9210a4e7012c2295271816a03e2923c51b248d49be2f98240a4db01140514445888a465a935c41f0e8549a602d80a2a4cf028c932c017034502ae03180aaa4c71c342d95261808a00fc266525f8b8e081c92ec591094d496e02380f4a4b3163c39d52578b261cd28e2d1c52175495624a86b109e1494e32d86230ca2494633f87b10f79493e1fc85b2a49b07f4117524b803a068a924c0bf16d9491e22e84f2a48b124c265524388b6136a3b3c64f0ece1ef2920c04508a1072624885b2838707240e1523f813a480a91ec1c1004d48ee3808734a47308b491bc22703fa108a91ac9d50e4148ce0638026a4631e243ce864ea45f123c278522d8916136a915c59109b548a631490b4a44f07040bf52258c8e0a52911c7630f6948861ed8412a43f02e407e521d80a218ec13d44d989161362906c5bd2419486e8cb919b0342114a90cc04f08a5485e24784f2a42b10fc24344ab895616ca909c1b52381484622e847ea36f06048ce518ba29e462a8c8c5cf232d462e0538041008a15728b5c041008a15628a7c1c9227b01842bd512f8892465a88cc1810ab9070e0e18026a1ff18b489750fb8b761c82522c5d7148917762ee9190a1b7179486d4e058df6476256dc5b722d5275e28d8ada86930d244eb47e18bc246da3efc5d721f5097631a825c8fbb17948c5475f849e1d7a3eac62322791f46127914e89a7093c26947cf853e38121b5c24906d51f1e127911885a7093416947c3848643fa10ac5dd042917be2eb85ee86df09241b7436d84920db21b8c24906e10b2e12382ca887310ac21c443b885610ea21ec42b0879096e121825a84c3090c13044db8bb2136a2a9c5410aa517b62eb85ec8423177410842178bba085a39bc5db0e6d1cee2ed873a89c3176427044df8bb2137a26cc5d909b113762ec84dc84bf090c12f4259848609623aec7dd0eb91d9e3f087668f6f1f843ea47a18fc21e823c0c7e10f011ec63f087c68f3b1e743e147a98f3a1ea23d7c7b10f5d1dbe3d8876e8ef71f443bd46078fbe181a3acc7df0eb11ece3ef87ce8c0f1ecc30347b58f6e181a3b3c7b50c0d00263b380088ebb1d74004520f8c860a0e1228282a41b16142f4c5d70bd1155e2e785568e73176c39c4b258bbe2c928b0c5e522c146561289194a2c717948b14877807621da71cc24f1c711e8e12687a28f17093c3c550f1849e43c2905c64721c1437e12790de8d8b093c362427b849609ea13cc24b04f1113e217844e88ab10bc22a46e38a8e1b8a0bfc54902fd09d6125827484ef092c13b4273849609ca149c24d05250a56126829485a3093c16845f58bbe17d2148c24d05210a3e126828e851b093414645598a86156224cc43309311146217845088a710bc22944f38bc213ca234c43108d10b6612782d8a413093c16942d7849e0b5a16ac24f05a913d62f084f489e3178427844f78bc213da27cc5e109f11d0e2f187429c0709bc7014e2b88ae38aa1c2c25107090e1e1288386870709441c1437f84a20dfa1c0c251070108b62f2822c844f) (ReplayFast.packedGroup 6 0x1b24946548b837a5152a44c09f2591521e17e943ca90b106c94654838c6e113a973c5c525cd52062e29184a8ff19cc24c50d589fe4352a3ec71b0b6551ee16183dea8f30ee42bd547788ba146424050ed886243b2a3ac7730ed951ce33b9222a8e30d0c5ab546f804e070c1428089022201b6232806ca8db027424244f9852a118c32384f89c8f187430c84331c8d51ae05a946980b604624e4c9c900f22462a33c0511f810f8e123824907c55196026943ea8c702d408c5461a32a36b2a2fc60b0c1a1c72a2ecdad1661516e232857aa8b30a3414780690fb5515e06282d8a8ab118487354538496093c18c545182f20e641c1544f8c7209e234cc6690d31513633482d8a897016c050544985ee50f2a23c7050e0230baa22c60d0c2e1a62a21c6ab0e7151062308484a87f18e413d543d817203e2a1dc675063d50e687c8486a86f148427a543588ca13e2a19c5e108ba439aa18c6870c3d50be44e88a1004d49ee241927b090d50b631b92d8a857178c38b90f3080125d62838974858b0b141ef54298b260852a13d16b03cd50960fb91d2a84714648b7542186920d344e2541fa4ae084aa0ed4171f61506e1c283c2a8333e3c2f9906ea82f17cc850541581ce03b401352078332481a29ac4650a69216e1ba817f837205fa41fd06d20ee153479c483d80b600fc052482d8a8216fc2ca4085907a20fc0134083905a20ac013400181060004042485990b2216c013486b90d621b401353038a624c0aa09c51f0be950462d78226a5a316fc968537f85de4dfa8b8c5c722e14b0e0da92c2a81f1bb487d52df85ba4b7a951c41b2545459e2de9166a81b178ca0051fb856a47ea9b5c49726d54cfe05c933ea677010c99d540b817e0b4293bc1c724ed276620c89d893af178c4eb425d84860972a04c6170c261b043708742a807063ca01531589ee13d42329314a80f07f42f287110ba616caa02c1fd044d500e2db9166a8031514218857aa7ff048c0b64e278b96465a6fec4330c3210c430a851f1c4d276e6fe89db05460aa47ec4fd78a4e409a723c71d0b65389e35f84f09c230aec13b4dfd9c8e410414d90188f9f37f471387cf1fae0a9470853fd8e6a4fee2b88212a7f314ac0d643f387e616ca9fbd35b0635234627d93f5035a230646884fd0a0e2302468c8d10a0222fa0d6c42f086606b2813c42f0862026c2404e279bfa389c7f8829b204d4fd6217843108fd4fce2a284311e3b06fc2bd4f159e3a0e3478a472593aa1c92908c51b24214f866bd93e11ac9374602586371ba14fc625b9114a7df002c0068122a7db04243558ce2a78b4f1465a53eb84a2093c20152cf81724b3a9f4cd6505ca369a9f3c15506b145568aa8370a3f705548fd4c9d80be028264acc9519394f9630882d4a7c716942d185e30bca4e541ff53e185ba34d29efc01101f94f766d38d7b05d634d29a6c04926994f6e2be85eaa7b3056411e53d781720b429eac04904ed4f4e0a9823ca7a3017c0b453cf829a047a9e6c6df06e14f2633483e724114ee665a93c91a694e3e9c793b89b0700d46c1538f8bbe17949c753cb802a0b529e4c2e91af54f1e0218276a78b34d41778da6a787026411d53c180fe4efe3b78786a77b184434e53bb8daa0d6a9dcc5e30bca0f242148d189a83178c2ef86d90ead32a62528b78992b325465482a51a8132561538c949b071dd41304c9d9a5e32741548d82a76f1b7c0b9836e992b0aac64a53b58c8e0a3a9d9c06505194ec632d867ea75f017c14853ad80be0a329d5c05700fd4ea6093805700f91bc631986df0de11dd63ba80daa74f182c16c53a5856a4e8e02f93a18c8e0a429cfc05905054e762398650a737049408f53998c8219429cbc12501ed4e561dd84288d131a2430f53938bc2178c9c5c66f27154e4605f86c4a71f0f5411d45898bda17bc2c4856109b54e36092823ca55f15f4957538b8c8e1b1a9bdc49f26f54e2632387a2a70f00d412c53858bc217941d6c0bf00ca048a1d5c3ad0ae20eaa3adc03708721d6c06e5383805e42d29c0c06b00ca13ca9bfc62f26fa440e881867ea35b1904314930126f91b2e33186470d9646b29bec035216917de2fb85fd0cfd4dee016846f10ee4de603f93778f521dc29bac23716492356355873691a723544698026a66300fc09f9330a6e7198c34c53718ba2465a9b7c6b508c613c29b6c5cf091e1454345844909914dae08a90d6a4c7174c93153698b0614042f4536782ee02f401353658b0617ba9b1c52106aa1b6a9b0c06526514d7e048819d03cd4d7674a8feb05de41ca9add20905b202e419153598cd218e417f869ca67f0bf4704c04901f937f670482a705420aac6fe4e09a67e0aa414e8e08a67f4cfc6ff5357a0023aa41749070a6ab37dc7b8829b1eb94d4e02080a69f4b3d4c7b4829d1f494d1e9a993471d1a0b9473d534785ce4d1a9a9ceab20060b8c82b5351801a00740d2534f853a0a847f5534d8c7209da9a5c29d05423fb29a4cfff1d4e0ba4837534785de3f729a2c04904e54d0e3379208a6830b94794533f85463f3a99ec27d1ed94cee15d8272a673044c36052838c7209d2106c64725050816102858d04194cde0c0915ea34b16e48d25335822e0454013533380964cc605a80f6a65f093412582c0a65b01340288558a657185430c86c0a6530a5432387428763))) (q (q (ReplayFast.packedGroup 6 0x4d2c812558185ce3f6aa61c609298552de31994b6aa0315ec32b9500a5c31b641ae52df82b2050c1134fdd9fba4b8496f90469fbb3fac80182e11fb955fe0fd8226a87314c4a1c87ce8413170c1045577846246f29e7c5a723f14e7e11093cea15f00b431284710a9a10ec80ad4ef0ca5076e0ed857aa01f078c8074783805e4e7c3c190b4a01f010415f814928952626ab99458930f18bc177937c930b261480a862d201d261631a862f215d1cee0dd82332809136626c856d0e75260e02081aa92c31c1416243dd8e0a0f7248cc9190e9e261248cc9872aee260ca83891913120f3c4b0557d8ac617aa4c4c9872afa2c8c4c4557d8e9226120e4c1c90c3d55ee28994fe93930f144e455798df65382abbc7551309495e13e83aa948b2914594856324ad17be2c285eea2ab03ac079802693931d0c9c483c28bf317e4300915504c125ce3a086c2929727244a5807b00ea25ca4e4c9c9140955d624f846f08713d8e16d869c8ec315343b08e429a33135c2874d1787160e3c7b147959a32345c2bd45fb8f1e44043ca85faaae70efc720530f837e481291bc6930999420e895829300d215ea3e1c3910f85401e91b84289ff33fe47cd930f1d993fe67fc832f066e3d9a7fccebf065a3aea7a4c2e50f853cfe00a800d01493cc679f8f31200e0e3c7fc4f3fa1063cfc1c68f48a1070e441c5908286df1b7c1b755718c660e4401c825eaadf071c3a185b1045d470e2c391c2890343b4013808d0901556608985212ab153ee02d9306a5a307e411352458a3e4b4210ac109042906f60de8231021e089a3b2c09b0b9e10fc8af852700a612040cc90ed01d249120c8c1730a9a1b7c0c887650de910f60c894fb087955b61da837ea4f749ec29e556b802e007408e556982ee080aab3c4a526fd55962db85b90b7a2a9aab1c5c70b92316aab0cc9528b1557e313847100024ddc21c555da89e0c7c139555b8a92150c0d55427833a509aaacc1bb22fa089c0b781f9010d555e02b802b024e01faaaac6230c864e72aa9c2bf2aa30794050552f8c6a1e043d0952f04bd4d8605f82d8a6bb1414a094b43a6ba2d0a994d32926c20714117554f8ce20b5aaa6c70103d64ff2aa5d1f32a930604593554789e213d42328118aa8b2db400a8290aa870a9c9be554180be0ac4053535daa824d741748eaaaa830bbc1758e949687400c5a1935caa7f1f6c94a553d8df60ecaa9dc671241154e62dc850b0bd954de2ec85b92511137624584ff020e1372a99c1770345496611981bb246e54ca26fc4df09ba15b492c52d182264b4411a859b0b3e13cca9ac579044d085e10b82150ade16442705533837608cc116553187765492a97c18d087554b60158623094a54ae2388438aa530fc436243c187820832a93c2ff287d5496157828caa471bb48b255218cd238e2a2bd133239147760fb91dd0bdd40f610b82150aca40f2a09c5bb0bd94b4611a9412a27f15fc968483d827e20f2339c67328ad44de1e083f1226e44fc16c47258b921c928c0c5bb23014c5e0e09316a2ef0fec8bb50ff848e43faa63d4c70995547e0fb870927f91aee2f186baa853191c8ae5189a8524622a8ec0bf294950a60819428a4571414915456b842a085c2c9856aaa3714349b255198d26149426755178e6e1ce42c993fa948b291496b856aa31315ac8c44b4385da39ea4a5c94b00ee2d0a224c44904f53bae38087229ca339440998eeaaa2b15242a38382aa27161496355118d56543e3808736aa1b195c35f5435891e50d2a85d3050f6b16348c746e98dca1ba43da522b820a085c10a856f245554260d98216aa0f1614a4a54a18bc2123c28a94a1245d54161a38964a90f0124a434a038a86457c2d9848f1405540e34984cf099a1244a2b8321063e0d4c87c52b18a8a4ac2a80c6450d8153fe24784f4a9fb1a5c39854fb8ef61e92a7cc50517f553de29286daa9eb1454a3e8431245d4ace24792b2a8fb150c2f0848f0a2a4dbca3e51c98bc24722a79c44b0ab153c6328843929df1e843de4511891e144494546bb891e1aec8dc547da6da51f28dcc61f0e3646e281ec58d0bd1404e23187e09c7f38fc809829b207953b6231857aa9d7004401181a2a9d342e407e549f813a0d44a4f54e7891e4beaa72c6372215538e1728f7ca9c3275439a54df809a06aaa6ec2ef1f31536e31d8454a5d7048c363810925d5216e0cb885a80a7067402954d995be466aa6bc251049a0f0aa6ac5d10a861c441f69143232d534e1e2820ca6070d5c9814fb78e823edaa68ca7f031a2b021fdc251049e0feaa4fc527293d533e34983550645533620d928d0786482c20254cba40e009a8ecc1b723b1532631b9196a98f18dc34d54c58a2e485aa61c6110d35452e033914aa983118409154bf8daa0482a5ec05b004d52ee2938484a97314ac0b854b7805e097a42dc1ff10b552d61a38990a96712e494354b18b8e036410554af86862952a56c52b099911262248558a95714ac0b654218c5209821a4c3492842253a2fdc3710bf60982a54c0d10415529e04e8170a94b019408c530d878a0a42029c44722d64c349968052a9470d0c52954a18ae616caa4fc0f102e152762e685130be9526e297869ea93343e418e54978892389aa4ac5bb0bd51396272857aa92712743915491a25215ea8e9c1eb23a5523e27e922ca91b) (ReplayFast.packedGroup 6 0x3e2c2a6855d12311e9654580d516722b7c3d2896496732ce472f82dd1cb52ce617482df1e9d2b7e7328aa785be3df23d2ce5f0c720b6c88e8663065239c2397c96507370b6c56f40d59516259416d8f791cc20b8c7c78f510c722a9c39786a10cc63e6c7ce80d5222a44140288fc108d60a5ca1f854b1f2e0e241cd86250c823e3432886df0f7a1edc37940d585b63e3c1718f510c721df478d80330e5e1a847ce86171f26153459c891901a2035443b87a50ef62e8413d92831772003c1c78f8d17c70f341c14ba187120e6c0c981731f192ce61718f511f1e0b6c31c877d0ab92bcea778654954f39841718f511f1e0b6c31c877d1e362a9c56fc39f287d2a9e7ce932d00a23e4c2a6891901a203545534a8b85b603ea4f9c46b0145259616d889f01f6226a44fc89f05da0b9c7bc489f9f0e0b7c7cc489b9cc239bc1708e5e8f7308d48b945698ad247422b7c065023901ce03987b88a9f49dc2d8926a8a3f090411e81bb2499144e91e857a89b747842a8448d8d560846384873683a300240e895aa8013144c4f98c0f0422300c2c08009292a3022004cc0f0e963044380851313e62a2c00485dd15e6491446a8bfa84230844607800909b608d4579848d2a9a2a2a26dc211181e002434f874b0a3e3044a888bfa88b752c42c992e68423144c4f98c092a0e303a103c3f7249d00260e88009181107465458513236227ca0d8c43f08fd04560c48205026a073a004c00915161d443a58c0f22fe3042038d2ff0ca90026545851313e6045410389650a2627cc0d8807717d204540048af300e22fc411c91f480e32a2c0f5851313e6034c0e880711805074622d8a8a83630454545800915e625940d88c0303a22fc4108845b9c4e2c9c21a818124bd084654581150a2627cc103d20d181107460048af30362300c28989f30366155c5f48587236e07420d8ca8b0a2627cc0d98206822b2a2c0048af30a2627cc0d98965022a06c46018207831616040e841b192ca002427d851321ca30242e582390be9045654581eb0a2627cc0d9812f042101c62e1818b040d00264b2851313e62b7c60181b1022a01cc03b807500e204d459c8009181e1bb41e98ba0801356ac28989f30b022a2c0c5889f1136142c2e182070a9e07b40f78631001104560d884fb0a2627cc56f8c030b022a2c2e18965022a303c22d85eb181112363a58c1088b71d2c6088a8b0a2627cc2c0818b0b8608142a78eeb0192034c21a8675099a2fc208ac51313e62b7c6018a8b0316170c08a919317c504560d88a8b0a2627cc56f8c030316116c4b287511812090428594f917e2045408b848f280e15246738c91008250ba0d8cadf03622a2c601851313e6062c28981cf13e506c656f8c032486259428989f300ee2fa4038807300de47c46048adf18061604545818b0b86116c080889f113615bc0d8854f086a18c4a3b8bfb09b6122c2468008a487144c4f991c1151547c656f92af18052b7e545851313e6259456f8c09241a4396286850b2b392b7e5938181151608144b28b271516034c5f8855717d206044b2851313e6227603b81ce88eb140c921445b95be47c422d8be315162c9c0c091f32b41116e59381811c4e10d4545851313e6259444e88a103fa08140698bf10aae43945f48bfb0b0e01dc281845b08e943962e58543292e55ec8e490e50c8a1c6a86ac5c701a643528f8cadf12ca300c8f885cd17e22a2c28989f3031654128f8cadf1806144c4f98a8b23e22ddc5f151f192ca2a2c28989f3031647c45f8950581a608128f8c1fd0e9617948f88bfb2af6439432285732a1947c63a58c110ea2544460750cf8ba216ca56fcc0912ca433c5458513241a27ca289d59b15be144c3ab518183d64602289c51315be303cacd8c11151608ccaa68af28a2747c42898c02a3e3566c6088adf181e1c0454583d523e22e82289d59b18222b7c6078a8b0d3e13ecaa58be32a9a2bcc289873b12ca566cad48c108a27049434f85cb2b36304456f8c0f0e022a2c39d81012a0a566406988d517e2144c5fd4adfab562a2c56f89650b7a42f460187df2a7256765f4855717e12b7e54583d517421d446048adf04622bcca018c0322cf1a8c0c0916695bf2a2c3a88c092b3630442de8adf148a2bca56fca8b0ea230242de95af17c607c456f959cab5f06ecacd8c1103fa56948b181130d862fec3558fb308161cac1f38b731f923e2419f82e71f364b7c73855ad83fa06ec1188228ab571d4460455a98202044c5fd95a78d56137aad2c1bb04625012ad1c5e70ead433e867850d17d156863a88c0eab3f07ac10550cf8a1653e48678bf0ab3b479c5f4858323be2a2a34bc40b0d2e174c865559bab3a1d2c604959b03762274a4a9413217a160c6018be90a8647e45fd94f909fa567c4b2559bab361d2c604559f8eca2fc2acec745181d566e5798d7d1515566609e84fb0be9565e3368498ab2b108c7d4559389724ccaa95c4e90d854176313952a9fab07f438b841d08013c2682a903506623be2783cf071faa0a8c71f4f0784a60aa471f4ddf9bbe3c22781cf0f1e0e11c46f14ddf9bbe11c47814e1ba0ba11c470d55918b9e10fc264513f831644faac7c5390aae14eaac6c4930239562e128824f080956262a38384ab0f06ec113558581820472ac1ce61024e37b23adc4710eb53c762f18f1ca697)) (q (ReplayFast.packedGroup 6 0x3d747cb839f057242dc73640b3848e02cc02b875881f315343168173032219ec21e40d5852609d417382e100fa0b6c06a847108da03e41cf85ff216e09cc0218dc68bff0ae415e8dec81f33d4472d8de70e5e05540ae8df481ab0a4c13a82e705c201f406a80f91ea2398485b8389074a3e742ff8f1a81f30354149827501f20b9c17082db0de20d641ad877d1cba190c1988e490292371c01882a30ec11df6733877d1c920cd473886470da24f44148477d87764eca378c39f216d03e606a827505ce01f416d8e5b01f23d3421d8eb9066a1bc2396c3bb27691bc67b093b507763d5a21dc14306b103e613a82e705c201f432180f90876379c15183310ec110ee03e827505ce396c0aa82e71cb600fc16d86f081f301f413a82e71cb60b6c01480310e59035613a82e700fa0b6c06a8029006203e444f843b1cb61cb66f381550de34a3c1988eb8887703e444f82e705c20aec198877c81f30b9c1708f511bda0ac444d83311ecd035613a82e100fa035432180f9057201f406a86430e5903e67a882af1ecd035614b82930c5a09d417382e100fa0b6c06a80f91ea2398444d80490efa3e7485786531e361ef41d2843a81f303543cf82970c5a09d417382db165a0ab472e8ebb0ca6012405a81430f7a03e43d086f0965b01f43cf872d85663d3206ac2970c5a09d4173807d05b60cc439687bd0f821e843b784390936035444f805700fe049459682ad01f6396a596c0fb1cb9035614b827505c201f47a88f6701aa0ac409293ab1bd91cb614b872c913f227c6f482ad1bcd227e15a82bb1e99226e16d8f511cc23afc0218c108f3f0a5c316827505ce0b8403e82db06621d843be86510f7a1e8421c849b093e1e7c06a8e6102ae3e523cfc2bb1cb63ae401f815524e11df616d8de71bda371c6eb80491f811d8631680590e5a1ef43e087a10ede55d409e807e8e5b18b432942938c5a09d4170807d0cea0b6c7aa87a51f1e0124149829705760ab46f88faf1ed600c4238864306623b0405a814301f2126c80a905c852719d403e8f550f4a012413a82e11f1e0b6c1398faf0e5a3c7c7da838905b60a4c2ffc03b0c5a2ec43b087a70bfe1f04326472d85b60124224c3a304e50a4e23584710e5a37c213acf7d0efa3e04316844900fa3d3c33a82db073e09d415e82b91bd6227c7c28c0f11362fec68342759f160e7c316846b04e642dc13a800b001e01340218e5f0c12183478c8deb094a3e142a68bb10f3e44e43c98ebd1f162cb41518f6505260ea41db93b71ef52cb65968557165d2fee3de8f19009210ea5d8c03b1c851df603e8f4f00a20b6c31d877d04f5112603e8f4f08920ae45d8443b8f4210ea5d8cf8500fa3d3c16d8bb1009a09cc1d28f7c97632fec6f5807d1e9e0b6c8828f8108e219d478c8e110f4a397c252952d0f3e44e4604800f073e09d47c5860d0a9a2ec475ec38f1ef60e0c1d483b71eca0a0e02c864305460a0a5d8cbb31762173c9964e11809209cc3bec39f1ef9112603e8f4f0cea0b6c44f889b00923df460482db00fa3d3c33a889f113601247be8f8b0c562fec6f5829708921df41d2863b1f0a3e042388af3087700c4238843b20ba152c24d81ab003a455a224c2db00fa3d3c33a889f113601247be8bfb1bd63c646078f81222a536c261839f0891303e03e8f4f1f1618ac60787a70f82341e14b82af1eca3e1432184710ca1303e0168f8b0c56390c2388f8497f701f47a7867505b6010c5fd889f1ef2226c7be8c0f05623d941958ebd182304fc9474c0f85b6010c604c39f04e52fee03e8f4f05b6010c33a933b05761cb41cf87a48e5b0554396407d85b60bac17282ef1ef2397c03e8deb02aa1cbe15f835883bb01740ee80a08e5b3cfc07a46f1893610e203ec67504a601f4607802f05ca0bbc72f82eb1ef218bc5fd82a908e21bc4396849b0e5d1cb623882a9005e18bc57984388de304940a1815d1d7a3e0c02b93792ae901f616d867517420b948a9807d181238441c895710efe1e143c98b650e5a0e547bd8fcb07b6104c38f86f08e5b55c43bf879307220b941778e5f0096341c33a8c1117420b6c20b840f07b61c447e58f7b07da1cb47074fcb82e64f3203ec2db0cea2e8460882e505de397c8a9807d039a341c02583a1082e103c0d3953323521c442aa914280fb0b941778e5f009600bc1758f790c5e19d416d911d1e32439485c825f0f0e1dbc7e5807ca1732e840258d0718220b6c1c48e11071a3dec0bc8417081e06ac2e887112172535407e511d85ca0bbc72f82eb1ef218bc88e83911f154476025802f05b6447412f515385523e1288ec7870ede3f2c03e90e5824a012c07d928f09723af40978f829f97015c75e8fc1816a454a607cc0f1eb13efe3b8879d0ca11e963d28e649c233e2c1728fca982334141728d20981f3efc1728f8098134d0478c4bfb9f0a0b947e24ba1a9c63ec2397cb390e5e0b6c5d08bfa98071ef43e0952f0ede02025d0c2e505b62e8407d8e64974303ec5d08e6e97f703ec72f4bf1808638425f4c04525312ce639782db16722fa45f882e705c62e847af4bf196722fa439782db1e9e0bbc5d08f8697d33df41718f5497431caca5f4b398e5e0b6c15c835895bf190c80a47a59f620b9c7be472f85b6259454580d515be2ce431c872f0efa014402187a505be3c647c08deb0266) (ReplayFast.packedGroup 6 0x4fe4434482d90121d244168868918f10bc8c8482d8e92179c2b4880d0bda16dc2808b75118e3f5c40c4809901a20b485785e70ad2202440ec5b726d217a441985851fae1fe2404c4330a8a501c8b9881d101254444544809a36210cc2a29407103a179c2b488091fae2c8c2df8891a6ca233a40ec5e70ad2214c8d8881d1fae4da4465482d8462179c2b484330a8a501c406882d111f46c4404482d90a616dca0948238042006c08e91cc904313fc948480f8a0a1fba401c7052a6d1fee29580f1246d1df620f956e8c3b3e0c44c45bf8a02233c44189108b6f14044198883109d15a624588470b92170c431448b8b7623820d6c235164904160d6810504071d440fbc755121506b608288030b6e20340d683db004a008410187550e3e177c1ed854511b217343fd41ad8e0a07dc2ec848b105a06b20d7c74b101506b638f85df07b6186430e874b0eaa1c7447885cb0ef9041640185b7035e203408281ad084b24243a488fa835b1c2424581f70bb206b443185c50ad106b6384848b03ee17642df8568820b06bc46b81af11f6200c2db81af108e208c40b83db101a008400d81ad047a046c3f681051d86330c9f98749084906b621784330a5606b448085c924fa22649f9859709960324acf4803835e208c78e880290171d544884803902e1d5440c47fb8e96391a2dbc1af10ca1d5443441af901a200c3fd880b035e21b43a78868835f203440187fb101616dc407940d035e45b22dbc80d10061fec40591dd255222442db888e901f42f4435480b8b76202c0fb8b28901716ec9b485ed26ba217427d90270fcd1fee411880d0ff616ec404d369101217b23fdc82310061fec40e88d123ba1d144104803904620344018fd310161d1440e480b9fa6202c8ef87f89013202427d93f490171fe42be880f0b0620242af870503e254dc2ab880a9007208c78e88211f062c8440148e18b7a16dc47148d190322246406850109f623449fa88ca911f10bc47893711215208e4478823101915a62b48594910714c49fa4823a31a208c24688569047208c4418b7710d61c247e091b310c521ae21788f526e2244a431c42f11c9208e441842f00260094010801b104621ac9b88b7710c5220e713888311d6208a441c7050bca3f047c08883085e172485c88e12232224285ccb232a0e24227e0c83b1f0623d48ba88909c4f1c1400980250042006c5bb882310ae3e0c8ba808291d710bc5bb91f32232218a472c90126e223aa471c42f00260094010801b010a4dc4429488f911e2ddc3a58883111e2ddc3a28852911f223c3a488f0911f10bc2ae874b030210bc9b891970b6a223c48091b110a5238600980250042006c8c98082911f541c8c988469107541c423483b885e389a406c80d10761d2c472483b901a20ec85c48618e223f0241dc83b164655344478f8310c1203647188e51106203447091b31075238e47188e0a15f46843a4932a91c7220c40687452a0e238a441c83b1106223c85790c310c142e63a888e29107220c47085df27e542be44188e120bb177c46f4fd383765032441c88310c23c762f288df83765002441c883111e430c41d4883907610bc2a284311e3a4fcc7c188e5271e218444191812806238c9b888de9f8317940fe92b097432e847aa4f838bca3e060e394009ef316a42d1857a978f14045e34f1b8d1a50c275ec04d074a09ca736c62508e22ec2734c22128d1399e0948dc6972f52542b1923a972b50241c1479f8f3e4cf25c8c043014d2e363a7887a971321ec3a78a66970f06d48e14b858312073a5c0c485090e110c8764b7fa29e2dce8b580a094d31d4443d452fa39a07f4a4287170a5d27862d784c890f721ec5bf89e0913f111c2ae487b96e62e4443d889e92b31beca21487b94d22dcc5c885bd16e62e4443d90bd0bd617b45c685831702026c3b28b8709fa2e549648b88913f29a44ac85bd217a2e545c6951b2a7217b45c08b870a0a10fc44f419f833e46725bfcb73172246c45344b738eaa2e52297d0f7249245a4202434996fe2dcc5c5875523ea14bc07d8957170a034c1eb83488a5f04942974ad98e9629aa297c52f0eaa255a297d1f50a5e2b643aa83d706b52dce5b98b7f8eaa2dfa5b9cb7317171d54533434986c20d247304b738eaa277c3a88b9523ea399ca4d874b17162e5c2c08e0716462da41e48b729ccf1d445ca8b8501f6255c0698e650e96105c5cb83c900132c8c0044e5f8df64c2a721c221023d3846863953e9c1f152497a47ab8f561012683c6ab09c130462e990c88aa317042a84c0f836a3812604c04124cd15fe018905c8aa315fc2a84bfb8a4e133a597d0231dd20cc48234b2d854e3f4a44fd2111711226e2e7947c8f4307642bd479f851e4ecc1468615001643623bec021004a080c95847618a364a2a397c4a326fd137635584dc8323015c238819100fd1bc61f28395070102f611180bd0bff551c08f443d89e61b1a13ac04b1c1d06463b8879d0ca903560ae843c80fb035413a82e705c201f416d81911eaa3eac7c782b9220906460c885ff1cd2434488245ff873e4a9485b863b21a506467a881911cb510f625c80fa832310f40c88eb90bfe3d3419991511ec117fe159843a832304040c8443d82863ae40c8c1911d720cc47a6829385661b3c1ad4191866a3d8206ac27505ce0b8403e829301aa)))) (q (q (q (ReplayFast.packedGroup 6 0x3d142fe867d87120e444888cec8bfb3a443198d6304be1dfc3c2879316ca17f438f8417072a0e846b08f2b19d917f62a18dd11ad217f41ca83a11ac233b436f854d0de917f62a18dd11ad22444676854d0e562f3212dcd5f1e8a27141e5825b1ad90f2e2a18389071a0e446b08ced2a2a0f2c0d3425b8c66357c7a2825b0f121e743e6878516ca27146b18f1d10f61cac6b782530a861f5433e86831ae217f4300849b0ca21bd423584371ad21144943844f2482002c65886090582128c6b586cd16d23d961e282949e8b0a9c6b64f1d8e3e3c72795d221111d3c766b18d6d054e27141e984169d23150c01e80351ad237446584e7f8cc61b02734c15121d5391e6b58e2782ca34126fec6510db236e62398d6a9a871db43c094b71ae52ec632086290c9d2ca6235847108e635a4a598d6a9407015c096807e922719049184911808e556a485c741200d0e762a3854907ca0e741c2450f805200bc01c8c9919da143c68248fb807e15142a480b52979143e2a1854903be06921fec43907fa143a3d6c12f0f5923d62e784ce8f5b127c3d648f3a0e63a54173904691e323c417482ed05be3f92478c8f11cfe0b7474848f185c20bac73a48eb85d20bb46a143f5a22a465a11cc641005e0aa42399301216902f611080bd029a08e411e875508520f2c1af40bd829a088411e85f30be24e7c1fa80bc91cb1b6429e48e1894a36da05ec14d0e8202f49cf873f09da1d040a682210be613c41fac5a707e9237e2518db891b302d4a5248d78a1a30d2468c09f22dd13b62f0857309da16ca1fac3f5092e04621fac06300ce0fd2467c6bf22ba45321fac5e10af502069df808087e70fd41f948cb805604d403f47ad915611bc20a87ad1a3123061a3898a8fcb3e547c98f971ea23984250846d0fc922fe0fe92a08adf02d40a284e90add22f6018955e8fcb00f43f248b980564ea245bc5c91dd522c605f8e68915718b4aba48a582be554a450c2e92a852066173881891230bfc896488f871e3f2a378c3b50de121be0a2959290db04fca3546318c622ec2432c0432a81218e2de956290c337f4082485f862a4d3242ec0c528fd21662e7912e8d771e8c3088e388d731ae435d483b8b9e280a065c42b019520c62e794f490471c5ca664821840250aa40cc65d21fd205e07894ce901f027498f43a5874a01340d1480d83ca0b02405c069218d1fbe30882948fd706ec9af91ee8fd300fc94747198e3249fa3f3c03f0172055c07a47e58c6a489c12e4449809a112235ec04b098a121494c4619806a128c09580de8c2b1d04a9545c185d60bb472d45bf8b9e53ca114c5e50b6615d411445b789fa25fa28fc55d0ba9109604b81e6842f085c7ba83291ec9085e19683251f1108568f48c070e920742101c6930a561b6a0fbc5d110c106be28f92fc820b07dc0d7810483ef041410195111019046e2e09522820b046c21281f70e66046c0828865101a1864010861500364baa0fbc11b108e04144328733101a18640108615003608ec0fb889927e6048c36393ec83ef046c08290c310c9041608d8105101a10cc2a285e5042a07dc45887ed042e205c7e993f3121222645918901280e137446b4217823608540fb8105116207342db82411132085c59190af121115a603e8f98842f211c0e687ed002610cc2a280250042218c480854b0316501c0d288d701ee4bb20fbc1af1f061d440fb80098ea21d540044215901a186430a82150e6615a410b87550d7a3e0c3aa86ab11421d54009802520ba20ec0d28819109e1d44795818b164623ca10bc569020a046c10a85e5116245cc44c8847042e237c40b45698236085411a8231102e211c7c18899042f06d48e08b2310c5085608d8105042a42bc3a588b0842b046c4058908823720342b4811b042a085c2df87e50e9213f444188908fcb1f9485789108fcb041445e8749116d16fe2b4811b042e203426cd44309fa16e42b185e8842f085c460888311b1085e46c888326ca22fa10ac569042a236440684fd0b7217b210ac11b0ad2203444188c1042a4d944418749042e233a10ac88326ca217208dc569101a08542df811b0fca13644368749042e244a26cc4d924561d2443744d9842e1c04282885f0d5613623f2c74f0237179c29c801b0042046c40682150bce21a446c823d104116fe2df8569085e4dc4ab282150fca20322dfc7e90b7e1f9c40689131046256445247e98fce1d243a2890a8b7f1f9c08288b90e9e16fa3f3c80d26ba08523f2c5050bd9085610a87ee842f04243558216842b20343f487e70fca07ac10a47e9820a1fac40687490fea179c2db89590fd116de2f2917327e609022b4c5690b6e10bc40787f126e242f448c480f8b6e20342dd95110fea17b43a4880e8ad3203428285e70ad217b2416c8cf0a4a4fd2403c5bd0fbd16fe08288b68b6f16dc08285bf100e203400980251062231c0d288af031622dc21788830ff64fe429588ab082614047a245bf8b6e179c082880d1fae22ac2c185010ad217a22dbc5bf079e20342f38569111e179c2b4880d0b6e17b240ec5e7079e08ea2dfc5e7101a15a42df881c9013179c2b493db11c516fe404882d0b7e232c8e288a527f22162465c1eb217622a242cd1c503a116fe2f38569105a2034a8885bf0bd92026416880900260094010801b10de216437d91c710da) (ReplayFast.packedGroup 6 0x519a12dc5430a92537a07cc0051a56096c07c429388d6444a07cc0051a5635cc07c82b9000a112469540f99ada33b40028d2b057244146b4854d0526326401685430ae615d4238848316f60f2c0e681e706c232c4024885f04e635bc1c4839701f235821b0c54316f6169c2cc80c9087630cc26584d102ca1b5c1b0443b81b22a6a1e5c5730526120c64c8d6908e2169c2a18599129634140ac8165196235ac26584a118650a4e0028d2b05264cec1cf8d6285270014695825b860a358a002c005087633b2121c2b7193900160028d72832b17cc979400584b600140ca81471a090656002824305b600e46b68629072209843c387a704b606541498d690c6211b46b581611a090a4e12d82430b56169c2a28549008a143c6a4824d00be50549194195800a0a4c12d400584860b6c01c8d6d0c520e44130825b000a35a40ca8d490a1e0afc1e5450f9ada096c02287890f3a090c12985431abe0cac665850f08aa11ac0c9450f8c1e18dc47d831c87970f2c6658337065635c48a48d5e8797096c02283ca832b096c02282b700be17f405041938c520a748a0400584860b6c01c8d6d0c520e4413087870f4e1e143bd877f2272096c12985470a8615242a688770c6224642358195052e0afc15b8d5f1a920cac665850f24d200fc65880d3032600140b9920f1ac20ea41c183950631143e12d82b7057e094c4068d04832b126c2a1891901523cfc0e6819501a64bc4658443b8876096a1e5c5fd28950a4e0af8d0484bf11ac054425b84be357c64c802f1ada18a415482930f0e1e243b7879d04b60f2c1ce8077196222e4665864f0c7e190c3298d48879735b464c802f05520a4c3c4879d0c520f2c6b5850f273235c21e5c25b193200bc15482930f121e74314825f1abe090c09a812f1962332c1878d6f2aaa0f2a329c2b30f45143e12f8d5f0da235b412d8125193200bc15482930f121e74314835f0566194a12dcc99005e0aa414987890f3a1e1c3b787770c52097c6af825b04860b6c2878d6b0cf235c433e807f00ae01646658d4905664e2233ec6d1193211ac1ce8cb10cfa126c06f80af1996054495c467d88d6389c29e4679993200bc31482a912260a4a287c47300fe015c02c8ccb0797352415987a30c7e194212fcc990796326419d850f04be35b2287cc99005e0a9414987870ede0cec5018ccb0cf232c4099807f00b235242878d6c8cf332646b682a5005e0a4c3c3876f1406332c3c4879d0c524e646b8856f0ca745046a4450f84860b6c1298cb1063a1b2c8d68d7084bf090c129839d0a1e0c7212dc25b1932357c12f83cb805e0a9414987890f3a35ac6b682a508e6195212dcc99005e090c1e5825b052e0acc1498d6d1a921e1c3c480590ede1e7412f8d6b08e655544658d6f061e32c2287c54308d611c46b484b729050f2e01786d51ade18bc6b682a905261e243ce86cf0db235c46b586412739096e12d835e8527090c16d90b50c6635ca12dc25b04bf17cc682425b9932169c2b985991ad617d411a814d199613cc12d8d6d25d211cc5a08109159d090e1e5824304b732641548d6c8487143c1e5829704be35cc319825b0486166433e83610daa1d4c36c8d6d0bea0a4c14e81e50ca6352402286788cfb16640af81630be90f2e28783ca88770e846b143cb84b60f2c1ae875504bd0f2e12f825b087632c433e82ef07961b546b7467d824a096c12f8d6d052635cc3198575138a42d415f82b30f0e32646a4876f00b21e0c03f83a908e6359c6b585f302a2242c66583371ae10f2e12d825f087632c41e58d6d05de35bc6b18121164a14a40af814d082e35ac64c8ccb071211cc6a195568797097c12d871f14d2229465883cb087716640ae81590be90f2e12f875306ba096a1cec5431651097e6b9863304b61a0c4c18c99005e0e746b682930796097c3c4879d1bfa096c1ce82b31a9235b44c18c991ae618cc01786830796097c3c3876f00b20d74092807f08e6391a1cec39d0d0627144528cb1130632640178d730c66096c33e825f0f0e1e243b7879d1ada10ec1498ccb00ae261c6fe8360930f04940ae8db900fd260e341839d04b60afc4e288a527ce32c2452c2ef1ade1cac6b14683873a096c2d48599052e1a0c9dd87308d070e743958d6f1ae6169c2a185991ada0a741548d4919320e846768683007e01146588d6909a20bbc3eac54d094a2e0a341c05f0faa096a33cc5450a92093402f80270b56169c8fd80a10292031a1d0c5430a920e844c1439d9ae6096c6b68293073a35bc3418d630cf20a741548d491932017c02287d5914a341233cc6330cf11ba61dd93ac8d070e746b7825b1ada0a4c6b98633048635a401e86530db21a0c6b18679a4621f52329cd69085635bc6b685a70a8615cc2cc8d6b08fe1324236849f186e2de421c8c330cf21e9c374439d84b635b41498d730c663a4436a875702421a0c24d839d1ad2194c6b5846d29e1194e12d82931ae618cc5b287a70f0e1f04ab8865319da11ac238898719312d9643b857f087233b464c846b130f0afc0b181e301510e7612d86d50d063a441498d730c6616a431b869b0cc61d0c32787bd0f02097cab8838d19da358c1ce8d608527190c3208d49052635c23ead571130e33b465886f587422442341c25b052e0d6a2fec1e51a09096e6b98d5f04b60ba41758cb11ade)) (q (ReplayFast.packedGroup 6 0xbb488285fd1949134e12785470a8a19a431c861e85270a4c1cec2ab06d70e7c6d042938cfa0a5c05980050c12010c13b85450a92093c02f8027017e0bec668829701660014304804304ee0bec130832f1b5109ae13080b3000a093c2a2854919f209ac67b82ab191e010c02f8027017e0cbc65f426b99d20a9c67b4261816600141358261052632fc127833b019216ac2d385470a8a15cc2ba832b19d6191c269839d080e0b341918f1b2416233c1d38ce709e64a8ca9493b5045e0f442f9823a852709ac13080b3000a49249c88407052633d2130c26b06da02cc002838904c249249c882db080e17e46a78d33078209643bf879324924e442038d1324924e4420383891b364e441ed83f10442362c1b583a90ca50a4e1f883a684c309ac1b68261052618041958cc48c030b6c1c4829904b21dfc3c9832b19a2101c1ca8ccf19ca05cc1b783a92236334a149c26105b609ac1b680b3000a0cec06482930602101c337839d1a5235746648d59015e04a43e187870eee1dbc06f8619093612946aa8d530c02003416c46018a8611446ab846b08fa0a9c5018c96873b191c36280151eca0a42149c2db0cde093c1c485470a8a34cc6a783230c8e187c6d080f90c6e0e9c6d587871b3a0edc3d38e6d051e0adc650426184d60db40598005073a09842698d4e84c30e241ca84d31aba353469482e90c660a4c13044d38c8e2db4269801526190e76135836d016600141ce83c1853218021cec38907820e541958cc5199e3394174825905271dfc3c9888f07b64d0a135c0b3000a0e5c1cf839d0c06362c6d58cf31b42353c15083c10066093c6d085450a86152405f9249272209ac1ed8027111e015402d87990cfa1e9c3b781331cda01fc1498d9c8c070abc396439d873e0e5c05980050b5616a41ff9391073a19bc12785470a8a191c30f826d26850f061958cd0873b33441958d4e81f3508413086331b8102ce05980f9064a0c9c1ca8d9b1a9e0f04668436d806a00cc67442538c5218946a341958942237a059c0f904a633c40598d8a81b713a43668972816700cc16f80b106da1e1c3bb80b32276038c06d8d0d199e126c09281371b221b340ca40b385be00cc058836d0f0e1ddc2a1857301660e746c8813701be126c2518d9529ca520c0228484873b02cc68682df073e03241c486cd073a180c331863726e6103434e460385860cec18e8327068e333c0a78956873b34c416f849b096e3654317865d22063d22059c2df073e34c401983891b1e18d4130877f0f0e1e9c3b78d990856343401985430a9a21dc06984a1123236440b0814f193e333c15280b3030622e207cc253073a0e5407c436d87120e7c6988d990c660982129c253065233e41b6832519d50db62fc863084a70ca41b682530c0a0f6c193877b0c060c946ae460385be0e249c3877f0f2605cc1b783a9064a180a3bdc2a70532355a302c17306da00d416f83890ef636d431982610efe1e4c1b783a9064e18123bdc17306da00d412982df07121dec3c19387064e1e1c3b7877705be02c4123854307761cb42fc82b7244a3234005805502661d8c03f80df085611ac24d845119a91e0e14b872c8ef70f6c1dd8d2322220c9c670475d85624eba3a9c22104751a0e11084268c0b334c1068db28c07354466491111a010db61b6860306520c9c1cf82af1b524e24668460386da34dc1dd8329064e35141068cc48c030a8469f42538c02094c1b6c36d073e143e1928d4e86db0c94694425385be02c41c48253006a143c0b9836c8c03180416f80b107120db401981730a1e0c9c66285f90bf70ca46a245f98c8e534c3d1450f8bf217ec165436d85be02c41c48ce9006a33ec31982610efe0db428746018c020e7c679460185be02c4123803302e618043cc87970f220b2c301876300aa54941cf83bb1b3518060b9803305be02c4123838906e20dac302860105961e3c3ae82af07520154146467d873e328233cc2210ca71d042144631864e32fa1b6c78d0f260b2c1938601064a0db41b883a902e632fc1068cea8bfb03242cc84350b4e13442a18cab0faa323a287c32919f110ee0948cc0873b0ca46cb40f9865236a2002c0051a560e740218d6301f2357c2d385470a8615242cc8d6d087635a42878cb11ae60e841cf82bd19da513c2a68d6f09a212945a38bb905420e3c6a48d61076e0e0a2fbc043057a5542287c0051a56358c1cf80051a560e746b182bd216d10ee0028d2b1ac618ec21d8311223d10ee2a180051a56444c1ce847d28ce358c2d38599099e0c4c1cf921c873b358c07c8d5f000a34ac64c839f0a1e07346b6843b05560e741898cb11ade04cc2fb8d6907ae43e22fbc4a51179143e0028d2b1ac60e7c64c80f91abe35b4155839d196204cc21d82db062635bc311850f1ad211c4a9684a50f4e1f2c3e085f70ca1143e0028d2b0b4e150c2a4859928ce444c02884cf035214942938ced123a25740c68918887735b41ce80051a56358c1cf8c990ae648746b4848308e2143ca328d73087633b2287cd69196203e46af85a70b3235bc26882ed195110ee64c80051a56358c1cf921d1ad211c407c8d5f0a86153419f8b7a873b03e46af8c99055600146958d63073e0124188839d216e244413d921d055e33b43108d731ad2352456f8e6c8797126ca3343618a8615cc24184850972) (ReplayFast.packedGroup 6 0x3d7c1748e6e91d73d44a6e8e6091c3044ca1b42e391e20b8a46fc0c3044d233e247936e9197063c0c48a2285c70b8c46582ef2b01232e73b82e51d11230600e800f01e922fe0ef88b98082068a452c04304e5228e19d8139025a3942447d355053a0a8c6f348218a9e4e2411648038fb64eba3f7c5d329f91f1631587c48fab114c2ae40ef8b5e167c07785170226132c02281688f9b1c5c20242e391e23fcc82482e31d391f0e069925d22e1080616a92ab241208042d947b1a412208416a47a78b9248d23cdc41d117d1e5e05f811c8f271e4c09881391bad1e4e6f6812f1d7d1e467ca8df5026639aa3c7c22102451e3631c830917e212dc24291128f0f18a415490b48f0b002c88547838c124ef23bfc143260d1dee03e8e6f1f0e0b8c7af47698b9e47fa38ac06322451c4e99281a68e174a3c00593068d3b0d8c92b46838016499233ec69301e2133a319c3cf112918c61e781d084a7094c7054605801a492a300c1bd23f910ee8b88c5a87970f3c45143818b7a472a135c00f014909863a483810e162f5c21d83cb0e2e1c2c208826b08423ea438b83810e1610441e5843b0e9609ac21087150e7a098483590930b5a08f40b2814d211a13d477984d7174e2e7493e8ae084d71c5c39e87150b6216a42f181bb0e7e424c117826b0a8a40ba21dc71707021d2c21d859d0c0226744f485c9232642f40c0919b13cd180638b83810e9610eca838a7916ee07c42698bc8887729bc4f291b117510f2e385871708221cfc7d4874b0e7e1cf41e7870b0e2e104438a823b04821df40a6826120d50e06385871708221c4c38a85a90bc610ec1e5873d0e7e1d2c3a4909304760e041e6877d26c226248278333205d0e061c0908103a20d8c54989fd2362309a1e5c73f0e261c5c0f08f43212a0e3c1e5908084a7094c81a45fd810e079a21dc70b0e2e104421d45f98c8a11a22fac5f5002e0a522fac1a300160a522a2c065263514fe0f0919a89a717242ce94d888771cfc7d44261a1260ca4197826087970f3c1c0436d8c720b021a7d4c702410a4e3a48ac884d70cdc19982619de64d848274259854641c2129c2a91fa106561a7893882e71524ac440f98e12037eabe8734816706544708dbc806702cc00284d307960f9c019940b04c20a4c1689209077600543f74033879602cc00284d307ce17e41c480f900660db40b9826b04b21e243e687870eee0984127833b019215142a4840d0c0218cc06f843b0a7e05b40b880bf00b6009c02285f5032a36f46df8db7130a094a2fac6311a4114fe2cc85f50192169c267857309e214fc3a48937118252d44b6897f12f607c440140df8c021d2c06f84d30796098407c80b3000a1804341829307ce19f4120877d07a21d7a06fc26101f200cc1b68173071209ac12c87870eee02cc00284d30c66169c2b984f10bfa0f2c3008683052616642fc80c9099e0f9c127833b0a8a150c2a4816b00be19f43be875f052a024c9848609221602b430280df19ba128c66b468387ce088488883c5078e08ec3a689cb14a6177456945fd824a390c2fe463389a60f2c31985f30cb21804059800507ce0984149867d0efa0f4c3af467d8776108232cc221029e08f2319c2611a4602cc002832d0796134c1f38d010b5615d41dd8421044e02fc03287ef05b118c69bf80df0cb202b416c46018796134c059800507ce17e41c480f900660db40b9826b04b21e243ce85ab0a8615d43008427044e02fc16c860b0cb234849bf95670936346c227846b0caa347221dc24f0a8a1524099843b1922348469180bf00b618bc0138253008a346a30cc3c908451816057832f01be370c2528dba8c0302cc00284d307960f9c34183cb09a602cc00283e704c2108c1dd82928bfb04dc0948cd68bf30f2c05980050cd20c0471c80b3000a0f2c2fc826119a60cbc6d945f986024f221e5c0330166001426983cb074d134e1c480f900660db40b9826b04b21e243ce82611b662ec46d843cb8a8e15241f883b5070d0f062528d9c86d70f6c878434b83ca02a2135c03304c202cc002826b07a634cc6a28407065e331405f832d05b234a430887a284d700cc699803304c202cc0028d45065e3314a0583e71a6d05ce17480330166001447582db04c23514a908172806709840598005073e00cc131834b04d60dac6d4434b8066098c1cf80f904c202cc0028da906960daea90832f19a100ce1cf80f904c202cc0028033138a0bfc1a5c5431b4a36a46d0865b0c82188c32787bd0f62094c33f83cb1b3900ce2b982db04d644146798da10c72134c6ce803304ee192c02186bb19423344099819085270a4c6ad832b19c10a4e196832f199109ae1768da481f303e41e080f905420daa07cc0f904d60e7c6a7426b81f234a41538d5684a7196c252867e82e70cbc66240f98bf20a4c135829704c202cc0028389073a03e416d82e911d60d2c35d8d451a7e33141ca8d311a8e094c0b986df0c020dbc3cc879b0f5e1da48878d3b0c6e17f2300c2970c0117f62a1804508aa5394235847d0936346469e40f985260e742fc826b00660a5c1c485fd054e0e546c980f91b8205cc3bf879306de18061d493ac8bfb0e7414b93ad077634da2fcc2931a660a9c6d0439d873a0a9c1528ca6873b324c1558d3e85270a4c3ae80b3000a0a4c2698297073a32846558cad05f6))) (q (q (ReplayFast.packedGroup 6 0x1254076836d0e9e1a821b6c60d06da0eec1c18f30881f14840898987007601b41ab86b104560b8c207855902a64cba2acc24f25ba0c6443a440f8a42044c4c3803b00da0d5c3588575045606440c6930902d61ad491f82c1081e044c0c68521248a1adc14a92fb08ca1d1c2cd848f0d7a1a442ac87fd17aa1f5e5cf8b2317a51ad60368357022614844c3930900761ac416083bb0d924c4a358c24b25aa4c240b5440f8fc2119414a406d8aea01b41ec4191834622fc023816a80db0b8c2ba806d0075063635a901280db044c4c38521248a1b24959931309ea475c3f0859b0b5a118c1da93250dc6069c40085d51e623c6c941403b80da14840c68357045615d41718113130e00ec0c8815326122d0c191887483231484089898705c615d40c683570db600ec35a932f0582064400582e7879a0a520c8c113130e14842f29317004e4bec2328e0c80770a5c089812504964c240b580490346009c02a92fb0e8e48fc24782fd222a1ac401d906d064e3bd201dc2e7064e41c479c8e1f00760642173cefb1d6e377477b937b1dfd01b6290818d06ae15d4089898700da0b9c125930902d601240d18027081e466a173c5210226261c1718575045606341ab86db0d6e49141738153228a1f5a173c16b16860c8c98487ff10fa21e48d9882680db15d40d3818d06ae0b8c08989870a421754984816b0fae012401394e70a42044c4c382e3031a0d5c36d86b70aea069c2ea930902d61f5c173806c8faf14841ab86db0d6a179479882c1076e0a54a8a81c528b51756128824b1e610b9e17380492196009c207c59b25f501b62ba81a70a4206341ab86db0d6e0b8c0898987248a1754036840e8d63414482b905b1e6a414c9bd8e1480db06341ab8113130e1484358824b057a0abc0b5806d1c111ac60fe8113239a14840c683570db61ac435a82e3130e1794798825107065454984860d058246e414a84eb038a15ea207c2e71e620f341bf42e78226092c984816b00924c64a378422831b08ac2ba82e30226261c290818d06aa4d8c35882e70496103c362831f02a603b403686032631103e2ba8113239a0f62173c3550226261c290832306364fdc0a9824f239a1f5c036418d85ce1d240c642e78a420cec36d86b50d620b5420781530e8e0b9a207c33b11e6445a0c6c1130a4206340af86db0d6a1ac49d782d5165d0636290818d02b21d1c36d86b50f160b9e14893450f9e3f744e2418d82261484922816b0d9e4acc27a91d70b3616b4955840f268e09cc9968731009a0f648e682e710022014409818d29a22afc5cb8aba9027268c4d588c91349201643188eb1196063c0c480f914390b9e72c8f4705ce3cd2207c9c5081e20142ad887b102627745be807b1709204e5cb8b6e900b266c5328a5f173a2972207cb6716d627448d98a588457044c2908b6904561b3c402422b8a42044c171840f0af2242c2d6898716ca16bc9f581c716d21adc211822a881f1484089898716ca2da435b8227045a16bc8cf900716f2103a2bac113046206ec5b4822d0d6e0f3c803440f8d9e05ba171c1130aea14844c3840f05c62d9440286cf16d120160b7803f02d915d62ba83550e9e105a3fbd5650bd515d63fb874f082e044c2ba91cd0462103c17189870a4249142f28805261205ac03680ed282a4e0403593171c1920164028813166e2cec8d98a469027204c5b08b5923662952409cb2314ae46c45ad4805939a271c59189ce80db044c0b580ed282a4c5c03648018ffa2f245da8bbb14f244fc4f447fdaaca42f42f68bb30a0e2ee23fbc1130aea473414b823107b11f5e9da912b0fc11d1e97d848f165115d63a78410881f044c29086b7262610743a3841085c7044c2ba82310fee103c8e682e306ae0f62171c40f02264734127824b248a1ff440087d705c520063ff88792362209a3fec24f0496102c18e86930ffa200442a91b112092006400882b112a218c9824801964621448d988fc8ffb207c4008b231035103e127824b081e10441aa869106391fde118824b049a05640a982c1022649141ec91cd081e03c43fe88250fee204c40291e9103d20961268825110e210c0c481cf287201ec4624825904a222c42a8381117520968d9882f106a16e407c47fd90e621c43fe91b3104915d600881130a42179443f816902de0c2c44085750af2242c2cd85ad091e53a243fcb690226148443f86cf02d92206a02840e90ff044c9228b7b0af2071c0dd890b0b3616bc247822b08462e0c43f88fd112a2c8c482487f90fe4c0c1ec487f9186183c93994eb0ab2220443f88c98b064692461c8dd119a2e7440f487f9192230c08d887e9103004400c88db11a6046c4404b9d8a0e17ba5c1c40b13092dee0898227280a08b42d78423233e2de60088019079a0f3c0534b698226148427a87e10b5e54d25b2c113004e4c5ca0892fa968f0e448344b298016005407e4ae180b2190c97c4adfa0b20cbc77144038e22100a54dc17b0395261e219898694d3166c2cf80c693cf0b7c82a49e5886210cc278810486eb0dd489849b781720b5a4c3c431121604124c2c01f27bd260e83b8eaf05be416a4abcd7b1aca0b7c65a48f391e6255c4c182df1d55260e82b895785da0b84746494b86564072489c543219d2446309941a9217148427948f18aae26da475c18f031227e22e0c8eb0b82) (ReplayFast.packedGroup 6 0xf54068440f93260d1c1b780d10b8650948c28b1d0dda103c1e38bd886df034461792b707aa2eaa068c5c301a207c45af92b7085a4614591820b01a6464c45b8185830a0dba216cb7712390346a238c2f12da22cc45a89fd031643d439b86e50d521a9c10288b701a2034c3e243e38422082c8c280d30dca16541f1923b085a197c45b86f90f89103e119842307ae0d7c7c841ed96c608dc469840f03da322c4c883d517ae154c8e98b1a8aa747b45bc81d087272de413e8b3483db103c5b1823711a607b41c985512a9a4adc5724551a3da2da21c9c8d3046e2d8c20781ed04130f245b441ed96ba0f545ec81ed15822c720f6c6ed031e24342e191ed03a2032e10481ed09b61c9413f8205072615442a9862f01952d764c983d5256e2572207c23711a62d945b58a2b07920f345eb8991081e2d725b5cb6b173a0f2495b89ea973b3e7c5ce83c9079a062c5b78b32973b0f244ae4b6b945a0f247cf8bd896cb2dac46981d116462d925b7c075039d230e6058b7917a508de46988c316de08dc1e783d5191630b45eb91af03a108de46988c316de2d8c1e78b69046e0f3c5ce870503a20f548df8bd8973b0f542088baf0dda3ed25c3d1af17a52dbe5b78b6311862e1c5158b7711862d8c5b78c2d170f1c045c389fd173a547c4df4b9da48a235450b4b8796ee3e7c59181d107922eaa5b7c8c311a62dba5c1c70f144d2df685e88ea96f730c45bb8a2e96df30bc5afcb771459230e5af83cf11862dbc2ee8a2a96df2d8c5af87b91636230e5af83cf16be2d8c5b7954d0f72230c4df4b6f96c62d7c3dc88d3145a177458e4b5f83a22dbc4698b5f19162de41ea8bd696f3063cabc4b6f96be2dae0e8921314552d7e5b18b5f16d31c045b3d17503a12d7e46987ff03a22d9c11b8b1d24b20f5c1ea93b316be2f6413e86ed1eed2d9e0e88b65a42628b25b1c8d30ead27260f58b6321762e7c8c089c896c742ec5d24b61937a270c4e092ad13691a2634a868896a7071c20f839907850dce20f81c706e6473259dd0c507052be677491a3208d2bbe20e81fd0809234e3a488d295a33d9c7cb82a31bd9237e362939111bd223e4478f6a91d723ac51348d38e96234a560c1eb0411234e38788d307aa2f440c78745190a1bb43d34a5983e208224e8c5ab044d272660594031745271e0c78ada938b177458a4987823a1b04032861707860f241c2490b981626345c38c4491a71d2c38788d3144923ae5bb8c2891a7062c2c088d325a6074246dc1132989234e2e193db144a1d148d88581190a381c1e48bd091a319142bd48cb96ee309a462d0c313e1230e2c083c91636381c57248bb962e381c571488ba52e045c013488783e2082a440c41d035d21fe6008b2318f908565ef8215180121ee036857a90f316b42d783fe905f430c6004569a35e2f220fac1f5079e15a21f0d1f307b60e241c7841107c107d641781f5042a17542b483d5179520be3a481f50ad208541ea85d516422f3a3cfc05b2869186e30d802687c307c43cf83e086df18ac38281f112c20f741ef836f05924b122b4c569105746c450f479f85861ff22b4c1f50e9246c42de80f9144507d60fa856915791ad611891728ad315a43a48ac08ad31d3c5cb8abe83eb15a40fa8c21079e1ad457c874917be16f4211879f123221d459e874f10551e7e5ef88ad07ae08c43cf8b3c8d6b30843a48c2523021d3c611456983ea07cc35a83cf07aa15a2415d51b0bda13ec2828879164621fa2b4c56910560f5cad18717105e07f4abb841d265224641af81d116a20d1c8f1482f8b7a2bbc43a8ad0905715a441589190e9216f4417887b190617b4a8d935d09f621fe62088d118d521ee2de8b97180a1bec2f6951b288613ec43ccc3f11a231a2417c5bd105e301c5aa887584fa21c68f085ea905f16f42f58b970aca30147028b5290571d242b4881b04625694ad683d727661a5c20b882b180e47dc5aa482b9ed62e5c602827d16a51a5e349869690372c4c5778b2316211a5e41283550ff603c41f394988ad31d3c3a285690d2e24641eb85bd0ab6074464091750b2652a22b4c6970e9e1d142de83d706b6156c19f85eb0aca15a45778b131c0a2b422b4c1bb046243047c783e70e5615a235ac1f5079e1ffc40d874921861ad460348258ff643e440b481b8e9e1ffe86181d08ffb082c39180c928751ad68c08c0483eb07d44d487fd10350dce1b98717139107d68d886b50bce27e40fa8a21104a45cc8e682410226284ca8887fe904b26ec8c087fe9037541c55f481381d2460a402c5792499200625c83228d6b1ad44008abf150e2c8c5608749157920068d886b513de288459187ff94461d2450f46b58d6a1ff63a78abc8d6b1ad40fa47478e9e074235ac74f23661d14640436d8b0a1ac20fac74f143d07ce0f98c5706da31445cb81f48d634b5c8ba45d5a3be15942b190be8aeb1d3c1ae4559a79e1d82276c09b240507d662a874f18a507ce3a48c52805b06cc38086e70dd61cd410995170ac61be40f981f52a123bac0ea8b630cb6015c0169222892b1cd42b8856303a9103e03a8b8486db1d5462942e3a14a40041778ea8845721741f941918b9a4722036c0670ae616cc276958480771484089898705c615d4115803b00da0d5c0c886b1081e175498486c906ae044c290816b130e4acc98984f5262a)) (q (ReplayFast.packedGroup 6 0x223e2ab82cc8d3b30ac5148c8917aa17248e543958d2e46740cf81810aae0f241ca91b10d391a5e2a185e503fa223c0dd83d70462067c35a95ad0e4a06f49af945922fa1a5c08284171ed61b940cc919c8dcb1b94013488f83fa173c2a1852b0bca1ff444781c722e610648e68553028e485470893230785223e463888f22be22d42c0889b103d22d65148bd503120e52447c8c7030253ac44d88050aae207a439d1b113ed207e2de91b114164da450d48058aae0e523fec3c9233a06042ab82cd072916068d8881e872b28a46068c470b0e4b4a142c49b01960a140dd83d704620e5438f8745085a21ac2a186a326be06642c0870f879e1794211945923de3db4372c8a704fa21ca2c0c1bb046245f40fe81bd121e009a1cac75704620f5c0dd849b0bca55dc1e783950a86067c42c85cf26be390420882791ed616042de870f0dca1f5e8ce818123251c3ea30919a8dcb2e6413e8b2a8b0308c47aa81bb07ae17942a18e411ed60f3cabb919b1f5e465414e945c872b0f3cabb81f50b02307c10a83d50e0a46fc5e4428581960e54142469d889228021cac49b0e8a10b42ab8c87059b16f48d885eb0b06282a142c2cd0eae126c1ca8285144a17668ce818113fa11262de9192850b46c424d8395118e0a142e7844903f24c92224c49b072a231c14282610b9e150c2f291c90b66124422481c7083e1d0c46886c08893126c1ca919d09360e540c081d10aae1122142c543233a155c2ec81fb0d3a150c2f281c7083e535c5a991cf050a39022ecc5d90d3b46c40c0844903a117662f281c7083e2d4c11781131c211126969858718850e560658448859b1d5c06582cd072916060fa8c7a859b1604078810b09260b3486b45818b02170e24d84488b0317942a191a1083a154c0fe85cf0cae1b04322857b0e2e0414ac5923d0896465a2a9c113100a236a1cac49b01960e54224c1f518f10e5638b81fd0bca150c2e785b325563f545778395082d10b60fa8c7c83db176494440d18ba65282065c0d10eaa10b446980d1019607b4224874f0aa642f41e789c921864adc60545538e9e154c85e8b168aa72e5c95b8ae28a83430c605442d83da032c06888d3085911261ea81ec885b1d3c1e783d50eaa10b42248b1f138e2b9a224c4db089210b226dd0c3182511264e389c883db03443a780d10196234c0f684490eaa136c1e4854089b7034406584db0e1e231226dc9c1164626d41e489b3138e1d544de44499386430c4fb83c9158227b20f6c0cb01a2234c0f685dd01a21d542c080cb08920f248d988ba8893032c85e83e3962e2c8c57841ed8bba2c7c3aa8b19138e07b41e48ae6831f46045ba89f4819703443a780ca830b0bbc73240cb81a21d540c288d30196112485e818e846f07c4a3d87fc831f063c6148bd307ae0f3c5ac869d1815063e11b83cf07c5062e2cc85a709a1032e0c283cf0316234c22480cb217a230c59192b7173d032e85e8bd5131e240c6448c0d0dda063c2e180ca88930f540c243939646258a0c5c18511a6062c1c943e3a56e1f5a1c9c72507260f5c1ea844907c6063c95b957917fa154c60543e388920f8c37d8b2328862f12224c44909b630344e38c1289b7136c6448c770aa713f495744db831e170c4e386ed16b609f426d4449a17a2f521c9c3d5072611240c792b72af22fca224cbbb17364ab45df439398ba318c4e38bc08317034429581852b5a0f5c0fe81bd051a1c941188125039a234c1ea8697082e3dac7d6818b0726026c8f38df108923ebc447865525ee00021c9c5530726063c95b957917d5154e6258bb7138e311a0c5c18b0726063c95b957917fa1404605439387260f8e5d18b97173d0e4e59183928317062c1f189c7095b303413e8b5a87c732242808c7683172f1c5ea418581a21d54068874f11a6062c0c283e3095a15064f48b82895b2df47cf90bd16ee2ea21f1c3e311962dea1f1ca2919122f542c08e06830b42f4469818b07c612b447583890aa627ec0f887010bb6170c2a08595259a47cc8c288b7093a06122a9c3c916ee2f821f1cb7b095a0f8c4658a2887c70f241f144ad895a2c8c5be418b91a6243445a89c503161b942a9418b938a062c4f4c8cb256e27a20c5c18b0b023e7ca4a854b034e2e7c20c91cd22e609040a68f3b06860f3459849c5938a29644f689c7145129662c08e07292a2f524e2ca2f23623222486c8d3116a0f244e2890c93b30f244b18b6f07a62cda4e2c3c90dca27d45cb89f093231c0439b86a50d56116c5fc8bef0a42044ca7f490d98263034465c57d292922d646984ad24262c8c2a9d0bd144d12b690990bd1451034606887510aa503ee25680fa916721ec8e6465f87ae2cca2a9d0bd11a6197c1e781d107aa2f445bc85528e4b044cad2465f944a2714512818b0a96197c0d3921303a2232c8b98419239a09040a683cd28e23cea372c18b29c215c48e0465f81a2289490981d113b2232a2a9d0bd190d08de6158a5917a907b60f68236885b2c64207d0c318190f8e5bb8be4846f270c86189f683db07b48d88c0c83db430c8d88b1881a3234c11b8b6303da03446168c8b132207c42e182110416474c35580d3163631cc62f949d16ee08cc515436fa35e2f5a068c1ed16c608dc46985c30a82511c1b781f1081e176c06894a907c50346469823716c607b420792b712ba) (q (ReplayFast.packedGroup 6 0x3e3c835833704423ba20c3d19d030207443a78c0b0e02074a066c38907b6054437d81b5164645d4a7085930b161c1c0c0818703064674351953d075e09141058c5b11fe0dc4066879904fe1d8a0a8c151067208541b283e123d20f3c4fc43e1879e28721b2d1b302a2307c384836517920f7e0c481d38e6a15c42b181d286cb054419c83c904290ce60a8836506720ea439984230b7a1bec1ef81bb046245f494e85bd01f2538445688af030217f21efc0f913f10d968d8833982a206865908c1e82a306840f9815106ca0ce41ef86b5239a044c26c8a1287bf27bc39284d917ed0ce660086b5143905461b286fb02a2068419c83df0e4a510c3a78c6687bf1bec50f94431426044c39c87f70d4a160c8eb8a04867328741eb87252b4a2d3c6328101068609f4355833886cb05448d981ec82a30f7c0a88365180a1ad4510436586ca1ad48e681132a22284a1b2c70113de1c9446a8bf682a30d9438083e123664734089815087c3541c60043df87be2c8c510872512b231a21efcb2306cb46cc63d4285831255e20d0c49b03ea068463d81ed8e9e31e20d0c49b03ea1c045918c010832154c0a8c8d518c9032614280c90eaa1d4492282350e960d9463085c702a206842088d11191630bc0f8870503da31d20d0c28501921d2c1b28151046a172ca4d9245020a486c593860f034218648f741518eaa08d4a4d87b907be07441f08a2d0bca1d543a885cb03fa100c11a869f2936150c9228105037647ac39d81bd22fa4d7c1fa822b028a052c0a885c1063a481c43e80268807150ca64912687c331245ec858725850f7e3dc8755046a526c1ea8b2703020744516839fa5a6161c624436581960324161c74b01af1d5464040c9850a032c06b80c90e3e21ac14082c30a8617443519371009e0d941eb823103321c3c1b9c1bb046245f42f281fd0e221c940de85b30c3612621b2d1b10e9e28b2062c71103fa10249f580c485871d3c64042818e9e321a0cdc3c3079a2622062c5e50ba207f42a187110b661a8c9b8804f08124a040cd92990fba009c06283990805032606b828501960d9414080c90822230c1408863058646c45008a2f13da07c4382896113c646141aa83e085872f5461591cb1451032606b80cb050a0d9414080c910c60f541b491b10bae280451781f10e0a477c2af859529264b32064c28501ae218c1b280cb05020f541b48c89185607c438294b117260d5411b83df259a1c8c16180c90cea0e7c18e436987ba3172140c86303fa0da41b98281095a06ec1eb82310d6a569439281bd22fa4d7c082852f0c0e229c5ff802709fa06649b291e717d9181e08281bb04624d7c8be85eb0bda160c8f084fd187a1b940cc91e68a5f4ecc46e8bf51696009c13e8343240e05247b344ad8502150c43185e5095a071c8e6857b0202044c22c852f2362523c50d452fa60a2842256c28110c60f748d889f70bd617b416691e109fa09f450d923f139d0f768d88a10850307f44318c891212241462e828103760f5c11886b52b4a56b40de84ad276645f49af8f6b004e0f941d9c19902fd0a065ea85430bca28a414081c722e647340a68147079a2d6c7209439170a01ec623439580a2121a140cbd5145206244838903181a06d4140437398fa0d9c1eb82310d6a56945aa93b3180e09f41a18f6b1ece0d5420b436990c60f241b4854307aa0dcc8d889f707a621d44e74373879217946448c5d08b62e4c1aa840707a62d6ca2c84ad0686408a1b4cc7d07aa0d9e8d88a2286cb1d5c06bc74501ad0b1e5f9827d1691035e3a4828510c60e541b980d7058e0f3c0e3836506d246c41b385eb142e160ca198a0686d328345de838118310d964318a25184e472c5e842c98b3e4c92163c373050a0e5406b84110a86218c2f280cb06ca0b241b481d1058e0f5c11894591ed63ea43a08fb51f5e3ecc31286430bd617b42b285630b0613f41d7864d0dbe1eec3de87b30f6e1ab437787030cee1c8a1b4cbbd183217540e842c98822150c2f28a2507ae08c4a2c8f6b03a209f45ab42c793d607442ea89fc81af0f241ea886301ae0b1c16489fd14561c144438723094617b21b3c4fd0bd90b261ea8a0c858f0f5451240d7a3620e2443180cb18b207446138c8511f223dc0da81f10e0a0f741ef888729021c8c1b38369058e0b2406b862b0de61f4c3ac860704fe1bf41d94373872a0a14431957706e614bc1b28a2511d607442f585ed0b06478427e8a0704fa285c91f89ca8a5f1c5c0fe841d2b164684abb85430bca071c8b991cd0a5e23442bd810b022605340a086c121c244a441186631faa0c741bb90ed074a227a1b2d1b110c631640e88bd1190a23e447b81b503120a0696985630f4e0ebc8f091b5040a275437586e7039e0d9402c828103de035ca3987228d3b13cc08243738e2e07f420e957706e6234c99491b111d60f4c0e889cb145609f434e88da91d755dc50648db88b6277a469cc8506e631641e981d111970dcc22d8717083a07f49948b57171e09f434ec407205d0e5606583950d3a31e446583cf143e2f2c1c08c20919710442f2821510560f5c1188d1328b23dac46585d51795232e13e8b3c8d3b032c34b83d510551a5e0658c78872b55dc4158c78850b06b406582850e9e126c3a4842d0d2e0e54208869d118708c445dc3cf2b291a7624d842d0d3a) (ReplayFast.packedGroup 6 0x24640a880cb0e9231e2064c009019603241d780f687bb17443a7853f07b90ebe1d781bb0d460a0424485d10e22129c29fc54303fa179443d44a78b7a06ec0c0940503be08142f68137025604d46ee8ddb081615d2244c7450e9e264a140c74505010ebe9b886a3009e17942a1871103fa174406281f7048253ac30281c9a47a21eca02413b80ce13bc3cb40f78196002406480f703920ebca9c813a88b349e4253413b88b204ec23a4459875e04ec12091732a7225a21d7c13b075e11d40dd81fd0bca0f3c2a188a9114e2fd442c85cf08062ffc282845888eb0f3c4b444358fb606c21eed1cd03a10ebe09d824122e621ca0e4c13b06de30320d8c54310b2173c09ec71b039104ee3a4836f03a103de0658009019203dc0d8813b2a7204f40dd85c70e9208a62f585ed0b0613f44bb9433130104f6a9c8749075d04ee0d880c90e92263c069822902020d1c8ed813d027631c4284806f2592311a114c98f01a6171c10281810aba466c21a859b21aa1f0c6388509248e311a0d8c0c9045211d42de874903620f7463188750bd62d2c2c18c3926ba027c9648c4e87bb032411481b108ea16f43a481fd08b213ec2868505105a0f7444d927511990f7643a83d7169906c63a483dd04821d240fe88c7036216043fe889b2ad6207c292915f117248520d8c8c70e9207f4a0285790b02226c40f8525036111d63a481fd12fa1fcc3fa889b13021164280855712ed11662de85ec84531d240648c5d0bca07f42a187491212241442c85cf113631c4644898f08b2040411481bb0af601b438d845f188e122423a4229875208a222cc5cf075208a40dd853f280908a63a487fd116a4cdc40240f781960024064822901ee321ca9c899281ef150c00485e51102468408086a508b203dc0dd857b09de54e4977897e81ef126c44091a125e6090426980d30a1603da269d1b1123911660048881020246842a185e509a606ec2bd845909de262c63684ff2459134e004849b1102468497982411316034c5128c8501ee04545e883d3119503de7359333016a03dc023855c8453032411487568913150c2c8848909a616ca201d1c929da1c6a1d7d1b1124108a62a185e5110246841d78229037615ec27791290aae316462f935d189908a64408241045231648d88a0c8453107486081c503fa1c5cac591a1118e08a21d7d1a11102150c2f283af037615ec894855712f50ebe20e81fd0e2e562c8d08881048243040e283af23621f8c1148916875f107486081c503fa1c5cac591a112f21fb4114c8590b9e08a435c958c86df45cc0fac3cf04810546a9c81f4819324640648749019b10b4a9c8c7c819324642e181f32a7231e2004c0cb019203343aa875102a2100c1d7800903a2159c1e78a2a80131d443aa8009145630b41ea836e80130ea400443af8196032406692450ea21d541d744038ea21d542ad84028acf4914380954b11aa306a2add54904fd100e92283af98fe1c0446a8c6682a31ee43a8875502a208de0e886fb046d0dc613f818917ad08de2ad8b2682a305445b48c0482a32c8c63f40cd8192032c0a880cd06e208dc3519371030210bc027855f075e16f42248567037608c40cc917d079e223401384030379159e3518181075e11241b88552875f157c9b8842f06e21ccc1d78231079e225421187ea8abf1a8c37d855b830253822a9c74f13f912b68dd83af8e9e289211bc15106e212b41d782368a5f16f424e43af879e104411887332b2908de0a88371095a08dc2de83af02a212b45cb823786e210444fd8a2703e21c242e48961144a27741aa8236895b05441b883d5095a14bc5cb83c913e914be1e489f0895b0dcc2de8b23075f03e44ff43739646289a1b8c371075e03143519371009e17942a181fd0e2217442d981f703760f5c11881bd033243e48be8373004e09c4258824f27d61dec205855a875f0dc4062874f0d4606040fe85e5075e106424cd57903a10dc61b885bd09320f5c35a8725095a037c3808bfd0bd6158ca2144ad96461bec2de94e10302479c2f5858323c209f45a2449986e216f42a185e5093212b40e391cd0af60404089845901be163c3808d07143112b65cb89f4893b1c0406f44998b7a126459188751399126637d85bd1646510c2f58a190b0648fc504437186e21ad48e68a2702261c0446a8a1486e30dc43928499181654445fc44998df62c8c39c86ab18dd0dc65138b2313e1033606580c9019a0dc20cdc54303350dc68d983708807167c0f494d886e305441b883f58d460fbe0c0827e86e305441b883ef18520f845e943ef8e0217242ed81d30e6a06040c48567233a2ea45dd92cd116e07c424e859487c31c241ef437187920544122c24518522c8460542458bb617243808b2317c207c40e987350302159c2ca919d110e22dc24e8bee819b03248d980cc818b07dc20480c4819b032c06480cd03fa07340a885e5048a10641b883af8a861c442e885b3264621e420287ab08160fba1b8d1cd02260ebc5e9818913aa0dc21d7c701239a044c1b8c1d3031223545e1424582a209141b2cb9f0673062413fc9d503a5091637d8b2329c206040c486a317a5033606580cd019103160fe85430bca1c4406285d126e209c486540cd879205442a185e5019a22640c380c518161c040e8899116e2101c1aa83d3166e51641a190230e6e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31f2004c0730ea201cc00480cb00da02a411983d50e96104445d40a980e602a406287550e9603340698a2b07920dc2069c74b191503363aa8237191503262a18b7e818b01cc05480cb00121d543a5806d018a552c06489fd07920ce45d540c9aa961d2c61740c596d2552c61740a9819601cc054875518fd02a6039875501960024039806d0e9624646408c2111de23b4054406d8bca1d2c0fe80c9018a06ec11991eb0e761a7c1ea80d30eaa1a7ca9585cb0eaa509c2a1806d08d611141eb8557224e0d7c13c822b12ca0d2418d831d07d24c9a036c5cb0a8601b487440c58192031406b8755022a172c2f280cd1456061c5d181890931061e1428bd6822b1d541e4823681af1d5406b40f7aad6431206bc0c501ae0322066c1c70832033206bc20916d2071c20c85cb0bca0336991819a81931d5406480c518fe1d542a840c98eaa24640628c7f143e2c8c0e883c9179606241e68b6f16a103163a580c901ae0314066873b23d608cc34f85cb0eaa18542a191ed0bca03dc1eb8519068e51641af822b233103de39d82330d3e1d540dd853701a7139c87440cd8e7647ac119869f0b961d5430a81bb0a8607f42f291f5293a15ec036ce1100ce01b43cb83e91ed63df41998fb281931d2c06487551459032616180cd01921d543a580d30e96155c07b889d1891034e5ec818901a503de0c48bd8819b1d541e480c90e9628b40e88b2703020334069d50518c1033659381810aae0e7a064c74b018b1d544c940738012032c0648073018a033407b80d30d4606042248115079e1a8c0c095390abe11245ee8557100e2f6a08ac74f12d903de06680d30d46060422491b10aa5034e06681511231033607b80cd079e1d1a066c0f701a6033408a874f07ea289208acbc9042a28740c483cd16de2d3a07bc0cd0abe15a460f40d38e9e262a066c0cd07921d1a066c1a10d460fbc25640c580e6032400480cb018a03342de80d301ee04540dd8b9701f217ac2b185832886305ca198c1c822b16f45cb80f913fe2eb408a85ee81ef16f45cb80f912dd034e06280d301ee061c1e4819f172e54e45f9418781ee0f242de8b97260a27d207bc3d501ed034e06983c9172e259a069c3d501a503de1b692ad164227fa069c36d1646247a066c0cb0012032403980c5019a034c07b8187079e224c44b80a917c1034e06981b50392289c19c8bd283931c040e481ed0672205440880a883db222444280a8839327ec1ef8ba8836b25ac48d83e112b5034e1ea80cd0792034a066c1b507aa03320dacb23170e30a2069c24513e103361d4824506e5031648c81511232307c47488e718f602a62e481f12952461c8c2821104161be437b86a701a61f1477540738192002406580730e2203140dd80cd07ba02a20c1c1fd0bca22ca066c55f01510316120871103fa1794054854303ee17443519371018a53ac302804f039102a648c815103d901ce0fe80c90012032c06680730152060c5cb81b5079e0f2c2de85eb03a2158c39c94432a721a945fe883117e506d61e78966830707f45918183075216f42a1957922ea060437f95390fbe17ac2f691e10a0a06d42e791c922be30ea0dac3d7058d060e59185bd0bd6159470283d712a102a606480cb001201cc12091730152060c8d889f48307002406480cb172e01ca054c0090196032403980cd03fa179405481830df616f41b6957922ea17aca2181810dfe54e42c1883b141d060e8d9891e81532c8c0644073819a01cc054861d0306061e1e78c0a830702a431980f7037607f41e787010b921cdc0e886ab17f2226c5f7943301a645c45f382050b2214240c0845881ef0f3c4b140a981521bec0fe8b2311fa2404a219175190a31bc2c9889b087502a6591898c80e703341209173036a27c41b2824122e6302c38085c913e21ccc44b889301ee061c3ab8bef13b21cdc06984dd0302060c35286a70d52116c1058bf923361cd48bf88b716e207bc2cd86f70c56101c1e9876100e602a46f841b5819a09048b980f71646289c8ba85930b16242c105855701a6316a07bc3931319033648c8151019a31ec59183cf1801033648c8733048245cc0a8887f18f5032600480cb019203dc0668745050216f4351818123261d3c61740cd92321d1406640f78192002407b81b507560da41148475075e54e41e78bf50b7a1f5a1d7c0c901ee06d41b48229079e2f92114c009019203dc0da83ab06d206ec11485bd07aa0ebc2ea95390fae2f021d7c5bd10ea0f5c59f42298b7a25c42ea895f033e08a44be43698012032407b81b507560ebca9c888f06d10ebe4ca950712410eae06480f7036a00244c78c890b9230ac0f89171232646dc62e41b5801206d41d787490c620eaa1d7c3ab03761d241ea83af07aa16f421685d510ea197a216c5bd185a17ac2c18c1526ba50cc60d43af92da17544ae43ab8e92134c1d785bd23620eac50680d3110d0ebe8d889fc875746c42ec41b5801206d43a486310e9210b40e841b58e9206d41ea83af18522f4c1b183ab04fa0f5c5ac43af87aa309c38291bf17a106d61d784891852289c0f881b522e2470c62d8557188912262e48c2703e2082c06987d718b110b62a185e5038e15ec20f87490482153c116929d22c223442778986875f00243a4898a81ef0024065891901ee10b463e8c830a16504a07bc0cb0012) (ReplayFast.packedGroup 6 0xa8470545759b5636742a68cf28ae304b46f8456d95be0ca41938efc8ad30bac85245678ace380415590008acf0a9c1528e308acb4244102c2051f6100f631a803d087253bc0c9455f83ca3ec22add40b1c7252940fe91208aa711ac229449d88e212722a0c139025a3bda29fc125023114de1a389368a6b056c7d8452f807e05540ee45198cde139a274c05b0efe144441e44e785ee4ad2270c155007e438a224c62304fe11243e580030eee038226ec2fd0f15037601580af2aae51d406e44db83ca0902269c02f0eea0852256ca5f09fa2982253c0650f2d127601886271406126697b939888af115c244c50b11ad12062db897a88eb3efcaab445b8c720c245f84459806e04dc250929f01c9115e4ba897a8893039488393b08877188c252875a886b18dc939442d924a266403b8a48881f24dc54f807713590fd6016916487df1beca0f43e989d243821f1c03f28950f868ad85b287bf171477543dd8ce644821e5c60d0c2e1a6a1d7c6710e390eae16d90cb0e62553c7ee439f80fa3ec21c9c2e91ea906167d881851ea90d7616d835c8307071c3dc8182836b48748cb4073836a01ca1c0c35501e252aa1b9ce031c8a0e3471542c78e360b1a1b8d261021e029a1b4c54308690d9e22b819a86cb387c0938ee886934d7ca6542dd85b60b7416f8f55254e399219cc54328aa14d42bd42cf868e0d0c4a642cd86aa03c4a5c42c7859e1002161cc09164d0a1611887ea8503279498a40cd81d2033213fc6232761091601887ac846f0a8caaa422b8e2e2bba10ac02f0f0d082e09f87e8840b051c45841f7806222aa0f8c0652a6107b631488a083d71acc35786b7020a187a0e9c039180507261aa8202834301bc783419f8c82494a0c7d2cb2b0604b47334187a1da121208ac1070d56510c39b856d0b1e1382039c52500e65642036c0cf00d90336295910881971414ad340a98d564bba039c49322be10fc2928199090101b60dd823122fa17f2029d19d0fa90026029875501520f3c004805300e602a40658b270e96060403685dd1459032e1e789bf164e06043a5827f163902a63ff80530ea2014c004874b03d901ce065807300120f3c58781eb231e287a039c009019601ca029c0530e9e02a2062cfbd1eae0e347d040a980a6002406580a9018a03341e791670d461d140c08b1d04fe26fa069cf8d1f3a0e347a840cd818a1d143518181162a01b464340c5961e31e42de8745148a3202054c00900a6032c03987ff0d46060424c8745163901b60f593fb29c1014e004806d00a602a406691d30012032c03680530152033406980c5079e16f4a9c91b113721f7c47840cd81a61d2408a8187079e03320c3d18123620f3c490411581a61d242de8945093a250a062c0d3079e0312069c0d30e92474c08a41518b16074a08ac98f2a9a2632069c3c90e92034c1e789bc81a72c5c58c870107be2b8a066cb75123d02a6029800900da032c06680a90eae034c8e983cf16ea2472069cb0f12820f3c0cf85e3083654e408a8b02819b0f2402940a9815201b48e9898a80a701b400480cb00a6034c066874923a6430c0c340d3819a15043a481a0819b072406685bd0e92034c0a88af52a722bac3ef935d15d2037c57641518b7a1d240a88b1f2af254e40c08b0522be1f7c57f41518b7a1d245919539160e1f7c9ae8b011616037e21f921081a7054449f40538196002403680df01a601cc3ff8052830f25a48c0896680a7014c0f64151928a2c8c4a1405383a22c544a08b1b0b7a0984572886710d2175457d85e30a8617aca9c858316062bf42e7935d2916014ca2b8b0881a7034c0a8874903ed054606981c902a21d240c38af682a31d24102836d16462702069c7ff01a5037e004806d0196037c1ea815103e2063c11b41f182a2061e399818723621ccc5b041518416054410a874909b607c42ab90c312d254e45fa42158e9208520a8c91902a220ba105c1c90e9208120e4c749030d037e1ea87ff0012034a036c00900da072410580df045635f411bc1eb2a9a42ec605422b81be07ac03687491afa42ec60640df801201b40e480df04170f3c10540df80120724036820b0e92061c00480de845314ac33e40df8b7a0f5c114852f15ea2b5413e80de84530f5c2de8af710ea2b5a06fc0df0e0221c457a420b8e92082c6be82150bba5534513420b8e92082c114852f23662702114c9c32a0e2c7a105c74915c626f419c8b1883ef07dc105418fa186063a10ac5dd1451082e2ee88c4840b46c44e141c9879207220f7c543231507261ea800900da1d240e481ef03ef07dc5ba90c313e907de8c090c310e507c68c082cc83df1d240f78b1f15ea0db44e041ef8e9246c44da8b2313850726004806d0e92061c2a081a1aa9a103a0c3c3e3163101b6004806d030e06841e787ff039107b658e8b691635072631888670b7a17ac2c18afd0eca47842f68b0304fa13f4569923f161106d60ce85be8343061c0048b15218618c20c3c009030e35f4069c0d3030d067e57d8ae5070226fa0c3cb150bba289208ac5cf233a035e992932302ea066a069d1b1137d02a60048b1480db002406580a900da35f43a485bd1622127458940cd8e92206a062c749018a0d9c8c08b75144103168d889ba80db31ec586954d00d902a606580090d2e01cc1e7882a80e71ffc587406d8e92)) (q (ReplayFast.packedGroup 6 0x197471d82ca81ef03dc5ca47d38fa62832411c45d1c1a491a410c147048109b6204860b04da207e34693f685370a7414d40dd824e037240dc13d2839205609e9416886310c498b481188624c6224ec2ab09391f5e311939887c7107c3eb40e18562038209fc13f07c514be15f852e874f10241d344178812105a208c409082110d62628434900f0a8c57047fd846255623f9c13d28311e363c694668faf071c41047d389fa285a204c7d7027a102434b440d8afa16144d444098fae1f4c206800908121fcc8f286a28fe742f455e47d78e9e1f4e09e87d70fe61f4a3ebc7fd0fe61f5c3f147fd87aa00243f989af06da0f2454647f38ffa04f43eb87f30fd5201600488468fff002454447fd8792002438087f3027a45d454443718d260b341c0852b06e11fde0048a428fe70f545cb87f28feb002454b47f38fae1fb600495071361104e16d84128fd7002456347e9801228f22c5ca450b1a162c9fe47e380122b323ebc7490fae1f7e09e86968faf0f543eb47ddaa0e26b23ebc7d70fb31d241fa47d78e92541c35947d5849e4aec86d44258376033c212888a8fa7002456242c58bd616342c582c48aa31544216807913451f0e8e68b3a8aa3073403a842c881f1c043848a94880f002455b43f580122b22161c0091481060e6778d75071e361a09ec7550f9600240c1874b15961d44564813d07ea1f0c004875115921c044d6917503a2071c1e491cd14f6016c7cf8abd0a862c9c161860523f204721fac0090e962b2c3a8841104122b2209ec0090e962b2c3a88ac90f9628fc1fa8551080e103c0048a6715921c0442792e7155604f459247cb80121f2c3a88ac88f9700243a58acb0f8b2c8c31847b9801220d23dbc009147511160048922880700244974367902613320f4cd171f4e0e447a941ad9bda3e5c1548f5083071ee400487550e96060c1b38acb03d24dd40d683f5801221344248a7b135a084e3da8a3e83d321843808b25035a1c7c0048a3f0aa2101c09ec00926ea26b40d9884b0a5217342ef88d52a2e084c55a86a503d204f40a0957a86cf1d2c004875515961ee438f83f50822060c004875514f61b9c1b38b6903fa0024427884b0b9a1d2c2ef91ed038e26b47cf8abd0a86216420187b687eb1d2c3dc87550012082456541838e961ee438f8755030611142088009109a21245658a7b15561c042e287c3147e0fd44d683cf16cd1f0e3808009248a08d48b98ab51cbe0742222c00915961c045558445147e154420392e714cd1546004951f152511160048acb0e02491455a88d51595060e3dc874b00121d5456582090305103e373800906cf462451f41838f721c7c208874b00121d5456586e70f8628fc0c185511359060e3dc871f082200243aa8a7b15561b9c3e18a3f0e962b2c380884f1096177c0e68f9f22ea2af40e885430b9645cc0e385f306ce4814222871b03050d9e20c81c70dce002454f840f0a120d9a3e1c74b0012462456547bb9c0637941c58e2a8f6b1ed41fa47b98ea20f2e004834f8eaa2b2209ec48f23fe132c1e594c3069e18dc09e86630ae648ba3dbc0090dce2b2c08a8ab48f670df420247ad9bda3e4c2388f968f5704c409b8dc48f4f04d47264799826a392a3adc75b1caa04d4785478788e64f0410a4449894611223adc12f024e3aca278c11f294a0304278461b8c361d6a3bfc3bf0af51dee240898a8eef00244214763827e53ea3add09f1c5e11c484b469d808609e2219c1c125a110c621884330d391cee334873b0fa11d6600a92be8e8f34cc6bc82e919651cee38882008b2b16546bc47359cb23a942a68eae8ae315c470f8e95026a41ba391c3db07091c560a087148e3b0bf49eb456d8ada2be238ac0650442518a2b3c5671fd6387c15490708bb30884a8e45418a82176470f470f8c8e5512383c6090c164f2c148470584763ec2381c04300be038498780a48b0f12e484d42d585b60b521b2c58706c908de31182370cba494237fc0b905fa4af237ec3f12ad917662ec906e81cb03947c746f988e22bcc2bf46f7860e4a92379c46b0a791bbe0a68fb08dd705647d846e7801224da372c05d227916fe2df8b2e82ff054c7d840f585b603d2043c17f010d1b0e2cf89e08d7337c473281351f5919de95586c322ba492433b46b58b3a1f62359c00913591ab60048aaa8d53167c94246a78012294a34bc009158519f611e839e8cef1914279465f8662415a319c63b00a209e41a9827a8c57123c9c042e5a00a0b9482c461d80ca1dfa30dc61b213211cc716461b88da11bc71845db8bb6428214dc6430c52193c97f937c84a70a6c12946199df6393c1778ed08c2b0a34147801527c90a6e14d829d05463802303ced105ca3b8a2fec629055248c410a429ba00238c414d90348bbb42847ff82ef1d4d176e82982e51ffd10ee057812708750d961b28e948bb304bc77445d7802a003405345d5a22a1da4889458f868e0d0c49245718ae2163a2e4c343068e253a2e3c2db2411144e2f285128b8718241e992a48b8348f411745bf8b7e3b8c1928eda8b7f0c9c4a54571827204cc753443da72219bc339843c8a83150471781311bb903962b88ec081c3010c64e400381c2000c07245bd85c242422dbc02b00fd16560198cb28b2302fc38a458f9b9e04dc13745878b0e373c0948ddc8b0f04b40998e4e8b03) (ReplayFast.packedGroup 6 0x227e16d953a913b0b6c9554817902e041a44dc2db22f52266a818106912f527c083489585b650fa3e8c2db0fa1224e16d943c911f0b6c9a1488d85b64922441c2db251d215e16d933a90ab0b6c941485385b6502a3c5c2db0f15213616d910490930b6c87e47c785b61f1a169c2db05a520fe16d90de86270c4c0834315862a041a184c309020d0996132810684f70b6c13d430d861a041a182c305020d0c5e18b810686230c44083440b8816041a17ec2fd020d0c1e183810686170c2c083430f861e041a079c0f3020d0c06180810685ff0bfc08342fb85f6041a179c2f3020d0be617c810685ef0bdc08342f585ea041a075c0eb020d098e131810684ef0b6c13b427385b609ca1acc2db06b10d6e16d835a85a30b6c16846878d0e041a1aac355020d0d4e1a981068d271a4c083412185b60482350c2db0d4103f616d80fc85af0b6c16b43238646041a18ec31d020d1a5634a810684cf099c083468d8d1a041a18cc319020d1a6e16d869a882f0b6c20b435186a2041a073c0e7020d03b607681068fdf1fbc08347c58d2e1f143a883f48f8b084c1048725107e1f14359483f8e023e7c01283c916cd1f2e0e392048427002455e42098d2e1b9c31886b3001221244268acb0ea20fd43808209004a1f2c109420980122b2c3a8820907e91f2e92288d5156903c607881068e4b002456546318f960d8c2b1c6970c624b1c2b183d723b21a9a1b1c0090e4a2b2c51f874506c61b9c1fa81bb00121d2c561935d2a3642f455a8a9f28662af21b1c009079e55dc0e88a9307aa00941b183d724ae1a9a392c009147e1f1449b83cf03a21bec0048b2128862a4c3928ab48f8b20fc3e283f490a355fc013483f80121d445618735801242f4a9c951b157a2aac2ab8a9e87570eac05c80848a9b260c41f873505be3cd42a69050909f00244924843a1423ffc175906e8a031a0c9a9401380261402163c013058d01b6009806c906f004c8aa483380264cd2414c01310851f5600987d4884b004c21245138026144a2e0c0130b810da600983688693004c1a44073802601ca344c0130d1106c600981b09027004c409428580260a12413c0131e351ff600987fc9013004c9844805802648f23fcc01323711fc6009889a8387004c0e1477b8026498a3b2c01326cd1c7e00991328e37004c8f7470d8026436236bc01325351a46009870c8d03004c8e7461f802646aa2c4c0130e3515a600990da8a97004c86e450b8026187a013c013004d138e800856920e10d9e009836689174e8436d40878026078c04344818842031221bc13d0e561d5a217c74309c650221f0cb6d06410c6e0048a3682e705cc1f04251860e4412082c1050ef613fc2828c58820b31b4240850b1899020e34881068023020c0048851109600240088749172e2152041c74f1095008e0048850802300443bb401f879a0d7a008c74b0021006636b8320802304143bb8829001204f412580230022007c12880190636020c1e781a31e610c6e0048b230ea22142082c00910a9028e127824b28a64b74083408586363f740834025801229ea010c013049e4aea00dc00914f1004e2c487550026220c0048833100a160c24585ea8027004c40287550b11004e0098b970036002442b401b8e921622009c589020a10bc00480131822214a009c0090026152c47140138b12004c3a787f08027002441b80090026006c0128021010a142c3b2871f0026006c2c487f9014610bc4048077086e38f46f98681068e388a404c0090b1220cc3fcc105085e48423b2c71f00121fe238fc1050bc24fcc00980250042006c38f80090106214c591884f0e92215a38fc751100a1c7c0048808863f23cc18f81068c033fa47fb838f1e5d17be0dd857a8b13002442743038606487a16ec07d1f623df416e8f8e86430c849a38106895b124489284c8820f00243008589095a299c5c68107292912b62568a67292a2e32256c57d0b0a2234256899a820f041c2c28583133613b452e45898bde162453545ef8eca296c1e785ef13351d965918b888b131d245334107820e29744938b8b2a362992083cb8b14ca041c4939539217a297c446843f2422299a26fc701281d041e53084df14ca249c083858889bf2b645308927020e1aac26f86019716299226fc50509bd162649385050b1114061188601044647ba256ca61104e141428084ad124e1d9452e488d8012298a445c4790af522260048aa8910f0024552484b8012212a414c00910512216035877e90ff45cc1c2468182ca17cc47241a1834238fc3408e0290fb02fc95590df0b650e960bc83a490f716142c189a289131c0487d44578912115c4c541038206041c51c4873801229fa438c009133d12262448c430a123162433c86715290f761ee82d887ff023ca2042c78e3644cc01383ff06fa0b1a435c3251d75207e3058267103d0a961528a5090d309f45474867959a2c8454642a5958e2a2460789aa835b06b41528de705563d72431c17b0705200625b880090c3012413c4859851e0a3430980170705211e9d695609087025404581c3004e0ddc1e142a5835a0a9c1528df6907b1b349c59381274120ee26492cf099520d6176906e84d7005c135437588120dd2300c1bb04621802065c107019520c68b09293045920be1ed8422905b085c8cc482b8bca4ecc4e894588597))) (q (q (ReplayFast.packedGroup 6 0x6dc1d4800922da2a5c2058acd292a21a48f043ef870206dc004813d07de2b1a0ccc199004d0e06004813d07021d2456143818012544c3a489ad0e9204f42b1437586ea1d1420b4375882e0d9e3a78074850b00244d8401b881204f4142801a854b14c4a534285881200942048009050a1d244398b9714f90a16204874f004909de85e8a7684d31d240124235801229ba0e2c8a31ca2049c74d41c180122a420d8c63911ad041e23390e681d301d4007c24b0bca14ac00781b106aa1a4c3fd80f1050a05ac0e080e90112027440285d52226041c2fc90e68383003c29581b106aa03c40b5838104621fec142824b0bca07042eb9113014e201403090e6838306c434987fb21f2003c1c08231046a10fc0e080cd0b6a1d241e48009054a10342f541c1801e14ac0d8835501e205ac0458285049611a20d8c74f0a5606c41ab884d0382071496f885f0d8507160d88357109a1b54a5641c183620d5c426852b049607140e086d506cd03a6295824b002a007407480cd06ce05ac2e78268836314ac125800f082e09dc3a485e509360dd4323849103fa473491293b50eba18ac03582970d8e185c0d8848522260cfc8388e1f0df241b2248c52b001e09dc1ba824b0e920a1420b888f0c061242256c32720ad1246408904f20d643bc2de4375801e105c13b85bf0f161b24a56837191560f4c42642778a56003c142827706ea0dc21cbc39708032b145638b2315110e5e43d949505990dd6007852b0db6131c25984c51076105c2b64371857a05aa166cacd151a0db44d742858092010c0b542778a9a1b6a134c09d2225003e085800f0ba609a434984c703ae09dc110814d082e100213bc269001e131c295827706ae0af40b84277801e09a426386930c7214ac4628adc84d3003c2e782690ba6105c13b8141029a52b418f9113111a53da13bc269001e173c2958277098621348898357294d09de295800f0ba609a420b84cd02861b6c446839e84d3003c2e785d30b9a167c2ce810b021e092c1aa87fb01e2014431d9113004e09a413194f7112e08c411081a7019e09dc1e68009050a2b1485e8abe850b00242ef8009050a26c44ce84df13550a160048285158e21cca688ada850b1c047cf917514d909de12581eb0d5e132c1be9361063d09a6085810f04961fec0288027072e43e2007c5e504d212bc00785490382153413b835504521fec07885ad092243e4204831f26c20dd442d822106e2222c166427784d212bc007854d03f21524089852b049617944268277099a12b4304814102861b6c142871a8a9b18e413b8692895f042c087852b0496009c4098051099a1b5429582690496043c409810b004e014402187fb099a075c42a8409095e05c2265c41105f61eca142c7410d8d09a614283570226042c29586db0e9209a426586c70c1219142a685a70b8622ac45484cc8b87092c13285128a9b14ac11488ab0991132e085810f0cda19ac26542698226042c087824b0bca10241318269111a009c18f854903f2195c2e186c6895f05041108401a0d63a8c16f904e850b0af4087824b050a042c2e386930d0a0b54089852b06ae1a3c2f2854d0996169c2d784b3095e05c48cb82350801153612582850216171c349868505aa044c29583570d1e17942cc859f0b9a131c2e784c102e21006118821f0442105c20085cb004e013413492950fb624442a687490012219c2efc9a92a0e2aea2e5c6930c72003c1cb827a89971794707824b004e204c26545c78a561794971880f17021304257857325e90a1629583570d2618e412585df04f60a1404e92e3098a05ac0858468850b1a4c31c852b0bbe09ec1e885ad06ae092c2f282850af22014074810b02d6435c43285c70d92192a2e3c6930c7216c42d6859d0d0a092c3fc85c6850b1a4c31c85ad0d1e172c14286c911c1172e29585df0b6216b42d4859d0bca184c2e580e90216031c11783f30e7e0eba2efc5ad0b3a0124265c0510995172e125827b08d3009c1cbc3a3072e033a142c4691ef108263138471100d0546a6486a0819305b49e1816a80eb01d410485e700271d5c39280750412002485e8abd0b161a8c9b88a3f0302013c00989ad02a24c12009c0750dce212c1e7819904620a140dd8013200d01d639a80090e4a1a5c3a88ac90e022d9c3e286970bbe04f42e583c90012009431889ad024a0f3452980c9232e4c8c03a8e3721f238a41c68e008a6f002429b42db85b626da1f0c2db07c1235e16d913490fb0b6c9a2420385b621f2083c203020d06d616d81b491a7546408342c7858e041a40fc81f020d23369728106906f20dc08342298452041a400c801020d232e16d927084db09b4083437186e2041a463c2db298519de16d86768e1f0b6c387470785b61c1a39dc2db0e75231616d93c691870b6c9ea461585b618522adc2db0ab503ee16d80fa91830b6c92d45c385b6170a1c0c381020d0b3616681068d131a2408341d785b6075a452c2db114922ee16d8984904b209408348b785b62ca23c1c2db0f0522d616d92bc84030b6c100420b85b6082a459c2db11811ec616d87b08e170b6c38546bb85b61aea3f3c2db0fcd07260e48106904f209c08348b185b63af2457c2db2a411fee3fd8106915b0b6c5f840d585b6035213ac2db04e922ae16d921c91530b6c95248a785b64b82450c2db2a9d) (ReplayFast.packedGroup 6 0x8546e983291b9101c60f684af00e107661d084cb03b20f3c14641d9899601b41d081e103b2090c014843701920c5c186840900220194035818f042e0a2c7bc86e3104d085e064830d051e20ac3a4863f0852085c2fe82a71c41132e1eb83a1848610dc03680c9062e102400d83a105120a5c31483cd052a18fc2fe864f0f7a1e049be84ca85130044035806924020a2441386e30b46439a1d0c06d08121a0c20485c7048610dc180830d27420a4431f85fd1c2d090e014806d0082078c121806d03c60104014843706020c5c00d825d07420e34269858f0b260c9474545938c860a9c31481ed06561e243ce865108d60cb49348ef08b1f40b4194901a874310dc12e806d0052032418083170d920e8480f832920850e8615381e3008218a41d0937d064a3a4a1d0c6430f121e74195865108d649a41968f1284bb0c04186801b09a609741c6904b20fe0ccc814425da042419c1999044805310dc0368313061a006c014825d05520a742c783a10b26131c814838d2041164e6c4838d1aed163e14b87cf192a326c4c444d38d92032212ec02900da0c4c186801b04ba134c064869301060c0433a8411045600241c5ca5714960f7c52a425d805210dc314806d01921a34349808306020c5c1868409002210441c5863f0bfa193c3de825d0f024df46e544d38b86034a014c0c9086e0a9c36486d301061044314806d0d1a1a4c1808317061a1024008838b0c7e17f432787bd0f0242d40148009005a556c269825d03c628c41ec85010bca1f2a12ec2b7013a486412e44d382e205ac70b82210b85132e6ea838d1b99131e15b898889673dec1c68f8a895f04dc283894688b30024269425d8c521ef43c0825d26fa116474383251d1d116612e937d1d3110de00d8437071a0c3483e830120c6032419486c9216510de0648301061a419482683290d9242221f6c46d0c4e11621cbc0c9010610421bec1310256372a0e2c12f03890b2672881390f4d085e016893c83b72fa410b87e480db006c186831305920df41eb806d0012163a036c409002203241be874900360c4c1e7806d0852076a1bec0c906fa1d2400d831303d21b4c0ed8409001204f412080c90106104420c875307b2131c04e839687171a3441385890dc50df6189801b027a08ec0f442c98c020b2479b838d1e790b261c58b4683b716f42c940c9881204f406485e506fa0b243958437082246f4abb83cf23420f94440951501ee13bc0ed437d81920c043958411045610da164c0c90bca0c041898317061a1024008813d0e5610dc2088261234210740fe83ed0592184c2a3944528120de41be837f26d613941ec82c1101209047db42c98bca102409e82c90f86090410f814f022639fc3228daf0af50fb63958411019210dc20e91a106260c34204813d07da0b2412087c3028e044c73f864705821f3c35343ed89f60324395841103fa10dc20e840904c217941808313062e0c34008813d0c26151ca22940906f20df4138936b09ca0f6416082971012090425743b98eea42d2164c4090de24a7443f838283970edc42c40c98c6203220d6c13d005a132c3f440c98772102421b82610bc61cac20881ad0626006c09e823b03d20f941f69515019215e40bd838303965114a04806306fe485a0f4c1e90591032620483b907b20a5c09e823b086e09842f1872b08220c4c18b830d07ca54543a1857b0cc6191436091f9095613bc2758465019213e4160926d095f14dc3f243b9886e178c3958411035a0c4c00d813d079e0f3420d823b077212cc1f684af0e56104421b94850cc61c6420482610bc606b4008813d0af6234434486c10a1613ac31b851f0b6512ce00d83c3096626221dcc13d0476006c1dc83bf0592345c004802d1f4a28c2164cf151e5906b61808313062e0c34204813d035a175c0d386830c0608ec39584370822178c13094850836198c2e683b902ea0b2420245cd879a150c4c4813d21ce23443609433095613bc9a9816f031e1f3c2e6894c8c0706b420485d7034e150c09e85e5038e1cac21b8411234245cc8e6866311a24ce412045d7879e06b6189830d0bae078c0f0872b086e10448de83d7035a177e004802d1461175e3958409034e150c1ec868306020c4c1868011003604f420885d7086e178c115823b25b6034c98d82c100821c7c3e68741042d175e0d394512646173ca2245cd805a24f4a8d8ace89cb18ac14a40e3806e21dc3d487790012038a255c5e109c90dfe25d84aa82fb10241f6817d06fd170e09e85c28b970e4479245c787760f622e1c1e1047516f62de900d071e3fea2dec391071642122c9cf411e660e347a5458d8b1a0e347509087053640aa2c6ceb521620a6c81f45639eb63e8c1c68fc289bf16a4a8a8404899725042868afc898f0c3418b816a848b3d847ac8eb91bce09147ad44b399fa339c1c58d0c895f33f4234cce7072234920e8c74f0e8a01d20dbca3f005b06dc1e7802c836f11a43a481b703a111a609e81b70ffe00242c58a8e881b04f411d402d88d21034016813d081a124600489aa805b002409e874f0e922b1400d918f0b261634004813d0e422104422802d158d11a63ef840daa1610343a486b2881b00242c589b087df449431b86a08703002454041b780120e041f7858b036e295c20683d713611036a8983ee836f0fbc1c0858b06ea)) (q (ReplayFast.packedGroup 6 0x32ca063c39b042e092c18a839b008615cc23f843905f6031c0028007027a096c23481e5000e038a063c5ab0b4e1524045814b018e009a234c24101c510e61cd8439013602342fb8d12887315cc1cd847f1a260584937439b8ae6120a071ccaf1a42346c25280e2862b15cc18a830710ae120a18ac573090615cc23f815700fa2a2c1889487000a092c47d8d7906220c9c668407d8ae611a42938523062a0e6c21c887d0906027c120807c88730e6c18a85a70ae6166426888950086120a20ac00519660b7c6bc40e3995e346c6928ce70162038a1cdc4690a46149c2b983d50736120a18ac4690a4e169c2cc831509a20c2400385250a6e35e218ac49b08d6092c2a488370a2e023417e800506220c546d28d9d0c5a15143e48415087200c465045458cba19fa28bc31108d2148c29382411a250e6e120824b00860e6c28b86ff060e23ec0028d09064e330228bc5a70b3213440038d128737169c2cc807d09a20e6c68944698ae611fa03ec46900fa4b542048d1288d333f4689801b0dea11a203ec6ff00fa348227ace731cb60e3473143a7874e3cc401d446389e613d423186cf0d7d123694e88330e190ff637280a085a3181c77d4277913a0fcc07f401980320c62134c6690c721a8207fc89d113e03fc1684235824a03d2117c4bf151507ee2a48832831b02e416a410990ba199c04240ef824a2a2a054c4fd021240f201dc0250e92009400480a9001229fc01d858b146500ee0048025007629b40778a7904d229fc37d874f238e29f2077c755004900ee012800900761d2453f403b801200ec054c75514f100ee3998009007629d400d80cb125203bc53791cd22e604040a0814d021602a453980e9102e0ff419140ef8e12002428b803b80121d5453c8009038e03bc01d818d125100ee089822f218a07ec01d418d80120634a8d8a70831b071c004943304ed03be0e38009083e106453f823501de29c40c6848d14ea1c2439b86a50ab11236004841f083229fc2468234831b107c03a40ef883e1514004841f14fe106411a8709038e29e40c680ef0a2f235453a40efa52e0044004951b119224a453981130a2e123c113843325f603bc013418d801229e42c1841f14fe106411a87090bca004410e822111aa29d4a4a951b217a232453e892914ee29cc03a818d0a864db4247877a8a9b473441091728a8b1d5403a44d386a6207a265c5e11045131eaae8318895f4d6c042420980620822152c3570549122604d94ba861b1b841864249849a092218cd2dd063110de0248315098a03f21b4c24d06d110ae05f855a850f0a1c381432396860c8a200c6090c161b1c14443fd83ae4b721d0cccd0662352a1cbc125001215421c9c84d0a9a13321c5c049008615c21bed2dd0daa0c821bcc7fb2226205a18bc0e9102d0c4e87c887d10aa1332186c3f9075d0bae6998da505d635e2140c7931f2a3b1c0968df484d743341358280848f0714137824706fa376a180c009295d0b261328322838b071416442cf9c66387c1758e0085173e3c1c98e64851318e436d425d817e226c4294249816a01940134247848e228c137424791461eaa10bc2bd1149076e457816a83b318c435941b7827a002401687e90fee122452041899e323c9c7948e570c4602c440c82cb1e46126c88540c980361acc0c481b6806f006c09e8009005a28f44cb91790f6d001e10b81d9006e001c0648313061a102409e86c907ae08ec1e68247056e076c1248ff883b70c34189800703b210240648037027a0f5c10b823b062e0c041e68247056e1b2436982970d260a940ed4249a8d2047c24b87610eb1091e1608247052a184c324838302f61e52123c06b00d21e5210bc00903b200dc00380c901060c4c1868409002204f4208948d042e091c1bc91cd104e0a1c160814709b5091e09e84110bca1024a8a81ed101a56b40dd8545035d07b60f68243827a100210bc0c90106104401b948d027a45cc8b1840103db0b34a838871164626c20ecc037000e0324349808306260c3433a8409072e52340ec81ed10b2085c8b181f4842f002409e81f52b5a0e2c26d87ce83eb10241ec41ed81921a4c0038397006e52340ec800906260c3409e9173239a04040f68113028e07d41db87ce83eb292c5288a57015229320f6c13d03e9076620480370bbe001c1898317061a072c1a190791d2e3fb414d902480e30a84596406d88d6029a01bc00707ca0e5a014c46d006e189c0ec400780e200a4189800700da17942f193951a71001e0038071005203241808313081200442a38005104e191c2fd41d989420ff2036c00700e200a403680c90d1a1a4c1808313062e102436986c9098e262414b83d7079a0a2414a863f0c921214004921903b2085c0f68fe10652405a10bce831d0239f473c8e750c4a1b7c330842b04921d9a0f6c3ed1fbe0ca4808400780e200a4064830106260c5c1868d2d1a5e39dc7ed8fe9048e1b4c3648fef1fe23fd432086611fee189436f84c7131237fc14b8473026a1d9c32780070f821dbc2db41d99fc60ca480c407181921b24014830106260c3403881d91fb20c947f341d9865a0ca47e640719fb63f3c1998ff480530c4c21b830d04860764160813d005209743e782cf0c520324349831700361b4c364858d00e207b4327865512aa190c2398e1283db0c0418b87bd0f02) (q (ReplayFast.packedGroup 6 0x1cc0e8813d06aa0d443ab8411047607d420d813b81923c82068c5990b2e15ec2e78339095611dc2fc407d827a07441ba807d06aa1d5c039835103ea0094068813a82d304f427d8169005a01bc0e787d3137905362f183c30336262490085a927421d0a09dd19b006f006c016803701af1edc37682c281a310442f184090836035c0d3407d86ea0c1417a830b004a01cc0e8801b081204f411f813b0db20d4c3a4814d03d2158c03e81a70d062dcc068414d8812001c00d81cb0822177c99183db1ede069c0be81bd1e9e396c0a68f5c837b095c0de80b11cae0e4473941bd9f160e4478c417d9f8a39bc7af829b1ee504ee0398409027605f40de813b00e600941ba813d047e0c14185801b08120d7c15f80d9034e0344ac78562837b06f409d81d1027a1d5c0398025047e0dd4182830b000e006c24781ed09a2013c12184090e2e54ccaad91c8837b04ec09e8073004a08fc1ba8305003607b40de853d08ae158a0dec07306ea04f409d8305004a08fc0de8409034e1c4c0ba943284870d7c1e6848083db10240be41bd8036102409e81050a72158c0bec1790e2504ee1af8073027a009411f81d100360dd418281e90eae178c185800708120afc1e6951502fa104413083e5072a16cc09d8383281210bc8ff916f08ae05ee7e185cb1eb504ee2f1801d02f604ec8e49500829b188c058c0b109460b2a09dc7170bc615240bd85b32b2e13ac2bd40f783a204f43a086cf0ead034627a81351bde379c1c68dfa804b03dc3a4807303a200240f681d1027a10240048417000e10440fe80f70bca01cc00881c7079a15348b98419239a090409d814f029a042c08786db27420f0c1f58377063a009c07490f901a20c5401289a51496274c54c40a78aae112c053413b8282039c07685c0822b074420840f7801204f40e880730d2e1f741fa40878b56137a039c00903a200b403982c3079e28d45918a430e9228fa039c07303a20f3c1cd824280e70744208840300e607f40dd8409002208c40de917d2b5a0d241f2808680e7100c1e781d1082207f40dd8417000e1024008813d01ee1d5c03e95392a3604545578073154504565cb8115155a1fc455b40f78bca07442088409027a09843a4841d11021d0c873813b09de03da201c3d708050e6e3a4839a88070f3c0e890bd149e2a1c55f85bb10e90f0604c88a48507349c1c68d0e833b0afc1ac405980b21dac1414199833a06621d1c62d094a19fc883800280fb002403e43a182d6091c06c439b805a0d8a1cbc60505a90b2607682c8872b0f9494640c3818643ca1c2cfab1f6637c47d78f8f093a3b0203ec07d12750dbe0e183c286db002452843679c0238a41c68e36810300bc04093828457092c127808481ef03dc11543619066118a18ad4910db50346021839480f70e5c0688403001201ec21642e58e22228213ec6d90daa1772124c6ff0cf9085e1518f4c816724e4059893a83e70b9485441ab848206120d4c125114d060e05c80fc8297387c74a907320e23ba421d906c81f312bc071c66f0cc60212068c0091229031e02d8026816702cc2c58444816702cc00480d0816702cc2dd800901f224b2059c5e706dd01f605980c700fa04f4120917301b300b4222407d801224ac03e8009018e0db448a40c78012031c49c83cf01a32c8c49540c7879e006c004892b0df602cc205871100fa00b422281fd0e660cfc03a873928861a9449980d1126223242019489109e0d6412a827d018e475c9d982212049031e0dd81fd081200448b1958707ca1094458882b1f9d02ce208873306cd01f609e8009126900ce156835e804b02cc65b8cbb093e32e2002c005057201f2002c03303060094002884d057a0d8406c4005804a102401980510a86519c2d385490b32031c4698d7905fa00141938cd10492143a063c033004a1024131854328ce031c07880e2818f00940c180d8804b060c019814b0a86519c2d38599115643e415e80c706c2234c0d48213004a1bb465e8cad02661b9a0d4c5470a9233bc6c38d7900360e3c5f18d74830700cc02885430a920e8c0d5407d806621342a194670b4e15cc2cc878d04a201f20a5c0330296102487c82af0296102401990f907ae060c0a58033081222ac17d80050622001c2d3854328ce16645fd813d04820c9468041838a92150c0a584090066014445581a90356151c2058385060a060c00d41a98066150ca33814b081222ac18885a70b32001c5fd88d3060a43e400d80510a920f341eb9515035252d40c1414b8066150ca338573029622ac42683d1057a031c2428d130a4609020a5c0330a86519c12585a90b4e15242cc87ef029611f415e81f3042e234c11488fb0dfe20dc002805f06020e8210bc0330a86519c2d487ef07e907ce2a194670b4e15cc2cc878d060e133a0a5c0330a86519c2d3859906c2234c1fa40e38b9235e2063c5730a4e51b203ecbfb11a60d7a019c0c70746038c019807d0ae60c1c24181551515038e06380e3081235e2071c03301c600140638409049615cc1938cd111f6120a071c07d267d00ce2b98483018e00cc22d80d988121652019c0c700fa102406c82630a86038c0f98217197600cc059814b1b09085e1e08cb281c7038c063414b82c643aa071c4090ae903662d485990e6203642ba854303e62afc33d8da481b3150c2ba81f301b2) (ReplayFast.packedGroup 6 0xc423788c3033642943048621100e40dc1e3828e835b003c3aa819b07a2000209dc00f0eaa04ec04c819a8277001c021852b02fe0e4a001c263000e003c001835520e603c418f87fb0a561d5436d813b1df60cac9d190368277016c05f8123033613b42ea4003800e0d5483980f11d5614ac85081251c664b040158003214a1b6c2399389206e01641d486532121000e00382ab2149000600381cd0a56428424d8125027603c44128eab052e026471990a508e600043b687730012000a0d5c32d206d04ee00381cd0a56126c09288ab07820c4c84d94ad1c660a5c45e813a8337001c382418d87b6223a0c4c20f06c50616003934883030024524417da6a20b520bdc007047a0a2a0b9c0070ba2244c9c781b527c105a609a8448827b1b441af413b800e0124139813b055a04f40b488831df105a609e90e3000e0404784413d800e05647d7413b800e22ac84c92d5214a0124139829720e204f484f8169027605040a98ef90c3638c401881f726ee280a0b4c00725aa429483882e10dfe415209ec00725aa429483882e120aa04f437f414d800e3eba09ec00702b63eba09dc007009209ec305818d05b90456003839e81ef001c0c2401b800e006c07b811502330214082c78b0db503de082875504820d641e680f7022a001c01d8dad000e2e847da8f5509ce0e4430b94511e3d04563aa80070646041400381aa820b0f5c1ac401b800e13ec00d827d0645006e36c801a81ef0f4c1ac401b800e021405c82eb27ba230454588b301f60e9c25e83ab0e920c342d983f701ee0f2400d40ff800e2e8207bc3870c2e0b5a06cc0070f49035e0f08240818f00fc05a80c681a705541ac40d1857a1a7201ac0350771032611d80e9048103160178786816312e40258892810f007444e80ff107e07fc2d9407d8cd21a6a020c041201101ee15e88c480e73aa44f3907080a7001c7c7404d834e155c28040379cca2a9c7c7402d9f623e3c1768e64804b001c145401f8e2e228200dc84902e60b6a003c13d00e6009411d81d10036105c003401b83a2105c00d82fb062200dc1328267005a0af4157804d003e009403981d1081204f40588757079a01ec1ed882d0e82021c062805300f90316064818880a7178c2ae919b00a6167c06880ab15361f32058c01f006e006c15782fb016200b600d8037057a013400f802503a20dd41338265062205c406c83a10f22047c8b781ad00a61d24016404d803601cc1d2804c81631b34416404d803600dc157804c80fb059c0c780d8809b006c0268073081200dc00f802503a2004403e83cd0162105c13386832a664b6c41680c50ca61012062c5890c8a3de2058c41705f501f600d8037003e00940e8841305f60f3403dc4211f223dfc1928f6c803701cc204807b034e00dc1e6807b06ea001c00f802500e6006c204854301620c748a291470d0605d403e931b0036007c03d8375000e0c740398409228e034c01b8025058221b406284b3064e21aa062cf4d06563ae2058c01b01620fac1f380c48163102400d9195090101f61418cfe80f701ec00d81e903a210441f28f2100360e447de407b80f604541f28f5680f707a400d402d803600b406b81b6808340ec14c9078806f074420b840900e607d400f802503a2006c09e80370eae178c02084110476106c03d83bf039626240a681e90b560bec3e6407b827a08ec7b394710d6646c4a514041827a074401b875700e607d400f8025027a104411d841b1f2204f411d801b064a3dfc17d83eb018900de03981f50812007c0128749006e01ec2068041084e0ed41de83e70bbe02c403e8f97064a3e12058c01b08123d9c6808f711eee3da4153857b05560e3c7a68de91e2e0c4487c80430dca0ff45c8847b0c0a48449ff407d85420a746848ad11ea2010c37283fd172243e413c92110a621002020cfb91eda01047c8407b827a08ec6858d1f1a06010615085de806f102403981f5004a171c1df81cb006e26242bb840d0f2900de09e823b003610246928d0d071e0e34673825b19f9007e1ba807d0b2e166400f803706a6262201bc01f006e0acc1af403780fa0dd400f85990b2e0d444c4401f803e01cc012840d06ea0bd40038f871ee60ccc7e480f71f75007e03d8375060a0bd4185802500e6074409e841104760f6c01b8041057e3d3c7ae8623003e1b647ad80b11cb500de012813d00e60744208807d0b2e0dd417a830b06aa0d440a4875714d204140fa81ef006d0416204801103ea106c414404183a210441ed8025027a01cc11d807b00fa16642cb8375060a0bd4185801b057e007c36c83fd0bbe01040de8f6e803f01cc00f81f480f701f42cd8375060a0bd4185802500e60744204813b081a104430281a70d060f6c2e78555020a046436786d906aa17fc243824500f618bc6fa8dc7016237aa08cc07d027601cc012840d0812181434181a70b9e15540828375060a001c31e81d1082204f40c085b5061600443ab869703ea1c64a4286d706be048c0b485ec820b04f4012837506160d4c1a88119020a49ec7638e6b1bea049c06c413b83a210440398375060a00940be813d047e006c0f4840907ca05ec1ec83530275041609e84fb035a45bc082417b80e604f4012817d047e006c1ba830507b60bd4185801f0d9e1b641a9817b0bbe06f44ed8f4f06663d320bec375004a))))) (q (q (q (ReplayFast.packedGroup 6 0x415a03fc00700fe41cc000801b06b902be025888280ff001c02ac33b0646000c0d5800721221c547d84003800e3bec0018031865e41ca001c00700aa3bec018800280ab001c03f8e3300063bec06982b500a901fe00380031df6400c000807f06b22a2c14b849b015e0354852909b0c52190423890150afd02be0038efb0d4a000485094ff025e135c004893280ff001c018c2f702fd00be00088a68007001c77d900306460c84001800706460004017829721d500be003802f2136429432090030c523aac0188e3308e211d2018c0070646000401882b521d501ae00090ea8063001c02a402f800e42941918001005e38cc23e82bf06963ec2017c00700023aac0939003015e0c8c19b903705660d6422c4003800e093c77d8eab0d4a428409584d7000638cc85280292136001c02280011b4a369c15f81dd04d6252414e8803206d000e0038efb21423aac85286290c820aa423984748003001c0018efb005e01fc75580312006429431480dd023238cc02c8165214211ccaab87710f3a00049cc90a88003001c06e90a50062400c0018efb023238cc02b8125005e01640b290a1018a01fc190800100d619da06ec007214a00c4801802f05520372018c031005e000407482ad0d4d04ee0de909a81d3001c81b802f02760d44074413b805e000415c835a8233001c09d802e81d3001c01780031df600041ad82f30cbd00c6003802f0062037609d8e328063001c8528007052e000c77d802f054640dc886803120ad01fe00386eb005d015619b90368063001c19a8331215240dc3969090805f001c0018efb20e606d40038031005e40dc839800100aa0c7ca14806b8e82424202ac00700063bec26e84ac8063001c8399003010a0c8c3c590a5054e3ec400380031df604940a9815b1c66428402b80c4805f001c0018efb065641ca001c00700aa001c02c81411d56000c0a384cd000e428484d84a11c6611bc00084871869000e0038059028e0504001831f20e600bc01890a9065a40dc848822124060eb2018c02f00b2051c8b78007000200c2017c007000601640a083230002175401790a9006325cc848402f800e000c02c8141063e0c8c88a86b50baa41cc352832d206e0eb4110874301d100ae3a580748007001c3774001800e000408c8e330056426c03590a108de01fc83984870006050c75584a100122a62001c0070062000c017807f20e64e8485482910c2200ac03590a5213642840928efb09ae00a4755833509ce415a03fc06b005e00c4001833b091501ae003802b2136046471990a50db21b3483990a9093a3bec02ac14f1f6100be003802b21360464719803100ca3bec01790a50db21b3406e9072805f001c08c802f20e600ac00180071c66426c850846f214a121c1558180805f001c08c8e330056426c850846f0062019477d806b0006049419d83550d9e429424390a90fc2135c0148b4105520bc2015c007023238cc01880030002049401590a500aa0d54128814302ba400c77d90a1005e0aa4314805708e601fc3b8879d0ca218fc45b829080ab00c400180550336122a02ac007023241cc01580310002049402a806500d601a477d81ad000e38cc85290730556369c85081bd2006021408280c4837b439ca33419b800e14d4015417f866a415a015c00702fe00ac852417f800e000429891150db20c8a015c0070062000c0158efb27121b6c1aa884d0d760c82015c007023238cc85084731d5600ac0188003024a040402b816b06aa21348018321055218a4387807f093242a208cc0070062000c000812500be05fc0af815506aa05249d2816305224eb48ac8eab1df642a485290a10c12135c45683210f8e0b4c8b980292136114c885809b023105fe003817f02c23ec20bfc6db0062017c00193a08063001c81b80311c6605fc0cd907282ff001c81b80311c66052477d86cf066e42a2018c00700060004018817f08d606f484d9115214a11cc85086d90a6a0c8a0dec007024a08248524031800e00c4017802b2136400c755933f04a2415c192907282ff001c09290a5100e18948554003800e000c8524059800e3ec2001c00706ae0164191817f000506de15b90368007001c0018efb06ae01641918085017241cc0008e33036e04143c585312152127484d92730c160b520dbc00700063bec02b805920060d5c8398297024a031485081ad865e1b348544003800e0d5c02c800306450166003835720e606b418f8059055e40dc195832d1df622348544059800e0d5c83980591c660ac481b819b86563bec0a38fb080b3001c0d68eab0056099c1ab82c920e60a5c0008125055e429481b819b0656082402c8efb21360ea41969115212242a433c82a4835b001c1ab9073036e0bf482b8007055e06b20dbc00706ae0cfc83941ad864a40da0cdc00708d611c4229909a82331a7c0cd40dd893a42a2001c1411f61000600380012006000c719802f102e14ac850849b024a0464755832306420d5c8528473055218a4403903700121aec06e8efa8233001c00088170a5606b408c41b5865e42a20d6c007000638cc00090030a5642843678357028642a49598efb214a135c15480091499000e00380030277057c7d84003800e00040bf832280031d54007813b000600040cd413b800e003c29590a10eaa049409d8e33035a0c4c426909b295a) (ReplayFast.packedGroup 6 0x1c1be43fd800e210a1fdc00711310fde003881687c3001c1f043eb800e138a1f4c0070bb9028e00380a2858f001c16343e7800e134a1f2c00711990f660038800878f001c3a343c3800e159a1b2c00706c90f0600386b881cb001c07243bd800e21e2171c00705c50ee600387b0876b001c263431f800e0c7a1d5c0070f350ea60038fa8874b001c7ea43a1800e3cc2191c00706450e7e00383fa85a3001c168439b800e4ee21cac00727890e3e00393e8871b001c9ee438b800e4f8a1c3c00726ad0dd600384ae8633001c18c4363800e36b21a5c0071b190d260039176867f001c2a5433b800e3a1219cc0071fa10cd60038d348663001c6594321800e3aa218ec0071b450c560038da08627001c81a4311800e423a185c0071b3d0c160038ea485f7001c77a42f5800e422a179c00720a10bc6003906c85c3001c7d542dd800e40c216dc0071b390b5e003873085ab001c77b42d3800e4272165c00721450b2600390748567001c71a42a5800e429a14fc0071d590a6e0038fb28517001c81c4287800e4012141c0071cf509ee0038ffc84e7001c190426b800e3d5212dc0071c010216003808484b3001c78f4257800e3ce2129c0071af10946003906a848b001c8464243800e344a11fc007194108e60038d148447001c651420f800e41c2106c0071f690816003902283ff001c7f541f7800e41ba0fac007206507c60038ea683df001c6e741ed800e39920f4c0071c5d07760038eda839f001c7b541cd800e382a0dec0071be106de0038e94836b001c70f41ad800e3be20d5c0071c9d067600390588337001c8294191800e3b8a0c0c0071ef905fe003901c827b001c823413b800e3852098c0071bb904660038ec081d3001c77440e1800e20d475340dd800e3a8a06ac0071d520bb483840c5800e15b2059c00704a502060038fac80d7001c18c84bf0109016600385be80ab015400380590556160202cc00700b20a7c81a4059800e38c202ac0072046096470f4039800e4d3c8388299200100862d6926a8007001c71a8e2f1b9e196c39740018072008400180010e96002449d87512a1e24e201cc0071f6200840008241047a083c1b180090e921d3c018c0b3126900860038fb1000642a401080310d9a00041208189047900ce003804901e622340424031823200860038031004241cc85081371d5604c477d81391c663ec4998875500ea21b400380032152369410d873d03221d8a018c007004241cc85081391c663ec400084da805f1b44a954021800e008401c8efa8043001c0108eab0256049c8508e33000e000c85486d100020afc1af4021800e016400190a90a32415c0109037212202f41988efa8043001c00190a900024e947198021005e1b4401980311df6049c7558fb1000e000c85493a51c661b44000803300623bec02b9003214a18a409e829700aa09040e6808108d611c42c388e480ab13ec40a4031800e191c2b783e9064100be0038021000642a49d28e330c8e00046d28da7214204d40978eab1df63ec430e88d90f46083410781c706a600bca119490805f00041b182408053002454e4021800e000c85480010d9e0d72001c001000600a4017803100aa0082018c02f0052000c000803100ab0ab41ac4031800e01aa017c007206e00bc0744021800e41cc01480212142000c000813702620e2c75588831df500be014800106b20ae40014029800e0084850802f1d5600c4014813720e600e67d880bd212100a60038029206e03a4003800305e60312014c007006200bc75580210072000c352800100aa41cc15687a3276619242789091038e00a420f86ab12a500a600380212142429401c80030d4a00046d38949005248bc09d4055800e00c4017800106760c7ca8e909104423ec2018c00700063bec19a905705e600c2017c00700060c1c83982fd00a90086003802f20e606ac00380211c6600bc83980d5025a3bec02c80012122001c38a85d9063d0356003802f00d741cc001806b055e06aa035c0390002213a010c007005e41cc01080558652415a010c0070042015481b4021800e000c021802f20e600046d28da70562017c070832f1df600840dc880280ab001c19b9091040a3bea017c00300aa00bc1794055800e000c82b806b055a037201cc00700aa000c06a803905e6415a01cc0070071035614b800106b100e601c83351df50156003803900623bea01cc007007238cc00190a5054640dc0f890908073000c01c86a5000202d414b805b008602943b1851125e100e60038297000600046d28da700aa001c0018039000e000414b80432896016c6d28da720e60c7c01081b9100640dc15090a480ab1e8c14393b280730a5c000835905e60352001c007000601548394003807205fc017800282ff001c32090a48007001c8528007000638cc2fe9002828702fc11183f307b9046627d881a80ff012c465400380721b64003800300020d7c15a90370666159482b4039800e000c8018001214201fc719805b0232050c80782bf033a3d1c85280390c52190491487890f3a1944235846d014a011484d4143800e000c03f8e330646050c0db800701d1050e003855f027d04660038297200636946d390a5053a40dc3d193b30c921dfa074c32d20e50376199903680ff001c801807f000e428485286290471035681b80c58666)) (q (ReplayFast.packedGroup 6 0xc9409d407f8016041200dc01b00fe07dc09a81b680ff04e409981f0803706d40f4813703dd002e209836d000e0d4c053800b0052445400d800d00961b5400083e907c20b8c239818e8037445494c801a8017001c1a980a70062064403f83c1017a002c9648447023e55ac1ff821f0faa1b5413bc2b904e5002e13b800b001a04743aa9489048109dea3394e50035064696483ff0596001c1a980a70d9e06420eec277077106460188007062607740c8875a8597001c1a980a7151507760fa82cb0666066c19b879705a90646018812f026a07740d58333009651240c84313839a0acc19b8130831f000c12d41678da61d5a0aac167031e00c202ac44502aa0db418981530876056c003800521f207649c786db00aa191c1e49082888b0c4c0aa836d02a60f0a21dc85f07850c4e1b6815500a60c4c42f843886270554029836d062606f40ab81d90db6053415093a3039d0c4e0aa805306da0aae155814c82ab05640aa815d037a0db418981d906aa045400380b90096021c07e431390be09ac154814c8307060c04240d381a60c1a0d7c47105e100e601c81af062510e613582a7029910be04082e108da0532216c1f7041e11b417842d385660b4c23882a485bb073416e8471062510962988028880b10cc42843f986320e6c1e3873a87231214014438f86461a6418c408f811e00a2184c30909990df622e8028806300c419ac75503b100c610981d100610b46873845484e3002451c42138e92076603a874503b2084c35683f50b8a01d43a593050d2d084e03a874b04e20b442ab821285a342f434b427f87a600ea138c40d00e90956021875d100618249c78278833f140c27f84d70c82067c183830904aa378412cc62304fe1f243df864c84ab135c10bc1350355067e28184d70c82067c3148131042a0aa4980419f8a0600a427f84d709f6331410b8dd9198e067c1518297085a3b3a10bced71bb20c3c3cc420380122692100c0091571077e1ed837482fb1b6c446831e82f7093412581058f9e03fe160836c81eb22bc18c40cda6aa0aa410b4031801200c2043c0870b3e16ac2d285b1014e0334262868506e2080418c40cd814e1d243aa80cd064622ac19183d5019200b206bc78b0109033605380cd010a12e408240cd909a22ac25c80a70e921d5436d84dd022a0f4406440a7810e033402580b701ae029c42640d7810e033405b804b01ea021c06680b7009605541ab836d0b4a16ac21780b2819b1b5404386a90a56229a053c35701e9021e0538335014e03fc34780cd0daa0df41e9803b0e920f5c1e3839b0982021c06b830d26420e8207fc0ff11560f4c05340ff814e03342128322814f033442680a70a5612dc1ac8322814f033442680a701ae0d6436a837d113a133c1b685cf02f603fc38380f7016505ee1b692610f8e02ca07fc36d0daa2134171827d06fa1b3c1ac81250936115423580ff0076095400082870c46190432687c10f5e346420281490d7602ca07fc36d06fa1b541ac83c901ee185405940f782be03da06bc39b06460f1c13840a7819a1ad436a80cd0d6a168c2d4859d109a1d5418c80a704061f441fc83a702f6035cac3817c814f213406683190d6a168c2d4859d03ae080c3e8801502d605b41fc83a703be029c9a840cd8986131412c82d1019a0e44426838f02b220fc07f442f849a51640e18e40885b12142bc8e4087230b441ab84c3098a033412c8335071f20fc04242d186e20b4219ac3d311550b46262801a84b3131412c80050036096416880058a86001488942d1898a0bac0ac824284b3131425884c30b664e3c455838d05a24e3c455838d00960cd4871838e841b0834135839104b110961ab801a8137026c0144007800e0896243802883f7484428d845d090a011424681fb044a10c20fdd2110a361174242804523f207ec265409f813e00a2210c48f251600a220ecdd71d8a11c4764441b8da6001a20bc07906d910363a5840d00521d2434b85832929105633980c4881b1d143ec40298012103420a8028881b00242f3840d153d10563aa8a9e88270d5c1b6440d801200a43a78aa10b76103498289a2881b00243a48aa30e9e2a8459183cf15050fbe2c180092a36525449c436d8012104c52b836d081a10545918a5486db105400483ef06da0f3c4cc950714a910563a786a688271d2435343ef8eaa1a9a1cbc1f7036a11bc178433988e20c8212ec03f00860c8a0d7c039040a0a9c19c417d8b3a0c6419186690e9e1d2418683a7035e465c0be41af8e9e0c643a4830d06460e9c2d8859d0cd20f1c1cd83ef009e0e5c1e987d1010e20fc13b825d035e069400a80a72581104637083a687bf219c2088aa907be2b1a208d507172e26c2206c009148d0386176820f064614c488a82f101c2002454c8471036a058401640e18646126c251840d263a038400042d182b208e20f9c2d10802135c0f9423d847a00da206c4a505da0bc2003c0070c3500660038018806f001c01b402d800e00b2124c0070491102e0038414870b001c1c2414b800e052a039c00700e508ae003822a86cf001c1b340f9800e03e2175c00705d509f6003827c8813001c4ab43a7800e0e9a071c00701c50de60038378880b001c30c41f3800e07ca084c0070211100e0038540859f001c1674401800e176a18bc007062d0976003825c86fb) (ReplayFast.packedGroup 6 0x57c06c40738d9e0d54039910d0006057c0a4829b039e0cdc08c407386aa015436a807281070d5436a805506ae2134039c0f7000501561ab805480670c9c1948f028037014c15581bc8007000c0ec400f824a0d72001c003000e1b64007400380e6003c0198359003609dc039800f00660d6414b803100360004041889d01561b64367827d015e0bbc0538002815f0a0c09a825a81570a5c15680ce814f00c436c86cf019e0c840f8847300fe00a43b084a68107003c019835c80ff04bc10b402b83d200ac16a40738066003c03980a706b901ce5458033801e07641ab8055001e07641ab884d014e006c1398073006602cc041407383b2003c1ab836d0a86003c0ec8357109a006c1ca8273016655cc30a40338f8e1c1c885401b80360762015c12f024e07c200dc6d5001f003c00d802b0096131421a86371ba2150c54588bb116e03f418180b7017601fc01980730aee117c07a82750aaa015405e82af074e0edc14a407f82421e0c348817280e7003c00d802b098a2a2c21a880f00a900ce369801a805700ac019405780122aca019c007003608bc007401b8066003c02b80490036220a019c07300fe003c02b811f005200cc00d803101ca02ac29285230492062412040ab80362a2c007407f8066006c00784b9151501ce00d83410061015e00d80310682021400780730f160b24019801b01620bc40ff80b9059e0e341758001151603ec46084bd0856095c0748057023e0fac1e181d30fad01ce00781230067006c018800f080601cc5458883006614443854073801e006c0188403016a00a403988b507f901ce00d80730062003c20180b5027222d416740738062100c00780af072d006e0ec801b010e00aa00dc0730db6003c06b801b00e6001c42688ab052e033c36d83ff07924892039c1d90a5614c400dc00f0036012c88a81828057076400dc00f000e05140ad86cd0709003e007801b000201fc01580ab005201cc0ec94ad01c20ce418240ab80560544243402b801e00ac09d80738036003c0b5817d03b100ae00d8323222a021c015801b0646445488985cf11564754016840d0191006e00d8319015605fc9f8817f0052006c039811f018211c406a417f81560546007813b8a62076206ac1ef05be04ea060c30505be0bca055c00f02d6006c18c863908161024051800700a222ac06a911528ce1b7405580f502a21a8c3b28681018205ca0a8c01b06320354003884d052e048415780ce81eb1674332869102a103560038063810e076200dc00f03b6006c00780d5097612dc293802900c6224407a873b063a0c2c238822281eb08fc16d84710629018e007801b00c603541e380f50eae19a425d839b03b903d625d83f881ab006c09093590e520fe2031c5290ea2048200dc00f0da6018a007c03100360354007817f03220d9407a88af081200dc0c0872703360dfa0c0c03102fe003c00d86d301ea0d9445783190c7200dc05181b10eae231c30f86590e8503d627d85f30fe6007e09981ec801f00c406a836500360c7c05f802d0be6003c07a87570cb2007a007c31f01aa00c41b2801b0a2a129c007401f80620d9418f888d017e007c3a140f58ba60b9416b40d5806205fc0c88365003603d418f81d101aa00b444680bf0be614e429e8757003e1d0c2c891f881ab03d4191831f000200c40bf83650036003c06a84a70a36061a007c00f000205fc04182a301a903d6018836501ea00c40bf81910302063c090419184a604cc19841818062006c31c817f09f60d940c08409031e3d8c3949125032206dc59c87f30337086c11e4191806204cc0f6821b0be608f20c7c6d30035061e0149115023e11c40998304830300c400d86d326b105fe1a681b4827b14940144123820a057445340cf8016020c06786d90a6214ac02a82c1222a056c09140cf80161b640678104824700a4085c1bd029a11c417040cf8106002c36c80cf09721494014810b023f06d40d7820e8217033c041800b0972149401482dd0d9a0cb416940cf8106002c36686d9290e033c102828b065205fa067c11f064a0cb40ce408380161b4c36686d909f60c8c041803106ca003c067810b00a61fcc32c8250821704cc196829e819f06d419682b2810704942958531222a00a416e82d301060cb40da4083865a083c10482f080ff06d417681ee801f073410281330675002e003800b00fe02f4007806306e20c62031c16b115e05f2007c00700161d5403f80bd001e05ac0b880a306da0b0431d8051222a4b2436e83ff00c61b6c18f80bf27221e3c1634063800e002c3aa807f017a003c1b682c1222a0ffc36e92c904c6014431d816b02e2028c33a86c90106549c4138063019e042c1eb823a823f04f419982c8819f1b740c3812304420b1c8f38221019e1b841bd874300120f7a031c1e10eca068c0bc86050ea60cfc8d3800906de0f7a007c36d010e0724349831f02d602fc1fb800f02e2018c1bc823b091213b4a604063810e0fdc00780510c761a4c1d885cf0ed244a411481230b42018c16840bd800e02f404380f0817b0154160933f00b201541608141267e014c0e78325030101fe00580070062100c00d804b016a01fc12580bd222a4b24ab58186817b001c00d8403016a10dc000849b010e0bf405e811f041e08140fb82370279047e09c81f5064a066a05ec1b5039a))) (q (q (ReplayFast.packedGroup 6 0x3bc052806109ed04ae0d6864104b103fe0ec83530a0613fc07f81590eaa04aa0acc30705ee33846718f0f1db23b9c311865d0cfe1f2488087bf042a064c6f18ee10263093402f93ad037e4eba095c50500121aac3a48ac681ff0bdc7888f0d1dca067c1998f0100e23b7a077c50d0eaa015a06dc1ef025604c2069c003057e05c2007c15901a61d2400740d382b203bc06d817103a203fc0d787570db21b54367800301a6082c04f840129fe07cc0a1c50d00ad03fe07f8158826703ec1c840ff8eaa003a06dc4e1000502f61ed83e4816f1a8c0be401f84be02dc11b836d037a03fc00f80db017a07640998d091a1600b4132826702aa0c7c05f8f971f22050c0a88269a29604720a1cd091a164c442a984b5095214540a1939a84bf076436980b680fb18e403e82fe826704cc1968e5c81b702dc0aa80db0751007e05b8137003d04e625b8552803f0554032823706da03fc0de80b7063e00b405f826704ca076408e851502a2154c00f87ac81ff02dc0aa802506460c6405f80ff0d9601941f2811d0a7e45cc14a86090c260c8c8d08319046e0db409c816707a61c9c1a4803b226e0d8a09cc3230da652743a8838e81ff08dc07f41378da6076205bc081026e02dc09c803084b73d847e3829d1ee900a62bc802884af08340bc836284ab02740184251822605ba0dfc1bf0fb5092604284c50631091e11b836c826f371c6f68031026e37d205bc0b70061090605c9396837f00fc0df81c30142039a11fc3bb075108f6140816e847305e40f18399117108de02984390037006c11b8297275a0efc1218188846f014c0e782a1029908ce00483a284631b6c0ec41c18472090c3bf40f783b2032419a81c12a0e03da117d50f019108b604a808b0ad107ee3a681d88197032c0ec40f783f603da114c6e50af6029409342238db206c20fbc1f703b1087e0e8800a843b068c1124219834607620cac19503b1085e0cd81d8833b06740ec41fb83f60f3c1c042118d260762104c5070101081602a81d883cf026c0f341fb83b21d3c3a4800b16461fd20fcc09b02dd07de0a8837d005107d61a981d883e303ec01441e180a6058421641dd86fa13da0edc37d0721049609289f2814b049405241d3824a1bca0bfc12502fd028609280a0839b049429c411d824a04720e4c12504bd06c6092835e835f04941204171824a0d62018c171006105b60b6803082df05bc0184135826a00c2097c12f0061025604a803083471094018409d813a00c2045c08b0061026e04d803081e303c4018419d8a5600c20cdc5210061053e0a7803082b7056c018416582ca00c20acc159006105060a0803082bb057401841958a6600c20b0c1610061058e0b1803082af055c0184093812600c20c8c351006102260448030821f043c0184111822200c2089c1130061039e073803081db03b4018415382a600c20c7c231006102460488030821b04340184147828e00c202ac055006106261588254830f377c11241838bc60772066c06f019900162cc80048107012c041418184d20bfa03ec1d100f9034e15d80d2814b11ac052417f88d614ea0bec46b089d05ce235845482d711ac228402988fe00a20afc4470051054628d8028829311f40144145887e00a209dc443005104d62938028825f14740144095812a00a2093c4790051048e23b8028813b02740144121888200a2045c08b005102360468028812f025c01440fd88c200a207dc45f005103de00489a081eb00244d340e980122a12072c009155d0386004883881bf0a5c42340d9907a50a206bc3c9007503564058290819714b40144099813200c2064c74f001502f605e8f9a818f091c060c16b006102f66fc81331ce102ee106803a816f37b43c881351cc100162d38005099102c670d846d08e63862057d06120be11bc70e40ab890e0e5c01440a7860a09ec17482f08047086401140838972442a011c21b043a15a2010c50d0a122222005c00907ea002c3a487e280170fd40588021080e002c4ac8a8c80430fd405582c300162a340118021155a2c843588a950afa07f43f88abe80430084a9c803080430fd439980ab0586002c01180550ffa0b32005c3f50e921f8c3aa8ac50016162c161400b87ea029c011800b080e07ec1fa800b080e008405391730eaa2b1401480af01060fba057c3f50eaa029c562830100a60fd402a83ee80430084206400b814e45cc01183f5015e002c3f1840f11a9020e1eb808280170a5c8b981c70a9e49dc20f86c90d9a1b3c46f81f9045a0c7c07c80c7055e002a057c4d5038e0fd4053836d015e065405b87e30a9e107c1f186cf10622b4205bc0af00620fd406580b18eaa2b12057c0a707ea01541808052814f0fd405380ab058608cc56287d90fc608c401880cb080e42f4a9c951b157e2ab406f802881570d3c3ec87e30b162b12010c6b70042275a053c0a7069e2b1410982cc814f0f2c053823b048215348e6814f000647340898407021e040420c81c7158a02ac3f19485081a0eac1d286a506ee1f549778aad0886121a055c73309b22b2418b8aac814f0f2c11d82410526020e54a89af158a1614162808300aa0fd2041cac501061f8c3ab8317155a13642038113082a2382041ca950fc61a941084071856e1ba2020c04100e24d2a039c39f058d01561aa86d50db201540418073000e) (ReplayFast.packedGroup 6 0x17bc0d7402f816e0db4011802f096e50b4084412f803203542f084b7016e008c067836d271a04bca1680ba825f4e3409180bb0a864e342aa83d3010700ec12b87a10e25012e06a84b70c6e008c00c81230292033c0258083061e150c097401187a60042097c5e1020a21bc9cb877f002a125c27c40d5896e008c36981cc81933b346fc812d1f3502de01180190292033c14b80b7019e00640a4812303b20a5c36c8c95009e0e746c08d2d0552326a05bc2230f9d008e06480190292008c06780b7019a0db2064c0190192150c05b81a30246013c2f18074819302dc0118019026a048c0e0828d01920a3a05bc3d30032052406781910582008c0d1812f026a00ec05b820d00760d8c1eb9146816f0c64191815510ba18dc8789385075a01941c791730e2207f414a89130c264b640ac83a0809f1dfca2c40238032068c067813503a205e200cc0cf0032008c0ad8165064604e402783d9016e033c00c802302b605940ab402f87ae06ba011c0cf00460f6419a8019035e1b641eb81b08047008c19a81d302fa1a340e44023866a033c011804b0896074c36c815680470cd401181cb03a5008e09c815d00320cd406784b9096a12a4139824f0a8606bc9c681bb005e05ac06a80230db206c41e881d104c21d5a06ad38d002a1b1406a416b8bca0fcc926402f849e06bc2a1938d0bca02fc10d83dd0b66081c38b83b3005e009c06ac6d901a9058e0f281ae82af1b4c19140198032042606780bb03b20db436c823681770f4c05d40b7864618dc05b81ac81ab074c0bf81172869033606681bc8033035400c804f03b204e406781cb01ce015419140d5809e12d42aa816a8033013c09c833501aa00640ae86d903a5006602780d50aa6183409c8019019e076402a819b0646055c082810907160edca284109819e0154082804f0aa6183c04281090c1205ac2a1820702c62214a2c83d707a60f342fa40d5809e04e400c8335019e12e425483d9033a1b640bf85e104e606c406a820707a6556a06ac1b106c609fa00cc0cf009e04e419a80d5003212e4139824f05b21b14305867102e6150c0ee817f239205dcab48027106650d20eec04f01aa072e09c81c98db2057200cc1d30aa64e5c9d3801882bb033c1ec81c881ab013c09c80cf01aa12e40ae8553274e02120b1c68106c600ea06ac04f0272033c19182730322058c16c836d0c1618440b981d10a86350406a80b2827318dc09c41c9864602140258240838b02fc0e1c05b023906b62a9804b071d05e60ad8165064618dc1c740cf82f206b487c8297055e033c0ec41ad82f218ec0684023a71a179401185b282a305440ec41a78a2a07620bcc3d5066a074413181d900160f243a481790fda1faa0bcc00b02f22e5c248417980160db460795070ffd05d611d823681af0db40ec8755016306bc11b40af844a02c405740c78e7e108c2d1859d0b6216a41ee80b90ce24d8439f81750182031c0e281d1061a0d9c06b4175879a1cfc0ba874f28bd05d62d1859d0b6216a41ee867126c21cfc21381c7044e0074006874f075e05d420883c9117d05d61e48278800300040d582fb0cb608ca004c0091b0505a60048168806b002401a414b8012052a0a2c00907d9040e0048102820f002455840d380122aea034c009108901460048840809b05440ed404986a6099c191401783b201340f880d30b32165c024875500d2182402886f7074e18442738055119e050c20080f306a6072c00b836c81a701243aa80690c12014437b804d074e015446784c901a6169c2d080f306a60db40e581f10286005e00b80a50341005e309801708ce51e41c14069809a012402a800703e20afc0d6404d80a20124304804b00d201340d3817301f6078c1c8404d80a2021c024806906a60db402a8755119e00ec0a2814300f20dcc0f1804c80d3021c1a9836d009601544678755007601a40a2814300f207743dd852f020e0292034c6330c1205cc1d380fb0d9e072c32540518092015446787550076182426680870c660d4c028806907420db48ce81cb0c9603ec0b9814324c20682034c051009213343198273010e0d4c35480550c22070c16c804f0076004403480270a9205e40ba834b045215ec1b3841701f501a6304861308ce192c02f81cb00d20e2c1b481730721070e266801d092623d471240518d9e01263098609002208c40f586450092133419181c9010e0144002821502e6173c26783fb0b42124c2bd8513038610a443183bc80931d5430482310c8e00ec1058049010a0b041eb878b01e206bc10681f384720d8a024c6090eaa233c11886470416004432288a9000a012407880eb042a050c0f94215857a0e42105c86100720db20e4c1c9099907ce28981efa71a02020eec0090bca4e6c0818cd88287140c0a141c9a1f20c8a0dfc1af010106b60f181c8833f06bc00f41938db207620acc3f1069104ae09e81d8812f025c0954131813a091a095c08d004d03be04c8246819318243c2406183b21d541a3806101de3bbc187812b1e21018627d81d900c207743aa800900ae040c1b680c90b7621d4074877d172e0802077c1d90eaa1a9427d81d900c207740ac830f05ee03bc66f8cdd1dca0ccc0988ede82b3076427d82310d26221a095c1d906a603bc787815908e601846f140ef83b204ac286805725660082030c4fb007e)) (q (ReplayFast.packedGroup 6 0x1405b81f5010a0844266833500aa005c1b6938d00324e6c0a181031d96330c75c8ec91d9a33047248169053a375c75d8127009d00660078211000a004c05b808504e60154078922f017e007a00bc00f0422001400980b703ea1aa4266833500aa005ca7f8143027600640258163044d006602a8013000a006200bc00f0026001405b81f506da084404284cd00aa005c0ae84210ed2045c3d1801b089a0294059401b801e004c00280b703ea0db41088085099a05cc02280b2802f003c1088005002602dc0428273017e0cd402a8143038a04740338390800b0cd4007800500aa00ac0a1802301d6070c00b8211045603cc00d80b1035e0db404788370866040c08c401b8386027c046809706da06e400d81e5080900ae00b802b00ea008c02a802d06da0af413f83d7035e07cc05d402d8bc20d14058801b04a606ec1e781e50af613bc91c4023802e003c015802d019e12c41248105004601d401780d88047005c007802d019e08440158249020a03e4323939301c612c426180050456004c07580f300aa1b1c0a18741024201cc08a806500d6008a017c64700260f34272402d802e004c02a8347015500160098017001e0844015805503de06fc01e8005005a033c13780ab025a061c1108080805b03e4082802d07ae4ed2002c013002e003c108802b007a01540df800501c600bc0f183a6800b003c067803d002601540f78211002e06fc07580f304562014015874100a600b400292390ec6016c15e80a503ed00160098055001e07bc108801701d603cc1158805007a0bf4002818904420162029c3cf105d00f600982448057004c00b8231001e0842012c1e50209007e232853e802f0cd40078307002601540fa836d002e06bc00f813f019a18740ae87a2803f015400b81af003e08fc012401f801e015400b81af010e004c04081f506da0c1c00f94ff028600948fd8133051d00960078055002e06bc0438013010207d41b6830f060e126c066825b00c2135c07f401f827e4ecc0664017801e07d41b6830f060e004c04383cf07aa005c147801f09d202ca00fc00f03ea0f3c009830f07aa005c1478213010e0db4183805529fe007c0dd923903ca02ca00fd3d90852040c761400f80aa007c0b8801300c6003c00382bb056a0cd40098055093606bc0e782e104d610bc01e814c801f007c02a806302e2004c003809f001e0254266400f8026018c00f800f085d007e0098063003e089401281e5003e004c0318225004a027c1234025804a0cd402a81af00a500961a08054803f01541a0801300c610b200cc02b00fe036a009c05500260db40958079003e0d140da8013003e00640f28246803f004c00f401980260154111801301ae0152009c33507ae004c012805f007604ac0798055035e00640928683057a083200cc055035e04ac00c810a80bf004c25f802503ea08ac09581a701e603ac00c805504c60f4402f807d0192009c08e81af0866040c20e40c9858206bc3d68065083a0cbc064405f8026009402a83d1035e03cc0fa812b024a017c02d807d1ff100660128018818f0f6c06381d882bf08bc0ec404d809a07620aec8cf03b1056610e81d882af0f6ca2641558836076207cc3db01f103de14481d880e701cc07b414983b20f6c1f3414583b20f6c136413d87b61c7209cc3db087904d60f581d8825f0f6c9b0412987b64e42091c82703b104563fc80f6821349540ec40f1a566076206ec3db0fa103568e680f681970f6c3af40b987b61b12050c68703b1025636a81d8810f1b3c0ec407d8d9a076203dc6c903b101d635b81d880d707f407b405d87b60b62024c68d03b100de1ed8426805b106407b401ba7a608da009c05503b204f401280130d2a01241b680790a2a006c1a28e69063e07140da401b804a004c34a801b03260c8a00dc01b00aa07643aa81af0db207941b2401b80260094133836d0036007e36c81b100a9004e0d38013004a01540ec86930db20c7c00f81c50232014c09481ec80270cd41098013066a015401286930db20c7c00c818b0a2a4e342f2802d017e09a2016c33500aa06bc1eb8025066a01540d786930db20c8c1ea827904ba0d92012c0550352000c016804300aa0cd40b18024805b074403587e706460f1c25d866903060cd40b34025805a01ac3f38024805b017401b86d30059017602a8235017212fc08a4037805a01f401b4055833a081410980750142015402e8087099a1a2c001807b0129024e21680dd062209140a282f481230244049817506d90176349805c80ab028402a8205016f084402e40a782ea08ec12a836c810b033c1844055810a015405b835a810b02840ec8755010e13340538319010a087401481d70fa22274457883b0116026c00e85cf034a032c11d816c81971f541f883a6814f07640508087010a087404e83928143076407880870006054c053805506da028419e80aa8143015405040b7813a000a053c42f0139017602e84cc8143054c1234095830a029c2368386810b025409d82248107119408884f280bb033c191404b80ba06ec0504023a71a08f200cc0110032032a008c023016e00441b681f502b900be04283f106e9004600c81490046035405b836d005e057c0088543009604bc2f08123019e042404183d1033e0be49b585128107150c2f0803b041a155404141098a86) (q (ReplayFast.packedGroup 6 0x2400081f703b60114006809f037d00361098001068e000c19a8777001207bc0058057021200342f2804b0af500362a485a706c235fa005c00304260cd400b87ea8013000c10983350fd600240a880108013000c10983350fd600040e8800b0e02001c24880770929001e0018213066a1fac0e8800b16460032001c015000a0004109953901c900061098009000e040419a800f0fd2004c00483350002006400180070fd600440888777021a009c90380d303a20f54005811b00750066000820501de001c0048335001e1fa40808013aa121242001c00f066a0814048800f000e000c10b93ee800700041028031000603b2007c009066a001c3f581130021001e0048007066a1faa003c009001e0cd43bb80070023005c02b40078002081410b800702da00fc2188011044e16bc041400f843e002419a87e900a201a41028013092205d43da800e8027000400483350e02081446a8057042e05bc102800101dd002600280090026221c07280178d56057a009c005001203940098101022615ac18d4013800a085c00487b9000208140b6816f007e01bc11b836d013a026404485830406004418d81b303a9004621884048013004410b8001040a08dc040836d0a0e0022008c013002209c41008017020215aa00bc8c9002d004e0008013042e08240038001040a04c2009c013002216e400080e10402232400b80b5021e4c1407a81bb03ce011c0cc8027020e065c01d811b043d005e10c8001040a04c40b74013840a00044648219026200c2008c01300220072009c4fd0b72004c08085e90ac2523a009c8c90002081410c81f8800f0004102821704a1000600381d10016004c0008213172e0a12000c0050002001c0e8800b031e084c214801b003203941008217002e141c1224019800e084c0c781d10016000400d8019003e03a44648016803f0744591800a8033001400381d1001616ec44380190bd5006ea8880050fee02a407240018026001c109801b000200740c7801f01521fda00fc00700361364000401d89b20a12000c013000200740c780d5022603d200ec81d000d006e0028213000e005407240198b06005e04d804c802b07445cb800a8027001c008c1d12a0e002a007c27f06d9001e19a8006801302740264007800e08ec004800d879e1ffa004c00704261fac8e287e8800f084c0e887eb00161c0400391750ffd001e00082130fd60744005870101aa044c46a805680030814000800302a605840a38007063e01ec062400781ba06341184001800a0814000800702a60c8c18c8157001a01240048613001e154c04e836d275e00e2007c205000e0584004800102a60c641918157001e0094008860507320e2413f86e306da031c0204011800a0004003820502a60c8c0b083190012003c2a3815703a210441d38011271e030c2f8851e80230c8c18c8157003a1bf401c836d01260272004c2050002001c0a983230632055c00e80a300121c8c45f83a6801f184c15b93ae800f001c000800f0c2e151c309860d040a077c009814101da01ec002820503be4b3c08280110d7a154c2bc857701fa0b9c7204011840a05640558033015d001e000820502b604dc19140018002033c00380cf00220064109809d008608140b0824b02a6051c04d808b00520054118944f066a026c053822d079220ba00ac20500f6005400b831e8033004404e804304961824309800904f1005e33786c706fa04e200ac20503f61d042b480a680230044109815302c2033c1028093006e063c0688043029203dc1da806d002a02e2008c043028e092c102800904c6184c30b875d03ca01b400a805d00b1000606781610432056c0a7813700fa0b4c1028001065e047a007c00f032a00440ad8219040a0554191400f840a05ec00380cf002e0284091800f025e4b3c060401781f208c2009c0bd0181003e00380cf020a0c6432486bc80130024102816102a60c7c18c812304c6033c1b681f106860782004c205028a003c004866f026a142c32380b9001a00540b0801304c6033c0f2806d03e1004e0a98161040a0514002803906da02741e28553105e024a004c005001e051c0a98161040a051411881d10246055c0c0800d015a004c1c48205002e00643148009036e0cbc0d5401983fe0cbc1968ed300e23b3a00bc205028a0e2400c801b1fea3b64195801680370a9c31480091d3d0066002836d013a154c1438629006a3ac42368eb2802f0a9c7ec80712015004e1c48013013a03ec1b68019002e41ec195904100e242b200cd38f1daa336c77682991dba1dfc06f4017865e083a009c0050aa6004c107832f0549004e76a8f051ca618d4004400f80260814007836d04c6005c118815b0645005e102836b259e04dc060400f801e0a5c1e480ca801f0814082813d019e0bfc0ac8231029e003a009c205017204a4073807d0181003e0a582d305ba0cac0004005800a003c00980b7010e005c00782110026001405b81f5066a01541b681ef037e006403c801f24c202943cf801a803f004c0f4401b8376003c1088005002602dc04282730d5201540e281e5044d00660098055066a005c0f7800f042206fc0dd85e5000a02dc0fa836d010a09cc354842100360e440e28019044d006e0078013000a02dc0fa8085042213342b981271c82068200cc01303ca0e4200bc00f0026) (ReplayFast.packedGroup 2 0x28001066a00240018021000e06fa001c00304260cd43f5800b003e1ffa005c3cf066a000c00082130fd6002c8c487e88017001419a8003001a1ffc00081af1112002c27f805706fa17840e382430af5003619a80030426007c3f5400b866a000c005805706fa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31734 : (runProg 6 (evenMask 217) (s31734,get4 s31734 0) p31734).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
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
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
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
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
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
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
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
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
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
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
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
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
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
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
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
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  intro h16 h23 h30 h31 h32 h56 h64 h78 h87 h92 h96 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u160 := (R (R u32 (R (R (R (R Z1648 u16 16) u28 28) u30 30) u31 31) 32) u64 64)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u123 := (R u128 (R u124 (R u92 Z3085 92) 124) 128)
  have u122 := (R u128 (R u124 (R u92 Z3091 92) 124) 128)
  have u116 := (R u128 (R u124 (R u92 Z3096 92) 124) 128)
  have u108 := (R u128 (R u124 (R u92 Z3097 92) 124) 128)
  have u206 := (R u160 Z3614 160)
  have u208 := (R u160 Z3615 160)
  have u210 := (R u160 Z3616 160)
  have u212 := (R u160 Z3617 160)
  have u215 := (R u160 Z3619 160)
  have u216 := (R u215 Z3620 215)
  have u164 := (R Z3660 u216 216)
  have u166 := (R Z3679 u216 216)
  have u167 := (R Z3688 u216 216)
  have u170 := (R Z3715 u216 216)
  have u173 := (R Z3741 u216 216)
  have u176 := (R Z3764 u216 216)
  have u211 := (R u212 Z3830 212)
  have u209 := (R u210 Z3861 210)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3879 u216 216)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3886 u216 216)
  have u136 := (R Z3395 u211 211)
  have u140 := (R Z3434 u209 209)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have good : Claims4 f s31734 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4074,(R (R Z7456 u30 30) u116 116),(R u1 Z3 1)⟩,⟨(R u109 Z664 109),Z5011,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1516,Z5693,Z1516,Z1516⟩,⟨(R u49 Z2499 49),(R Z6784 u30 30),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z165,Z4438,(R (R Z7697 u30 30) u31 31),Z165⟩,⟨(R u23 Z954 23),(R Z5127 u78 78),(R u23 Z954 23),(R u23 Z954 23)⟩,⟨(R Z1885 u108 108),(R Z5859 u56 56),(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨Z2759,Z6943,Z2759,Z2759⟩⟩,⟨⟨Z300,Z4704,Z300,Z300⟩,⟨Z1130,Z5284,Z1130,Z1130⟩,⟨Z2054,(R Z6238 u16 16),Z2054,Z2054⟩,⟨(R u45 Z3108 45),(R Z7148 u31 31),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z459,Z4888,Z459,Z459⟩,⟨Z1302,Z5479,Z1302,Z1302⟩,⟨(R u43 Z2246 43),(R Z6474 u116 116),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3489,(R Z7325 u16 16),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4120,Z7501,(R u65 Z30 65)⟩,⟨Z758,Z5045,Z758,Z758⟩,⟨(R (R Z1619 u87 87) u96 96),(R Z5739 u56 56),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,⟨Z2522,(R Z6821 u31 31),Z2522,Z2522⟩⟩,⟨⟨Z188,(R Z4500 u56 56),(R Z7783 u30 30),Z188⟩,⟨Z996,(R Z5163 u78 78),Z996,Z996⟩,⟨Z1956,(R Z5994 u30 30),Z1956,Z1956⟩,⟨Z2785,Z6986,Z2785,Z2785⟩⟩,⟨⟨(R Z351 u87 87),Z4750,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1146,Z5315,Z1146,Z1146⟩,⟨Z2085,(R Z6278 u16 16),Z2085,Z2085⟩,⟨(R (R (R Z3181 u30 30) u64 64) u190 190),(R (R Z7180 u16 16) u31 31),(R (R (R Z3181 u30 30) u64 64) u190 190),(R (R (R Z3181 u30 30) u64 64) u190 190)⟩⟩,⟨⟨Z505,(R Z4910 u78 78),Z505,Z505⟩,⟨(R u92 Z1345 92),(R Z5594 u56 56),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u109 Z2319 109),(R (R Z6582 u30 30) u116 116),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3633,(R (R Z7345 u16 16) u31 31),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4169 u78 78),(R Z7558 u116 116),(R u65 Z63 65)⟩,⟨(R (R Z829 u78 78) u96 96),(R Z5071 u78 78),(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨Z1769,Z5806,Z1769,Z1769⟩,⟨(R u49 Z2576 49),Z6870,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4596,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1038 u116 116),(R Z5182 u78 78),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1986,(R Z6106 u16 16),Z1986,Z1986⟩,⟨(R Z2836 u87 87),(R (R Z7059 u16 16) u30 30),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z381,(R Z4780 u56 56),Z381,Z381⟩,⟨(R u23 Z1204 23),Z5383,(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6332 u116 116),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u128 Z3246 128),(R Z7240 u31 31),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u107 Z551 107),Z4935,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1397,Z5631,Z1397,Z1397⟩,⟨(R u45 Z2335 45),(R (R Z6682 u116 116) u122 122),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3799,(R (R Z7383 u16 16) u116 116),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4228,(R Z7618 u116 116),(R u65 Z118 65)⟩,⟨Z908,(R Z5095 u78 78),Z908,Z908⟩,⟨(R u107 Z1819 107),(R Z5834 u56 56),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2694 49),(R Z6920 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z271,Z4656,Z271,Z271⟩,⟨Z1099,Z5240,Z1099,Z1099⟩,⟨(R Z2022 u167 167),Z6158,(R Z2022 u167 167),(R Z2022 u167 167)⟩,⟨(R u113 Z2937 113),Z7092,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z397,Z4843,Z397,Z397⟩,⟨(R Z1253 u96 96),Z5417,(R Z1253 u96 96),(R Z1253 u96 96)⟩,⟨(R u43 Z2212 43),Z6406,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3324,(R Z7304 u16 16),Z3324,Z3324⟩⟩,⟨⟨(R u92 Z603 92),Z4964,(R u92 Z603 92),(R u92 Z603 92)⟩,⟨(R (R Z1491 u30 30) u157 157),Z5658,(R (R Z1491 u30 30) u157 157),(R (R Z1491 u30 30) u157 157)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6744,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3868,Z7417,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4088,(R (R Z7463 u31 31) u116 116),(R u1 Z18 1)⟩,⟨(R (R (R Z694 u16 16) u30 30) u142 142),Z5027,(R (R (R Z694 u16 16) u30 30) u142 142),(R (R (R Z694 u16 16) u30 30) u142 142)⟩,⟨Z1552,(R Z5698 u56 56),Z1552,Z1552⟩,⟨(R u113 Z2506 113),Z6794,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z173,Z4451,(R Z7724 u116 116),Z173⟩,⟨Z972,(R Z5133 u78 78),Z972,Z972⟩,⟨Z1890,Z5868,Z1890,Z1890⟩,⟨Z2770,Z6959,Z2770,Z2770⟩⟩,⟨⟨(R u23 Z320 23),Z4708,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1134,(R Z5294 u56 56),Z1134,Z1134⟩,⟨Z2062,(R Z6246 u16 16),Z2062,Z2062⟩,⟨(R u45 Z3121 45),(R Z7158 u116 116),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z471,Z4893,Z471,Z471⟩,⟨Z1307,Z5492,Z1307,Z1307⟩,⟨(R u45 Z2299 45),(R Z6488 u122 122),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3496,(R Z7329 u16 16),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z35,(R Z4138 u78 78),(R Z7510 u122 122),Z35⟩,⟨Z773,Z5050,Z773,Z773⟩,⟨(R (R Z1623 u87 87) u96 96),Z5745,(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,⟨(R u49 Z2526 49),(R Z6830 u30 30),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z192,Z4512,(R Z7791 u30 30),Z192⟩,⟨Z1005,(R Z5167 u78 78),Z1005,Z1005⟩,⟨Z1970,(R Z6012 u116 116),Z1970,Z1970⟩,⟨(R u23 Z2805 23),(R (R Z7004 u30 30) u116 116),(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨Z356,(R Z4755 u78 78),Z356,Z356⟩,⟨(R u23 Z1152 23),Z5326,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2090,Z6294,Z2090,Z2090⟩,⟨(R u128 Z3198 128),(R Z7184 u16 16),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨Z509,(R Z4915 u78 78),Z509,Z509⟩,⟨Z1360,Z5603,Z1360,Z1360⟩,⟨(R u109 Z2323 109),(R Z6590 u30 30),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3641,(R (R (R Z7362 u16 16) u30 30) u31 31),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4173 u56 56) u78 78),Z7574,(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z5079 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1774,(R Z5813 u56 56),Z1774,Z1774⟩,⟨(R u113 Z2617 113),(R Z6885 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z247,Z4614,Z247,Z247⟩,⟨(R u23 Z1057 23),(R (R Z5188 u56 56) u78 78),(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨Z1990,Z6114,Z1990,Z1990⟩,⟨(R u128 Z2868 128),(R (R Z7063 u16 16) u116 116),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨Z385,Z4792,Z385,Z385⟩,⟨(R u32 Z1212 32),Z5395,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6350,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u128 (R u124 Z3295 124) 128),(R (R Z7263 u30 30) u122 122),(R u128 (R u124 Z3295 124) 128),(R u128 (R u124 Z3295 124) 128)⟩⟩,⟨⟨(R u107 Z558 107),Z4946,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u124 (R u92 Z1443 92) 124),Z5638,(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨(R u45 Z2339 45),Z6718,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3813,(R Z7392 u16 16),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4240 u56 56),(R Z7641 u122 122),(R u65 Z128 65)⟩,⟨Z923,(R Z5100 u78 78),Z923,Z923⟩,⟨Z1833,Z5841,Z1833,Z1833⟩,⟨(R u113 Z2714 113),(R Z6925 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z277,Z4675,Z277,Z277⟩,⟨Z1107,Z5249,Z1107,Z1107⟩,⟨Z2032,Z6174,Z2032,Z2032⟩,⟨Z2963,(R Z7109 u30 30),Z2963,Z2963⟩⟩,⟨⟨Z401,Z4848,Z401,Z401⟩,⟨Z1267,(R Z5439 u56 56),Z1267,Z1267⟩,⟨(R u43 Z2218 43),Z6422,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z3328,(R Z7309 u16 16),Z3328,Z3328⟩⟩,⟨⟨Z618,Z4986,Z618,Z618⟩,⟨Z1496,(R Z5676 u56 56),Z1496,Z1496⟩,⟨(R (R Z2457 u16 16) u176 176),(R Z6765 u16 16),(R (R Z2457 u16 16) u176 176),(R (R Z2457 u16 16) u176 176)⟩,⟨Z4004,Z7423,Z4004,Z4004⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4101,Z7471,(R u65 Z22 65)⟩,⟨(R (R Z746 u16 16) u143 143),Z5035,(R (R Z746 u16 16) u143 143),(R (R Z746 u16 16) u143 143)⟩,⟨(R (R Z1568 u78 78) u96 96),(R Z5704 u56 56),(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,⟨(R u113 Z2511 113),(R Z6801 u116 116),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z178,Z4492,(R (R Z7772 u30 30) u31 31),Z178⟩,⟨(R Z985 u87 87),(R Z5143 u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u109 Z1924 109),(R Z5966 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2775,Z6967,Z2775,Z2775⟩⟩,⟨⟨Z333,(R Z4720 u56 56),Z333,Z333⟩,⟨Z1138,Z5301,Z1138,Z1138⟩,⟨Z2076,(R (R Z6257 u16 16) u30 30),Z2076,Z2076⟩,⟨(R u109 Z3141 109),Z7167,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨Z483,(R Z4899 u56 56),Z483,Z483⟩,⟨Z1327,Z5501,Z1327,Z1327⟩,⟨(R u45 Z2310 45),Z6510,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3522,(R (R Z7335 u16 16) u31 31),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4148 u78 78),(R Z7532 u30 30),(R u1 Z39 1)⟩,⟨Z808,(R Z5057 u78 78),Z808,Z808⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5752,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2530 49),(R (R Z6851 u30 30) u116 116),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z200 1),Z4536,(R (R Z7835 u116 116) u122 122),(R u1 Z200 1)⟩,⟨Z1018,(R Z5172 u78 78),Z1018,Z1018⟩,⟨Z1976,Z6050,Z1976,Z1976⟩,⟨Z2816,Z7019,Z2816,Z2816⟩⟩,⟨⟨Z363,(R Z4760 u78 78),Z363,Z363⟩,⟨(R u23 Z1160 23),Z5347,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2094,Z6306,Z2094,Z2094⟩,⟨(R Z3209 u122 122),(R Z7193 u30 30),(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨(R u43 Z516 43),(R Z4920 u78 78),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R (R Z1384 u28 28) u155 155),Z5617,(R (R Z1384 u28 28) u155 155),(R (R Z1384 u28 28) u155 155)⟩,⟨(R u109 Z2327 109),(R (R Z6610 u31 31) u116 116),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3756,(R (R Z7366 u16 16) u30 30),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4182 u78 78),(R Z7598 u30 30),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5083 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1779,Z5823,Z1779,Z1779⟩,⟨(R Z2651 u56 56),Z6895,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z261,Z4624,Z261,Z261⟩,⟨(R Z1089 u87 87),Z5202,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1994,(R Z6134 u30 30),Z1994,Z1994⟩,⟨Z2876,(R Z7073 u30 30),Z2876,Z2876⟩⟩,⟨⟨Z389,Z4797,Z389,Z389⟩,⟨Z1239,(R Z5404 u56 56),Z1239,Z1239⟩,⟨(R Z2178 u170 170),(R Z6370 u31 31),(R Z2178 u170 170),(R Z2178 u170 170)⟩,⟨(R u128 (R u124 Z3302 124) 128),(R Z7295 u16 16),(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩,⟨⟨(R (R Z587 u16 16) u140 140),Z4953,(R (R Z587 u16 16) u140 140),(R (R Z587 u16 16) u140 140)⟩,⟨(R u92 Z1453 92),(R Z5643 u56 56),(R u92 Z1453 92),(R u92 Z1453 92)⟩,⟨(R u109 Z2361 109),Z6725,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3823,(R Z7402 u30 30),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z146,Z4294,(R (R Z7655 u30 30) u116 116),Z146⟩,⟨Z929,(R Z5118 u78 78),Z929,Z929⟩,⟨Z1853,Z5846,Z1853,Z1853⟩,⟨(R u113 Z2725 113),(R Z6929 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z289,(R Z4680 u56 56),Z289,Z289⟩,⟨(R (R Z1121 u30 30) u150 150),Z5253,(R (R Z1121 u30 30) u150 150),(R (R Z1121 u30 30) u150 150)⟩,⟨Z2043,Z6190,Z2043,Z2043⟩,⟨(R Z2968 u60 60),Z7125,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z405,Z4858,Z405,Z405⟩,⟨Z1279,Z5449,Z1279,Z1279⟩,⟨(R u43 Z2224 43),Z6438,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3359,(R (R Z7315 u16 16) u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u45 Z628 45),Z4997,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1503,(R Z5683 u56 56),Z1503,Z1503⟩,⟨(R u128 Z2477 128),(R (R Z6770 u16 16) u30 30),(R u128 Z2477 128),(R u128 Z2477 128)⟩,⟨Z4044,(R Z7429 u116 116),Z4044,Z4044⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4108 u56 56),(R Z7480 u116 116),(R u65 Z26 65)⟩,⟨Z751,Z5040,Z751,Z751⟩,⟨Z1610,(R Z5728 u56 56),Z1610,Z1610⟩,⟨(R u113 Z2516 113),Z6811,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z184,Z4496,(R (R Z7777 u30 30) u116 116),Z184⟩,⟨Z990,(R Z5157 u78 78),Z990,Z990⟩,⟨Z1939,Z5978,Z1939,Z1939⟩,⟨Z2781,Z6975,Z2781,Z2781⟩⟩,⟨⟨(R Z347 u87 87),Z4745,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1142,Z5306,Z1142,Z1142⟩,⟨Z2080,(R (R Z6264 u16 16) u31 31),Z2080,Z2080⟩,⟨(R u109 Z3150 109),(R Z7175 u16 16),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z489,(R Z4905 u78 78),Z489,Z489⟩,⟨(R u92 Z1336 92),Z5587,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u109 Z2314 109),(R Z6526 u122 122),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3560,(R Z7339 u16 16),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4162 u78 78),(R Z7536 u30 30),(R u1 Z43 1)⟩,⟨(R (R Z824 u78 78) u96 96),(R Z5066 u78 78),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨Z1754,Z5795,Z1754,Z1754⟩,⟨(R u113 Z2555 113),(R Z6857 u31 31),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4548,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u92 Z1026 92),(R Z5177 u78 78),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1982,Z6078,Z1982,Z1982⟩,⟨Z2827,(R Z7053 u16 16),Z2827,Z2827⟩⟩,⟨⟨Z372,(R Z4766 u78 78),Z372,Z372⟩,⟨(R (R (R u23 Z1173 23) u31 31) u151 151),(R Z5359 u56 56),(R (R (R u23 Z1173 23) u31 31) u151 151),(R (R (R u23 Z1173 23) u31 31) u151 151)⟩,⟨Z2099,(R Z6320 u31 31),Z2099,Z2099⟩,⟨(R (R (R Z3236 u31 31) u64 64) u191 191),(R Z7229 u30 30),(R (R (R Z3236 u31 31) u64 64) u191 191),(R (R (R Z3236 u31 31) u64 64) u191 191)⟩⟩,⟨⟨(R u107 Z542 107),Z4929,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u92 Z1389 92),Z5626,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u45 Z2331 45),Z6638,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3774,(R (R (R Z7372 u16 16) u31 31) u116 116),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4206,(R Z7602 u30 30),(R u1 Z91 1)⟩,⟨Z904,(R Z5089 u78 78),Z904,Z904⟩,⟨Z1784,(R Z5828 u56 56),Z1784,Z1784⟩,⟨Z2681,(R Z6908 u30 30),Z2681,Z2681⟩⟩,⟨⟨Z267,(R Z4636 u56 56),Z267,Z267⟩,⟨(R Z1094 u87 87),Z5216,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R Z2017 u167 167),Z6148,(R Z2017 u167 167),(R Z2017 u167 167)⟩,⟨(R u128 Z2886 128),Z7079,(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩,⟨⟨Z393,Z4811,Z393,Z393⟩,⟨(R (R Z1248 u87 87) u96 96),Z5410,(R (R Z1248 u87 87) u96 96),(R (R Z1248 u87 87) u96 96)⟩,⟨(R Z2203 u108 108),Z6386,(R Z2203 u108 108),(R Z2203 u108 108)⟩,⟨Z3317,(R Z7300 u16 16),Z3317,Z3317⟩⟩,⟨⟨(R u92 Z594 92),Z4959,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R (R u92 Z1460 92) u96 96),(R Z5649 u56 56),(R (R u92 Z1460 92) u96 96),(R (R u92 Z1460 92) u96 96)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6733,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3848,Z7408,Z3848,Z3848⟩⟩⟩,⟨⟨⟨Z160,Z4350,(R (R Z7662 u31 31) u116 116),Z160⟩,⟨Z933,(R Z5122 u78 78),Z933,Z933⟩,⟨Z1867,(R Z5853 u56 56),Z1867,Z1867⟩,⟨Z2743,Z6935,Z2743,Z2743⟩⟩,⟨⟨Z296,(R Z4695 u56 56),Z296,Z296⟩,⟨Z1125,Z5262,Z1125,Z1125⟩,⟨Z2048,Z6222,Z2048,Z2048⟩,⟨(R u43 Z3016 43),(R (R Z7140 u30 30) u116 116),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u65 Z440 65),Z4878,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1293,Z5473,Z1293,Z1293⟩,⟨(R u107 Z2239 107),(R Z6458 u30 30),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3380,(R Z7320 u16 16),Z3380,Z3380⟩⟩,⟨⟨(R u109 Z657 109),Z5006,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1510,Z5688,Z1510,Z1510⟩,⟨(R u49 Z2491 49),(R Z6776 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z4052 u78 78),(R Z7435 u30 30),(R Z4052 u78 78),(R Z4052 u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4076,(R Z7457 u30 30),(R u1 Z4 1)⟩,⟨(R Z665 u78 78),Z5022,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1517,(R Z5694 u56 56),Z1517,Z1517⟩,⟨(R u49 Z2500 49),Z6787,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z166,Z4444,(R (R Z7703 u30 30) u122 122),Z166⟩,⟨Z960,(R Z5129 u78 78),Z960,Z960⟩,⟨(R (R Z1887 u108 108) u116 116),Z5862,(R (R Z1887 u108 108) u116 116),(R (R Z1887 u108 108) u116 116)⟩,⟨(R Z2760 u56 56),(R Z6944 u122 122),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R u23 Z308 23),Z4705,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1131,(R Z5288 u56 56),Z1131,Z1131⟩,⟨Z2056,(R Z6240 u16 16),Z2056,Z2056⟩,⟨(R u45 Z3113 45),Z7152,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z460,Z4889,Z460,Z460⟩,⟨Z1304,Z5482,Z1304,Z1304⟩,⟨(R u43 Z2247 43),(R Z6476 u116 116),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3491,(R Z7326 u16 16),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4124 u78 78),(R Z7503 u30 30),(R u65 Z31 65)⟩,⟨Z764,Z5046,Z764,Z764⟩,⟨(R (R Z1620 u87 87) u96 96),Z5741,(R (R Z1620 u87 87) u96 96),(R (R Z1620 u87 87) u96 96)⟩,⟨(R u49 Z2523 49),Z6822,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z189,Z4506,(R Z7784 u30 30),Z189⟩,⟨Z999,(R Z5164 u78 78),Z999,Z999⟩,⟨Z1959,(R Z5996 u30 30),Z1959,Z1959⟩,⟨Z2786,(R (R Z7001 u30 30) u31 31),Z2786,Z2786⟩⟩,⟨⟨(R Z352 u87 87),(R Z4751 u78 78),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1147,Z5322,Z1147,Z1147⟩,⟨Z2086,(R Z6282 u16 16),Z2086,Z2086⟩,⟨(R (R (R Z3182 u30 30) u64 64) u190 190),(R Z7181 u16 16),(R (R (R Z3182 u30 30) u64 64) u190 190),(R (R (R Z3182 u30 30) u64 64) u190 190)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4912 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u92 Z1347 92),Z5596,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u109 Z2320 109),(R (R Z6584 u30 30) u116 116),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3635,(R Z7347 u16 16),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4170 u78 78),(R Z7564 u122 122),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5072 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1770,(R Z5807 u56 56),Z1770,Z1770⟩,⟨(R u49 Z2579 49),Z6871,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z237 65),Z4598,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1042,(R (R Z5183 u56 56) u78 78),Z1042,Z1042⟩,⟨Z1987,(R Z6108 u16 16),Z1987,Z1987⟩,⟨(R Z2837 u87 87),(R (R Z7060 u16 16) u31 31),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z382,Z4782,Z382,Z382⟩,⟨(R u32 (R u23 Z1206 23) 32),Z5384,(R u32 (R u23 Z1206 23) 32),(R u32 (R u23 Z1206 23) 32)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6334,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z3263 u123 123),(R (R Z7257 u30 30) u31 31),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R u107 Z554 107),Z4936,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1412 u123 123),Z5633,(R Z1412 u123 123),(R Z1412 u123 123)⟩,⟨(R u45 Z2336 45),Z6690,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3800,(R (R Z7386 u16 16) u122 122),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4232,(R (R Z7625 u116 116) u122 122),(R u65 Z125 65)⟩,⟨Z920,(R Z5096 u78 78),Z920,Z920⟩,⟨(R u107 Z1827 107),Z5837,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2708 113),(R Z6921 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z272,Z4668,Z272,Z272⟩,⟨Z1101,Z5242,Z1101,Z1101⟩,⟨Z2025,Z6160,Z2025,Z2025⟩,⟨(R (R Z2942 u122 122) u123 123),(R Z7098 u30 30),(R (R Z2942 u122 122) u123 123),(R (R Z2942 u122 122) u123 123)⟩⟩,⟨⟨Z398,Z4844,Z398,Z398⟩,⟨Z1255,Z5431,Z1255,Z1255⟩,⟨(R u43 Z2213 43),(R Z6414 u30 30),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3325,(R (R Z7305 u16 16) u122 122),Z3325,Z3325⟩⟩,⟨⟨(R u92 Z605 92),Z4965,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R (R Z1492 u31 31) u157 157),(R Z5659 u56 56),(R (R Z1492 u31 31) u157 157),(R (R Z1492 u31 31) u157 157)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6745,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3976,(R Z7418 u116 116),Z3976,Z3976⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4092,(R Z7465 u31 31),(R u65 Z19 65)⟩,⟨(R (R (R Z695 u16 16) u30 30) u142 142),Z5028,(R (R (R Z695 u16 16) u30 30) u142 142),(R (R (R Z695 u16 16) u30 30) u142 142)⟩,⟨Z1554,Z5700,Z1554,Z1554⟩,⟨(R u113 Z2507 113),(R Z6797 u30 30),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z174,Z4466,(R (R Z7769 u30 30) u31 31),Z174⟩,⟨Z982,(R (R Z5134 u56 56) u78 78),Z982,Z982⟩,⟨(R u45 Z1892 45),(R Z5871 u56 56),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2772,Z6960,Z2772,Z2772⟩⟩,⟨⟨Z328,(R Z4716 u56 56),Z328,Z328⟩,⟨Z1135,Z5297,Z1135,Z1135⟩,⟨Z2064,(R Z6248 u16 16),Z2064,Z2064⟩,⟨(R u109 Z3134 109),Z7160,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z472,(R Z4894 u56 56),Z472,Z472⟩,⟨Z1315,(R Z5495 u56 56),Z1315,Z1315⟩,⟨(R u45 Z2300 45),(R Z6498 u30 30),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3498,(R (R Z7330 u16 16) u122 122),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4142 u78 78),Z7516,(R u1 Z36 1)⟩,⟨Z774,(R Z5052 u56 56),Z774,Z774⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5746,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2527 49),Z6833,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z193,Z4520,(R (R Z7792 u30 30) u122 122),Z193⟩,⟨Z1008,(R (R Z5168 u56 56) u78 78),Z1008,Z1008⟩,⟨Z1972,Z6014,Z1972,Z1972⟩,⟨(R u23 Z2807 23),(R Z7005 u30 30),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨Z357,(R Z4756 u78 78),Z357,Z357⟩,⟨(R u23 Z1154 23),Z5341,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2091,Z6298,Z2091,Z2091⟩,⟨(R u128 Z3199 128),(R Z7185 u16 16),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4916 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R (R Z1381 u28 28) u31 31) u155 155),(R Z5604 u56 56),(R (R (R Z1381 u28 28) u31 31) u155 155),(R (R (R Z1381 u28 28) u31 31) u155 155)⟩,⟨(R u109 Z2324 109),(R (R Z6594 u30 30) u122 122),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3690,(R (R Z7363 u16 16) u30 30),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4174 u56 56) u78 78),(R Z7576 u122 122),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5080 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1775,Z5816,Z1775,Z1775⟩,⟨(R (R Z2626 u116 116) u123 123),Z6886,(R (R Z2626 u116 116) u123 123),(R (R Z2626 u116 116) u123 123)⟩⟩,⟨⟨Z249,Z4616,Z249,Z249⟩,⟨Z1067,(R (R Z5189 u56 56) u78 78),Z1067,Z1067⟩,⟨Z1991,Z6118,Z1991,Z1991⟩,⟨Z2869,(R Z7064 u16 16),Z2869,Z2869⟩⟩,⟨⟨Z386,Z4793,Z386,Z386⟩,⟨Z1213,Z5396,Z1213,Z1213⟩,⟨Z2155,Z6354,Z2155,Z2155⟩,⟨(R u128 (R u124 Z3296 124) 128),(R (R Z7270 u31 31) u122 122),(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩,⟨⟨Z559,(R Z4948 u56 56),Z559,Z559⟩,⟨(R u92 Z1447 92),(R Z5639 u56 56),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u109 Z2356 109),Z6719,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3816,(R (R Z7393 u16 16) u122 122),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4246,(R (R Z7652 u30 30) u31 31),(R u65 Z130 65)⟩,⟨Z926,(R Z5101 u78 78),Z926,Z926⟩,⟨Z1837,Z5842,Z1837,Z1837⟩,⟨(R u113 Z2718 113),(R Z6926 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z283,Z4676,Z283,Z283⟩,⟨Z1108,Z5250,Z1108,Z1108⟩,⟨Z2034,Z6178,Z2034,Z2034⟩,⟨Z2964,Z7112,Z2964,Z2964⟩⟩,⟨⟨Z402,Z4854,Z402,Z402⟩,⟨Z1275,Z5442,Z1275,Z1275⟩,⟨(R u43 Z2221 43),Z6426,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z3351,(R (R Z7311 u16 16) u30 30),Z3351,Z3351⟩⟩,⟨⟨(R u45 Z622 45),(R Z4987 u56 56),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1497,Z5678,Z1497,Z1497⟩,⟨(R (R (R Z2458 u16 16) u64 64) u176 176),(R Z6766 u16 16),(R (R (R Z2458 u16 16) u64 64) u176 176),(R (R (R Z2458 u16 16) u64 64) u176 176)⟩,⟨Z4008,(R Z7425 u30 30),Z4008,Z4008⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4102,(R Z7474 u116 116),(R u65 Z23 65)⟩,⟨(R (R (R Z747 u16 16) u31 31) u143 143),Z5036,(R (R (R Z747 u16 16) u31 31) u143 143),(R (R (R Z747 u16 16) u31 31) u143 143)⟩,⟨(R (R Z1569 u78 78) u96 96),Z5707,(R (R Z1569 u78 78) u96 96),(R (R Z1569 u78 78) u96 96)⟩,⟨(R u113 Z2512 113),Z6803,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z179,Z4493,(R (R Z7773 u30 30) u31 31),Z179⟩,⟨Z986,(R (R Z5144 u56 56) u78 78),Z986,Z986⟩,⟨(R u109 Z1925 109),Z5970,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2776,(R Z6969 u122 122),Z2776,Z2776⟩⟩,⟨⟨Z335,Z4732,Z335,Z335⟩,⟨Z1139,Z5302,Z1139,Z1139⟩,⟨Z2077,(R (R Z6258 u16 16) u30 30),Z2077,Z2077⟩,⟨(R u109 Z3143 109),(R Z7170 u122 122),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z484,(R Z4900 u56 56),Z484,Z484⟩,⟨(R (R (R Z1333 u28 28) u30 30) u154 154),Z5502,(R (R (R Z1333 u28 28) u30 30) u154 154),(R (R (R Z1333 u28 28) u30 30) u154 154)⟩,⟨(R u45 Z2311 45),(R Z6514 u116 116),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3553,(R Z7336 u16 16),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4156 u78 78),(R Z7533 u30 30),(R u1 Z40 1)⟩,⟨Z810,(R Z5060 u78 78),Z810,Z810⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5790,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2531 49),(R Z6852 u30 30),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4537 u56 56),(R (R Z7846 u116 116) u122 122),(R u1 Z206 1)⟩,⟨(R u92 Z1020 92),(R Z5173 u78 78),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1979,(R Z6066 u30 30),Z1979,Z1979⟩,⟨Z2818,Z7024,Z2818,Z2818⟩⟩,⟨⟨Z365,(R Z4761 u78 78),Z365,Z365⟩,⟨(R u23 Z1161 23),(R Z5348 u56 56),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2095,(R Z6314 u30 30),Z2095,Z2095⟩,⟨Z3211,(R Z7194 u31 31),Z3211,Z3211⟩⟩,⟨⟨(R u43 Z519 43),Z4924,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R (R Z1385 u28 28) u31 31) u155 155),Z5619,(R (R (R Z1385 u28 28) u31 31) u155 155),(R (R (R Z1385 u28 28) u31 31) u155 155)⟩,⟨(R u109 Z2328 109),(R Z6618 u31 31),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3765,(R (R Z7367 u16 16) u30 30),Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z87,(R Z4184 u78 78),(R Z7599 u30 30),Z87⟩,⟨Z883,(R (R Z5084 u56 56) u78 78),Z883,Z883⟩,⟨Z1780,(R Z5824 u56 56),Z1780,Z1780⟩,⟨(R Z2652 u60 60),(R Z6896 u116 116),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z262,Z4626,Z262,Z262⟩,⟨(R Z1090 u87 87),(R Z5204 u56 56),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1995,(R Z6138 u31 31),Z1995,Z1995⟩,⟨(R u128 Z2880 128),(R Z7074 u31 31),(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨Z390,Z4798,Z390,Z390⟩,⟨Z1240,Z5406,Z1240,Z1240⟩,⟨(R Z2180 u170 170),Z6374,(R Z2180 u170 170),(R Z2180 u170 170)⟩,⟨(R u128 Z3304 128),(R Z7296 u16 16),(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u140 140),Z4954,(R (R (R Z588 u16 16) u28 28) u140 140),(R (R (R Z588 u16 16) u28 28) u140 140)⟩,⟨(R u124 (R u92 Z1454 92) 124),Z5645,(R u124 (R u92 Z1454 92) 124),(R u124 (R u92 Z1454 92) 124)⟩,⟨(R u109 Z2363 109),Z6728,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3842,(R Z7403 u31 31),Z3842,Z3842⟩⟩⟩,⟨⟨⟨Z152,Z4310,(R Z7656 u30 30),Z152⟩,⟨Z930,(R Z5119 u78 78),Z930,Z930⟩,⟨Z1856,(R Z5848 u56 56),Z1856,Z1856⟩,⟨(R u113 Z2726 113),(R (R Z6930 u16 16) u122 122),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z292,Z4688,Z292,Z292⟩,⟨Z1122,(R Z5254 u56 56),Z1122,Z1122⟩,⟨Z2044,(R Z6198 u30 30),Z2044,Z2044⟩,⟨(R Z2970 u60 60),(R (R Z7137 u30 30) u31 31),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u1 Z414 1),Z4870,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1281,(R Z5450 u56 56),Z1281,Z1281⟩,⟨(R u107 Z2232 107),(R Z6442 u122 122),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3373,(R Z7316 u16 16),Z3373,Z3373⟩⟩,⟨⟨(R u45 Z631 45),(R Z4998 u56 56),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1506,Z5685,Z1506,Z1506⟩,⟨(R u128 Z2481 128),(R Z6772 u16 16),(R u128 Z2481 128),(R u128 Z2481 128)⟩,⟨Z4046,Z7430,Z4046,Z4046⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4114,Z7490,(R u65 Z27 65)⟩,⟨Z752,Z5041,Z752,Z752⟩,⟨Z1611,(R Z5734 u56 56),Z1611,Z1611⟩,⟨(R u113 Z2517 113),Z6812,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z185,(R Z4497 u56 56),(R Z7778 u30 30),Z185⟩,⟨Z992,(R Z5159 u78 78),Z992,Z992⟩,⟨Z1943,Z5982,Z1943,Z1943⟩,⟨Z2782,Z6976,Z2782,Z2782⟩⟩,⟨⟨Z348,Z4746,Z348,Z348⟩,⟨Z1143,(R Z5308 u56 56),Z1143,Z1143⟩,⟨Z2081,(R Z6266 u16 16),Z2081,Z2081⟩,⟨(R u109 Z3151 109),(R Z7176 u16 16),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z495,(R Z4906 u78 78),Z495,Z495⟩,⟨Z1338,Z5590,Z1338,Z1338⟩,⟨(R u109 Z2315 109),(R (R Z6570 u30 30) u31 31),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3561,(R Z7340 u16 16),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4164 u78 78),(R (R Z7541 u31 31) u116 116),(R u1 Z44 1)⟩,⟨(R (R Z826 u78 78) u96 96),(R Z5067 u78 78),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z1755,Z5800,Z1755,Z1755⟩,⟨(R u113 Z2558 113),(R Z6860 u31 31),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4550,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1027,(R Z5178 u78 78),Z1027,Z1027⟩,⟨Z1983,Z6086,Z1983,Z1983⟩,⟨Z2830,(R Z7054 u16 16),Z2830,Z2830⟩⟩,⟨⟨(R (R Z374 u16 16) u136 136),(R Z4767 u78 78),(R (R Z374 u16 16) u136 136),(R (R Z374 u16 16) u136 136)⟩,⟨Z1201,Z5362,Z1201,Z1201⟩,⟨Z2100,Z6322,Z2100,Z2100⟩,⟨(R (R Z3237 u31 31) u191 191),(R Z7230 u31 31),(R (R Z3237 u31 31) u191 191),(R (R Z3237 u31 31) u191 191)⟩⟩,⟨⟨(R u107 Z545 107),Z4931,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u92 Z1391 92),Z5627,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u45 Z2332 45),Z6642,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3793,(R (R Z7373 u16 16) u31 31),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4208,(R (R Z7603 u30 30) u122 122),(R u65 Z115 65)⟩,⟨Z905,(R Z5090 u78 78),Z905,Z905⟩,⟨(R u43 Z1789 43),Z5830,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2682 49),(R Z6917 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z268,Z4642,Z268,Z268⟩,⟨Z1095,Z5217,Z1095,Z1095⟩,⟨(R Z2018 u167 167),(R Z6150 u116 116),(R Z2018 u167 167),(R Z2018 u167 167)⟩,⟨(R Z2889 u116 116),(R Z7086 u30 30),(R Z2889 u116 116),(R Z2889 u116 116)⟩⟩,⟨⟨Z394,Z4833,Z394,Z394⟩,⟨(R (R Z1249 u87 87) u96 96),Z5411,(R (R Z1249 u87 87) u96 96),(R (R Z1249 u87 87) u96 96)⟩,⟨(R (R Z2204 u108 108) u122 122),Z6390,(R (R Z2204 u108 108) u122 122),(R (R Z2204 u108 108) u122 122)⟩,⟨Z3318,(R Z7301 u16 16),Z3318,Z3318⟩⟩,⟨⟨(R u92 Z597 92),Z4960,(R u92 Z597 92),(R u92 Z597 92)⟩,⟨Z1466,Z5654,Z1466,Z1466⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6736,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3849,Z7411,Z3849,Z3849⟩⟩⟩,⟨⟨⟨Z161,Z4362,(R Z7679 u116 116),Z161⟩,⟨Z934,(R (R Z5123 u56 56) u78 78),Z934,Z934⟩,⟨Z1870,Z5855,Z1870,Z1870⟩,⟨Z2754,(R Z6937 u30 30),Z2754,Z2754⟩⟩,⟨⟨(R Z297 u78 78),(R Z4696 u56 56),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1126,(R Z5264 u56 56),Z1126,Z1126⟩,⟨Z2049,(R Z6226 u122 122),Z2049,Z2049⟩,⟨(R u43 Z3018 43),(R Z7141 u30 30),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4879 u56 56),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1296,Z5475,Z1296,Z1296⟩,⟨(R (R (R u107 Z2241 107) u108 108) u123 123),(R Z6460 u30 30),(R (R (R u107 Z2241 107) u108 108) u123 123),(R (R (R u107 Z2241 107) u108 108) u123 123)⟩,⟨Z3417,(R Z7321 u16 16),Z3417,Z3417⟩⟩,⟨⟨(R u109 Z659 109),Z5007,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1513,(R Z5689 u56 56),Z1513,Z1513⟩,⟨(R u49 Z2492 49),(R (R Z6777 u16 16) u122 122),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z4056,(R Z7436 u31 31),Z4056,Z4056⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4078,(R Z7458 u30 30),(R u1 Z9 1)⟩,⟨(R (R (R Z692 u16 16) u30 30) u142 142),Z5023,(R (R (R Z692 u16 16) u30 30) u142 142),(R (R (R Z692 u16 16) u30 30) u142 142)⟩,⟨Z1518,Z5696,Z1518,Z1518⟩,⟨(R u49 Z2502 49),(R Z6788 u116 116),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z167,Z4449,(R (R Z7710 u31 31) u122 122),Z167⟩,⟨Z970,(R Z5131 u78 78),Z970,Z970⟩,⟨(R (R Z1888 u108 108) u116 116),(R Z5864 u56 56),(R (R Z1888 u108 108) u116 116),(R (R Z1888 u108 108) u116 116)⟩,⟨Z2763,(R Z6950 u30 30),Z2763,Z2763⟩⟩,⟨⟨Z309,Z4706,Z309,Z309⟩,⟨Z1132,Z5290,Z1132,Z1132⟩,⟨Z2058,(R Z6242 u16 16),Z2058,Z2058⟩,⟨(R u45 Z3115 45),(R Z7153 u116 116),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z466,(R Z4890 u56 56),Z466,Z466⟩,⟨Z1305,(R Z5484 u56 56),Z1305,Z1305⟩,⟨(R u43 Z2249 43),Z6478,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3493,(R (R Z7327 u16 16) u116 116),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4126 u78 78),(R Z7504 u31 31),(R u65 Z32 65)⟩,⟨Z767,(R Z5047 u56 56),Z767,Z767⟩,⟨(R Z1621 u96 96),Z5742,(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u49 Z2524 49),Z6823,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z190,Z4508,(R (R Z7787 u30 30) u116 116),Z190⟩,⟨Z1001,(R Z5165 u78 78),Z1001,Z1001⟩,⟨Z1962,Z6002,Z1962,Z1962⟩,⟨Z2787,(R Z7002 u30 30),Z2787,Z2787⟩⟩,⟨⟨Z353,(R Z4752 u78 78),Z353,Z353⟩,⟨(R u23 Z1149 23),(R Z5323 u56 56),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2087,(R (R Z6286 u16 16) u122 122),Z2087,Z2087⟩,⟨(R (R Z3183 u30 30) u190 190),(R Z7182 u16 16),(R (R Z3183 u30 30) u190 190),(R (R Z3183 u30 30) u190 190)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4913 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1350,Z5597,Z1350,Z1350⟩,⟨(R u109 Z2321 109),(R Z6586 u30 30),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3637,(R (R Z7348 u16 16) u116 116),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4171 u78 78),Z7567,(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5073 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1771,Z5809,Z1771,Z1771⟩,⟨(R u113 Z2613 113),(R Z6872 u122 122),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4602,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u23 Z1044 23),(R Z5185 u78 78),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1988,Z6110,Z1988,Z1988⟩,⟨(R Z2838 u87 87),(R Z7061 u16 16),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z383,Z4783,Z383,Z383⟩,⟨(R u23 Z1207 23),Z5388,(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6338,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u128 (R u124 Z3291 124) 128),(R Z7259 u30 30),(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩,⟨⟨(R u107 Z556 107),Z4937,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u92 Z1441 92),Z5636,(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u45 Z2337 45),Z6713,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3810,(R (R Z7388 u16 16) u116 116),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4236,(R Z7638 u116 116),(R u65 Z126 65)⟩,⟨Z921,(R Z5097 u78 78),Z921,Z921⟩,⟨(R u107 Z1828 107),Z5838,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2712 113),(R (R Z6923 u16 16) u30 30),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z273,Z4672,Z273,Z273⟩,⟨Z1102,(R Z5243 u56 56),Z1102,Z1102⟩,⟨Z2028,(R Z6162 u122 122),Z2028,Z2028⟩,⟨Z2952,Z7103,Z2952,Z2952⟩⟩,⟨⟨Z399,(R Z4845 u56 56),Z399,Z399⟩,⟨Z1257,Z5435,Z1257,Z1257⟩,⟨(R u43 Z2214 43),(R Z6416 u30 30),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3326,(R Z7307 u16 16),Z3326,Z3326⟩⟩,⟨⟨(R u92 Z608 92),Z4980,(R u92 Z608 92),(R u92 Z608 92)⟩,⟨Z1493,Z5662,Z1493,Z1493⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6758,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3980 u78 78),Z7419,(R Z3980 u78 78),(R Z3980 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4096,(R (R Z7466 u31 31) u122 122),(R u65 Z20 65)⟩,⟨(R (R (R Z697 u16 16) u30 30) u142 142),(R Z5032 u56 56),(R (R (R Z697 u16 16) u30 30) u142 142),(R (R (R Z697 u16 16) u30 30) u142 142)⟩,⟨Z1563,Z5701,Z1563,Z1563⟩,⟨(R u113 Z2508 113),(R Z6798 u31 31),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z176,Z4470,(R (R Z7770 u30 30) u31 31),Z176⟩,⟨(R Z983 u87 87),(R Z5136 u78 78),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u45 Z1905 45),Z5958,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2773,(R Z6962 u30 30),Z2773,Z2773⟩⟩,⟨⟨Z330,(R Z4717 u56 56),Z330,Z330⟩,⟨Z1136,Z5298,Z1136,Z1136⟩,⟨Z2067,(R Z6250 u16 16),Z2067,Z2067⟩,⟨(R u109 Z3137 109),(R Z7163 u116 116),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z475,Z4896,Z475,Z475⟩,⟨Z1316,Z5497,Z1316,Z1316⟩,⟨(R u45 Z2301 45),(R Z6500 u30 30),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3517,(R Z7332 u16 16),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4144 u78 78),Z7519,(R u1 Z37 1)⟩,⟨Z775,(R Z5053 u56 56),Z775,Z775⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5748 u56 56),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2528 49),(R Z6849 u30 30),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z194,Z4530,(R (R Z7809 u31 31) u116 116),Z194⟩,⟨Z1016,(R Z5170 u78 78),Z1016,Z1016⟩,⟨Z1973,(R Z6022 u122 122),Z1973,Z1973⟩,⟨(R Z2808 u56 56),(R Z7006 u30 30),(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨Z359,(R Z4757 u78 78),Z359,Z359⟩,⟨(R u23 Z1155 23),Z5344,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2092,Z6302,Z2092,Z2092⟩,⟨(R u128 Z3200 128),(R (R Z7186 u16 16) u122 122),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4917 u56 56) u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R (R (R Z1382 u28 28) u31 31) u155 155),Z5606,(R (R (R Z1382 u28 28) u31 31) u155 155),(R (R (R Z1382 u28 28) u31 31) u155 155)⟩,⟨(R u109 Z2325 109),(R (R Z6596 u30 30) u122 122),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3691,(R (R Z7364 u16 16) u30 30),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4175 u56 56) u78 78),(R Z7583 u116 116),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5081 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1776,(R Z5819 u56 56),Z1776,Z1776⟩,⟨(R (R Z2649 u56 56) u60 60),Z6889,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z256,Z4618,Z256,Z256⟩,⟨Z1076,(R Z5192 u78 78),Z1076,Z1076⟩,⟨Z1992,Z6122,Z1992,Z1992⟩,⟨(R u128 Z2874 128),(R Z7065 u16 16),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨Z387,Z4794,Z387,Z387⟩,⟨(R u32 Z1215 32),Z5402,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2175,Z6358,Z2175,Z2175⟩,⟨(R u128 Z3298 128),(R Z7293 u16 16),(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩,⟨⟨Z565,Z4950,Z565,Z565⟩,⟨(R u124 (R u92 Z1448 92) 124),Z5641,(R u124 (R u92 Z1448 92) 124),(R u124 (R u92 Z1448 92) 124)⟩,⟨(R u109 Z2357 109),Z6720,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3817,Z7398,Z3817,Z3817⟩⟩⟩,⟨⟨⟨Z139,Z4248,(R Z7653 u30 30),Z139⟩,⟨Z927,(R Z5115 u78 78),Z927,Z927⟩,⟨Z1849,(R Z5843 u56 56),Z1849,Z1849⟩,⟨(R u113 Z2719 113),(R (R Z6927 u16 16) u116 116),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z285,(R Z4677 u56 56),Z285,Z285⟩,⟨Z1111,Z5251,Z1111,Z1111⟩,⟨Z2035,Z6182,Z2035,Z2035⟩,⟨Z2965,(R Z7113 u116 116),Z2965,Z2965⟩⟩,⟨⟨Z403,(R Z4855 u56 56),Z403,Z403⟩,⟨Z1276,Z5445,Z1276,Z1276⟩,⟨(R u43 Z2222 43),(R Z6430 u116 116),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3352,(R (R Z7312 u16 16) u31 31),Z3352,Z3352⟩⟩,⟨⟨(R u45 Z625 45),Z4990,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1498,Z5679,Z1498,Z1498⟩,⟨(R (R (R Z2459 u16 16) u64 64) u176 176),(R Z6767 u16 16),(R (R (R Z2459 u16 16) u64 64) u176 176),(R (R (R Z2459 u16 16) u64 64) u176 176)⟩,⟨Z4032,(R Z7426 u31 31),Z4032,Z4032⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4103,Z7475,(R u65 Z24 65)⟩,⟨(R (R (R Z748 u16 16) u31 31) u143 143),Z5037,(R (R (R Z748 u16 16) u31 31) u143 143),(R (R (R Z748 u16 16) u31 31) u143 143)⟩,⟨(R Z1570 u78 78),(R Z5721 u56 56),(R Z1570 u78 78),(R Z1570 u78 78)⟩,⟨(R u113 Z2513 113),(R Z6809 u30 30),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z180,Z4494,(R (R (R Z7774 u30 30) u31 31) u122 122),Z180⟩,⟨(R Z988 u87 87),(R Z5146 u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u109 Z1930 109),Z5972,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2779,(R Z6973 u30 30),Z2779,Z2779⟩⟩,⟨⟨Z341,(R Z4733 u78 78),Z341,Z341⟩,⟨Z1140,(R Z5303 u56 56),Z1140,Z1140⟩,⟨Z2078,(R (R Z6260 u16 16) u30 30),Z2078,Z2078⟩,⟨(R u109 Z3145 109),(R Z7173 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z485,Z4903,Z485,Z485⟩,⟨(R u92 Z1334 92),(R Z5504 u56 56),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨(R (R u45 Z2312 45) u173 173),Z6518,(R (R u45 Z2312 45) u173 173),(R (R u45 Z2312 45) u173 173)⟩,⟨Z3557,(R Z7337 u16 16),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4158 u78 78),(R (R Z7534 u30 30) u116 116),(R u1 Z41 1)⟩,⟨Z812,(R Z5061 u78 78),Z812,Z812⟩,⟨Z1731,(R Z5792 u56 56),Z1731,Z1731⟩,⟨(R u49 Z2532 49),(R Z6853 u30 30),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4539 u56 56),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1021,(R (R Z5174 u56 56) u78 78),Z1021,Z1021⟩,⟨Z1980,(R Z6068 u30 30),Z1980,Z1980⟩,⟨Z2819,(R Z7025 u122 122),Z2819,Z2819⟩⟩,⟨⟨Z366,(R Z4763 u78 78),Z366,Z366⟩,⟨(R u23 Z1164 23),Z5350,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2096,(R Z6316 u30 30),Z2096,Z2096⟩,⟨(R (R (R Z3234 u31 31) u64 64) u191 191),(R Z7218 u30 30),(R (R (R Z3234 u31 31) u64 64) u191 191),(R (R (R Z3234 u31 31) u64 64) u191 191)⟩⟩,⟨⟨(R u43 Z522 43),Z4925,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u92 Z1387 92),Z5620,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨Z2329,(R (R Z6622 u31 31) u122 122),Z2329,Z2329⟩,⟨Z3767,(R (R (R Z7368 u16 16) u30 30) u122 122),Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z88,(R Z4186 u78 78),(R (R Z7600 u30 30) u116 116),Z88⟩,⟨Z894,(R Z5086 u78 78),Z894,Z894⟩,⟨Z1781,Z5826,Z1781,Z1781⟩,⟨(R (R Z2653 u56 56) u60 60),Z6898,(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨Z263,Z4628,Z263,Z263⟩,⟨(R Z1091 u87 87),Z5206,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1996,Z6142,Z1996,Z1996⟩,⟨(R u128 Z2881 128),(R Z7077 u116 116),(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨Z391,Z4805,Z391,Z391⟩,⟨Z1243,Z5407,Z1243,Z1243⟩,⟨Z2199,Z6378,Z2199,Z2199⟩,⟨(R u128 (R u124 Z3307 124) 128),(R (R Z7298 u16 16) u30 30),(R u128 (R u124 Z3307 124) 128),(R u128 (R u124 Z3307 124) 128)⟩⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u140 140),Z4957,(R (R (R Z590 u16 16) u28 28) u140 140),(R (R (R Z590 u16 16) u28 28) u140 140)⟩,⟨(R u124 (R u92 Z1455 92) 124),Z5646,(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨(R Z2381 u78 78),(R Z6729 u122 122),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3843,Z7405,Z3843,Z3843⟩⟩⟩,⟨⟨⟨Z158,Z4318,(R Z7657 u30 30),Z158⟩,⟨Z931,(R Z5120 u78 78),Z931,Z931⟩,⟨(R Z1859 u164 164),(R Z5849 u56 56),(R Z1859 u164 164),(R Z1859 u164 164)⟩,⟨Z2734,Z6933,Z2734,Z2734⟩⟩,⟨⟨(R Z294 u78 78),Z4692,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1123,Z5256,Z1123,Z1123⟩,⟨Z2046,(R Z6202 u31 31),Z2046,Z2046⟩,⟨Z2971,(R Z7138 u30 30),Z2971,Z2971⟩⟩,⟨⟨(R u65 Z434 65),(R Z4872 u56 56),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1286,Z5453,Z1286,Z1286⟩,⟨(R u107 Z2234 107),Z6450,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3375,(R Z7317 u16 16),Z3375,Z3375⟩⟩,⟨⟨(R u45 Z633 45),Z5000,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1507,Z5686,Z1507,Z1507⟩,⟨(R Z2483 u108 108),(R Z6773 u16 16),(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z4048,Z7431,Z4048,Z4048⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4116,(R Z7492 u30 30),(R u65 Z28 65)⟩,⟨Z753,Z5042,Z753,Z753⟩,⟨Z1614,Z5736,Z1614,Z1614⟩,⟨(R u113 Z2518 113),(R Z6813 u116 116),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z186,(R Z4498 u56 56),(R Z7779 u30 30),Z186⟩,⟨Z993,(R Z5160 u78 78),Z993,Z993⟩,⟨Z1953,Z5984,Z1953,Z1953⟩,⟨Z2783,Z6978,Z2783,Z2783⟩⟩,⟨⟨(R Z349 u87 87),(R Z4747 u56 56),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1144,(R Z5309 u56 56),Z1144,Z1144⟩,⟨Z2082,(R (R Z6274 u16 16) u116 116),Z2082,Z2082⟩,⟨Z3153,(R Z7177 u16 16),Z3153,Z3153⟩⟩,⟨⟨Z500,(R Z4908 u78 78),Z500,Z500⟩,⟨Z1339,Z5591,Z1339,Z1339⟩,⟨(R u109 Z2316 109),(R Z6574 u30 30),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3613,(R (R Z7341 u16 16) u122 122),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4166 u78 78),(R Z7552 u116 116),(R u1 Z45 1)⟩,⟨(R (R Z827 u78 78) u96 96),(R Z5068 u78 78),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1756,Z5801,Z1756,Z1756⟩,⟨(R (R Z2574 u116 116) u122 122),Z6863,(R (R Z2574 u116 116) u122 122),(R (R Z2574 u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z231 65),Z4552,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u92 Z1029 92),(R (R Z5179 u56 56) u78 78),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1984,(R Z6094 u122 122),Z1984,Z1984⟩,⟨Z2834,(R Z7055 u16 16),Z2834,Z2834⟩⟩,⟨⟨(R (R Z377 u16 16) u136 136),Z4768,(R (R Z377 u16 16) u136 136),(R (R Z377 u16 16) u136 136)⟩,⟨(R u23 Z1202 23),Z5367,(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z2101,Z6326,Z2101,Z2101⟩,⟨(R u128 Z3239 128),(R Z7236 u122 122),(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩,⟨⟨(R u107 Z547 107),Z4932,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u92 Z1392 92),(R Z5628 u56 56),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u45 Z2333 45),Z6658,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3794,(R (R (R Z7375 u16 16) u31 31) u122 122),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4220,Z7612,(R u65 Z116 65)⟩,⟨Z906,(R Z5093 u78 78),Z906,Z906⟩,⟨(R u107 Z1815 107),Z5831,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2688 49),(R Z6918 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z269,Z4646,Z269,Z269⟩,⟨Z1096,(R Z5218 u56 56),Z1096,Z1096⟩,⟨(R Z2020 u167 167),Z6154,(R Z2020 u167 167),(R Z2020 u167 167)⟩,⟨Z2893,(R Z7090 u116 116),Z2893,Z2893⟩⟩,⟨⟨Z395,(R Z4834 u56 56),Z395,Z395⟩,⟨(R (R Z1251 u87 87) u96 96),(R Z5413 u56 56),(R (R Z1251 u87 87) u96 96),(R (R Z1251 u87 87) u96 96)⟩,⟨(R (R Z2205 u108 108) u122 122),(R Z6394 u122 122),(R (R Z2205 u108 108) u122 122),(R (R Z2205 u108 108) u122 122)⟩,⟨Z3321,(R (R Z7302 u16 16) u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u92 Z599 92),Z4961,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R (R (R Z1489 u30 30) u31 31) u157 157),Z5655,(R (R (R Z1489 u30 30) u31 31) u157 157),(R (R (R Z1489 u30 30) u31 31) u157 157)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6739 u30 30),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3854,(R Z7414 u30 30),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z162,Z4366,(R (R Z7680 u116 116) u122 122),Z162⟩,⟨(R u23 Z941 23),(R Z5125 u78 78),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1876,Z5856,Z1876,Z1876⟩,⟨(R Z2756 u56 56),Z6939,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R Z298 u78 78),Z4702,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1127,(R Z5281 u56 56),Z1127,Z1127⟩,⟨Z2051,(R Z6234 u16 16),Z2051,Z2051⟩,⟨(R u43 Z3019 43),(R Z7142 u30 30),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R u65 Z449 65),Z4882,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1299,Z5476,Z1299,Z1299⟩,⟨(R u43 Z2243 43),(R Z6462 u31 31),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3418,(R (R Z7323 u16 16) u30 30),Z3418,Z3418⟩⟩,⟨⟨(R u109 Z660 109),(R Z5008 u56 56),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1514,Z5691,Z1514,Z1514⟩,⟨(R u49 Z2495 49),Z6779,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z4058,(R Z7454 u30 30),Z4058,Z4058⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4080,(R (R Z7459 u30 30) u122 122),(R u1 Z11 1)⟩,⟨(R (R Z693 u16 16) u142 142),(R Z5025 u56 56),(R (R Z693 u16 16) u142 142),(R (R Z693 u16 16) u142 142)⟩,⟨Z1550,Z5697,Z1550,Z1550⟩,⟨(R u49 Z2505 49),Z6790,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z172,Z4450,(R Z7718 u116 116),Z172⟩,⟨Z971,(R Z5132 u78 78),Z971,Z971⟩,⟨(R (R Z1889 u108 108) u116 116),(R Z5865 u56 56),(R (R Z1889 u108 108) u116 116),(R (R Z1889 u108 108) u116 116)⟩,⟨Z2764,Z6952,Z2764,Z2764⟩⟩,⟨⟨(R u23 Z310 23),Z4707,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1133,Z5291,Z1133,Z1133⟩,⟨Z2060,(R Z6244 u16 16),Z2060,Z2060⟩,⟨(R u45 Z3117 45),Z7155,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z470,Z4892,Z470,Z470⟩,⟨Z1306,Z5486,Z1306,Z1306⟩,⟨(R u43 Z2251 43),(R Z6486 u122 122),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3495,(R Z7328 u16 16),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4130 u78 78),(R Z7507 u116 116),(R u65 Z34 65)⟩,⟨Z772,Z5049,Z772,Z772⟩,⟨(R (R Z1622 u87 87) u96 96),(R Z5743 u56 56),(R (R Z1622 u87 87) u96 96),(R (R Z1622 u87 87) u96 96)⟩,⟨(R u49 Z2525 49),(R Z6824 u116 116),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z191,Z4510,(R (R Z7788 u30 30) u116 116),Z191⟩,⟨Z1002,(R Z5166 u78 78),Z1002,Z1002⟩,⟨(R Z1965 u166 166),(R Z6010 u116 116),(R Z1965 u166 166),(R Z1965 u166 166)⟩,⟨(R u23 Z2802 23),(R Z7003 u30 30),(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨Z354,(R Z4753 u78 78),Z354,Z354⟩,⟨(R u23 Z1151 23),Z5325,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2088,(R (R Z6288 u16 16) u122 122),Z2088,Z2088⟩,⟨(R u128 Z3186 128),(R (R Z7183 u16 16) u116 116),(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4914 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1358 u122 122),Z5601,(R Z1358 u122 122),(R Z1358 u122 122)⟩,⟨(R u109 Z2322 109),(R Z6588 u30 30),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3639,(R (R Z7351 u16 16) u122 122),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4172 u78 78),(R Z7569 u30 30),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z5076 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1772,Z5810,Z1772,Z1772⟩,⟨(R u113 Z2614 113),(R Z6875 u116 116),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z244,(R Z4608 u56 56),Z244,Z244⟩,⟨(R u23 Z1056 23),(R Z5186 u78 78),(R u23 Z1056 23),(R u23 Z1056 23)⟩,⟨Z1989,Z6112,Z1989,Z1989⟩,⟨(R Z2839 u87 87),(R Z7062 u16 16),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z384,Z4791,Z384,Z384⟩,⟨(R u32 (R u23 Z1209 23) 32),Z5391,(R u32 (R u23 Z1209 23) 32),(R u32 (R u23 Z1209 23) 32)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6342 u122 122),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u128 Z3292 128),(R Z7261 u30 30),(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩,⟨⟨(R u107 Z557 107),Z4940,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u92 Z1442 92),Z5637,(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u45 Z2338 45),(R Z6715 u16 16),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3811,(R (R Z7389 u16 16) u116 116),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4238 u56 56),Z7640,(R u65 Z127 65)⟩,⟨Z922,(R (R Z5098 u56 56) u78 78),Z922,Z922⟩,⟨(R u107 Z1830 107),(R Z5839 u56 56),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2713 113),(R (R Z6924 u16 16) u31 31),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z276,Z4673,Z276,Z276⟩,⟨Z1105,Z5246,Z1105,Z1105⟩,⟨Z2029,(R Z6170 u16 16),Z2029,Z2029⟩,⟨Z2953,Z7104,Z2953,Z2953⟩⟩,⟨⟨Z400,Z4847,Z400,Z400⟩,⟨Z1266,Z5438,Z1266,Z1266⟩,⟨(R u43 Z2217 43),(R Z6418 u31 31),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z3327,(R Z7308 u16 16),Z3327,Z3327⟩⟩,⟨⟨(R Z613 u108 108),Z4985,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1494,Z5675,Z1494,Z1494⟩,⟨Z2435,(R Z6764 u16 16),Z2435,Z2435⟩,⟨Z3984,Z7420,Z3984,Z3984⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4100,Z7468,(R u65 Z21 65)⟩,⟨Z724,Z5034,Z724,Z724⟩,⟨(R (R Z1566 u78 78) u96 96),(R Z5703 u56 56),(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨(R u113 Z2510 113),Z6800,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z177,Z4488,(R (R (R Z7771 u30 30) u31 31) u116 116),Z177⟩,⟨(R Z984 u87 87),(R Z5137 u78 78),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u109 Z1918 109),Z5962,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2774,Z6964,Z2774,Z2774⟩⟩,⟨⟨Z331,(R Z4718 u56 56),Z331,Z331⟩,⟨Z1137,(R Z5299 u56 56),Z1137,Z1137⟩,⟨(R Z2072 u56 56),(R Z6252 u16 16),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R u109 Z3139 109),(R Z7164 u116 116),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z478,Z4897,Z478,Z478⟩,⟨Z1317,(R Z5499 u56 56),Z1317,Z1317⟩,⟨(R u45 Z2309 45),Z6506,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3521,(R (R Z7334 u16 16) u30 30),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4146 u78 78),(R (R Z7531 u30 30) u31 31),(R u1 Z38 1)⟩,⟨Z776,Z5056,Z776,Z776⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5749 u56 56),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2529 49),(R Z6850 u30 30),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4532,Z7819,(R u1 Z195 1)⟩,⟨(R u92 Z1017 92),(R Z5171 u78 78),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1975,(R Z6038 u16 16),Z1975,Z1975⟩,⟨Z2815,(R (R Z7007 u30 30) u122 122),Z2815,Z2815⟩⟩,⟨⟨Z360,(R Z4759 u78 78),Z360,Z360⟩,⟨(R u23 Z1158 23),Z5346,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2093,Z6304,Z2093,Z2093⟩,⟨Z3204,Z7190,Z3204,Z3204⟩⟩,⟨⟨Z512,(R Z4919 u78 78),Z512,Z512⟩,⟨(R (R (R Z1383 u28 28) u31 31) u155 155),Z5607,(R (R (R Z1383 u28 28) u31 31) u155 155),(R (R (R Z1383 u28 28) u31 31) u155 155)⟩,⟨(R u109 Z2326 109),(R Z6606 u31 31),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3694,(R (R (R Z7365 u16 16) u30 30) u116 116),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4176 u56 56) u78 78),(R (R Z7597 u30 30) u31 31),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5082 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1778,Z5822,Z1778,Z1778⟩,⟨(R (R Z2650 u56 56) u60 60),(R Z6892 u30 30),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z258,Z4620,Z258,Z258⟩,⟨Z1077,Z5199,Z1077,Z1077⟩,⟨Z1993,Z6126,Z1993,Z1993⟩,⟨(R u128 Z2875 128),Z7068,(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨Z388,(R Z4795 u56 56),Z388,Z388⟩,⟨(R u32 Z1218 32),Z5403,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2177 u170 170),(R Z6366 u30 30),(R Z2177 u170 170),(R Z2177 u170 170)⟩,⟨(R u128 (R u124 Z3301 124) 128),(R Z7294 u16 16),(R u128 (R u124 Z3301 124) 128),(R u128 (R u124 Z3301 124) 128)⟩⟩,⟨⟨(R (R (R Z586 u16 16) u28 28) u140 140),Z4951,(R (R (R Z586 u16 16) u28 28) u140 140),(R (R (R Z586 u16 16) u28 28) u140 140)⟩,⟨(R u124 (R u92 Z1449 92) 124),Z5642,(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨(R u109 Z2360 109),(R Z6722 u30 30),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3818,Z7399,Z3818,Z3818⟩⟩⟩,⟨⟨⟨Z141,Z4252,(R Z7654 u30 30),Z141⟩,⟨Z928,(R Z5116 u78 78),Z928,Z928⟩,⟨Z1850,Z5845,Z1850,Z1850⟩,⟨(R u113 Z2720 113),(R Z6928 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z286,(R Z4679 u56 56),Z286,Z286⟩,⟨Z1114,Z5252,Z1114,Z1114⟩,⟨Z2041,Z6186,Z2041,Z2041⟩,⟨(R Z2967 u60 60),Z7115,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z404,Z4857,Z404,Z404⟩,⟨Z1278,Z5447,Z1278,Z1278⟩,⟨(R u43 Z2223 43),Z6434,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3357,(R Z7314 u16 16),Z3357,Z3357⟩⟩,⟨⟨(R u45 Z627 45),Z4996,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1500,Z5682,Z1500,Z1500⟩,⟨(R (R (R Z2460 u16 16) u64 64) u176 176),(R Z6768 u16 16),(R (R (R Z2460 u16 16) u64 64) u176 176),(R (R (R Z2460 u16 16) u64 64) u176 176)⟩,⟨(R Z4036 u56 56),Z7428,(R Z4036 u56 56),(R Z4036 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4104,Z7476,(R u65 Z25 65)⟩,⟨(R (R (R Z749 u16 16) u31 31) u143 143),(R Z5038 u56 56),(R (R (R Z749 u16 16) u31 31) u143 143),(R (R (R Z749 u16 16) u31 31) u143 143)⟩,⟨(R (R Z1571 u78 78) u96 96),Z5723,(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨(R u113 Z2515 113),(R Z6810 u31 31),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z182,Z4495,(R Z7776 u30 30),Z182⟩,⟨Z989,(R Z5147 u78 78),Z989,Z989⟩,⟨(R u109 Z1931 109),Z5974,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2780,(R Z6974 u31 31),Z2780,Z2780⟩⟩,⟨⟨Z344,Z4743,Z344,Z344⟩,⟨Z1141,Z5305,Z1141,Z1141⟩,⟨Z2079,(R (R Z6262 u16 16) u31 31),Z2079,Z2079⟩,⟨(R u109 Z3147 109),(R Z7174 u16 16),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z488,(R Z4904 u78 78),Z488,Z488⟩,⟨(R u92 Z1335 92),(R Z5505 u56 56),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u109 Z2313 109),Z6522,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3559,(R (R Z7338 u16 16) u116 116),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4160 u78 78),(R Z7535 u30 30),(R u1 Z42 1)⟩,⟨Z821,(R Z5065 u78 78),Z821,Z821⟩,⟨Z1742,Z5794,Z1742,Z1742⟩,⟨(R u113 Z2554 113),(R (R Z6854 u30 30) u122 122),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4540 u56 56),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u92 Z1023 92),(R Z5176 u78 78),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1981,Z6074,Z1981,Z1981⟩,⟨Z2821,(R Z7044 u30 30),Z2821,Z2821⟩⟩,⟨⟨Z369,(R (R Z4764 u56 56) u78 78),Z369,Z369⟩,⟨(R u23 Z1167 23),Z5358,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2098,(R Z6318 u31 31),Z2098,Z2098⟩,⟨(R (R (R Z3235 u31 31) u64 64) u191 191),Z7227,(R (R (R Z3235 u31 31) u64 64) u191 191),(R (R (R Z3235 u31 31) u64 64) u191 191)⟩⟩,⟨⟨(R u43 Z531 43),Z4928,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u92 Z1388 92),Z5624,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u45 Z2330 45),Z6630,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3773,(R (R Z7371 u16 16) u31 31),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4188 u78 78),(R Z7601 u30 30),(R u1 Z89 1)⟩,⟨Z898,(R Z5087 u78 78),Z898,Z898⟩,⟨Z1782,Z5827,Z1782,Z1782⟩,⟨(R (R Z2654 u56 56) u60 60),(R Z6901 u16 16),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨Z265,Z4632,Z265,Z265⟩,⟨Z1093,Z5207,Z1093,Z1093⟩,⟨Z2006,Z6146,Z2006,Z2006⟩,⟨Z2882,Z7078,Z2882,Z2882⟩⟩,⟨⟨Z392,(R Z4809 u56 56),Z392,Z392⟩,⟨Z1246,(R Z5408 u56 56),Z1246,Z1246⟩,⟨(R (R Z2202 u108 108) u122 122),(R Z6382 u116 116),(R (R Z2202 u108 108) u122 122),(R (R Z2202 u108 108) u122 122)⟩,⟨(R u128 (R Z3314 u96 96) 128),(R (R Z7299 u16 16) u31 31),(R u128 (R Z3314 u96 96) 128),(R u128 (R Z3314 u96 96) 128)⟩⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u140 140),Z4958,(R (R (R Z591 u16 16) u28 28) u140 140),(R (R (R Z591 u16 16) u28 28) u140 140)⟩,⟨(R u124 (R u92 Z1459 92) 124),(R Z5648 u56 56),(R u124 (R u92 Z1459 92) 124),(R u124 (R u92 Z1459 92) 124)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6732 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3847,(R Z7406 u116 116),Z3847,Z3847⟩⟩⟩,⟨⟨⟨Z159,Z4338,(R (R Z7658 u30 30) u122 122),Z159⟩,⟨Z932,(R Z5121 u78 78),Z932,Z932⟩,⟨Z1864,Z5852,Z1864,Z1864⟩,⟨Z2742,Z6934,Z2742,Z2742⟩⟩,⟨⟨(R Z295 u78 78),(R Z4693 u56 56),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1124,Z5257,Z1124,Z1124⟩,⟨Z2047,(R Z6214 u116 116),Z2047,Z2047⟩,⟨(R u43 Z3011 43),(R Z7139 u30 30),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u65 Z437 65),Z4875,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1292,(R Z5460 u56 56),Z1292,Z1292⟩,⟨(R u107 Z2235 107),Z6452,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3378,(R (R Z7318 u16 16) u122 122),Z3378,Z3378⟩⟩,⟨⟨(R u45 Z634 45),Z5001,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1509,Z5687,Z1509,Z1509⟩,⟨(R u49 Z2490 49),(R (R Z6774 u16 16) u116 116),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z4050 u78 78),(R Z7432 u122 122),(R Z4050 u78 78),(R Z4050 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4118,(R Z7499 u122 122),(R u65 Z29 65)⟩,⟨Z755,(R Z5043 u56 56),Z755,Z755⟩,⟨Z1617,Z5738,Z1617,Z1617⟩,⟨(R u113 Z2521 113),(R Z6820 u30 30),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z187,(R Z4499 u56 56),(R (R Z7782 u30 30) u116 116),Z187⟩,⟨Z995,(R (R Z5161 u56 56) u78 78),Z995,Z995⟩,⟨Z1955,Z5986,Z1955,Z1955⟩,⟨Z2784,Z6979,Z2784,Z2784⟩⟩,⟨⟨(R Z350 u87 87),Z4749,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1145,Z5312,Z1145,Z1145⟩,⟨Z2084,(R (R Z6276 u16 16) u116 116),Z2084,Z2084⟩,⟨Z3158,(R (R Z7179 u16 16) u30 30),Z3158,Z3158⟩⟩,⟨⟨Z501,(R Z4909 u78 78),Z501,Z501⟩,⟨(R u92 Z1344 92),Z5593,(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u109 Z2317 109),(R Z6576 u30 30),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3632,(R (R Z7344 u16 16) u30 30),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4168 u78 78),(R Z7555 u122 122),(R u65 Z62 65)⟩,⟨(R Z828 u96 96),(R (R Z5069 u56 56) u78 78),(R Z828 u96 96),(R Z828 u96 96)⟩,⟨Z1768,Z5805,Z1768,Z1768⟩,⟨Z2575,(R Z6869 u116 116),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z232 65),Z4592,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u92 Z1032 92),(R Z5181 u78 78),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z1985,Z6102,Z1985,Z1985⟩,⟨(R Z2835 u87 87),(R Z7056 u16 16),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z380,Z4772,Z380,Z380⟩,⟨(R u32 (R u23 Z1203 23) 32),Z5372,(R u32 (R u23 Z1203 23) 32),(R u32 (R u23 Z1203 23) 32)⟩,⟨Z2102,(R Z6330 u116 116),Z2102,Z2102⟩,⟨(R u128 Z3241 128),(R Z7239 u30 30),(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4933 u56 56),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u92 Z1394 92),Z5630,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u45 Z2334 45),Z6662,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3795,(R Z7379 u16 16),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4224,(R Z7613 u116 116),(R u65 Z117 65)⟩,⟨Z907,(R Z5094 u78 78),Z907,Z907⟩,⟨(R u107 Z1818 107),(R Z5833 u56 56),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2693 49),(R Z6919 u16 16),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z270,Z4652,Z270,Z270⟩,⟨Z1098,Z5221,Z1098,Z1098⟩,⟨(R Z2021 u167 167),Z6156,(R Z2021 u167 167),(R Z2021 u167 167)⟩,⟨(R u49 Z2902 49),Z7091,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z396,Z4837,Z396,Z396⟩,⟨(R (R Z1252 u87 87) u96 96),(R Z5414 u56 56),(R (R Z1252 u87 87) u96 96),(R (R Z1252 u87 87) u96 96)⟩,⟨(R u43 Z2210 43),Z6402,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3322,(R Z7303 u16 16),Z3322,Z3322⟩⟩,⟨⟨Z602,(R Z4962 u56 56),Z602,Z602⟩,⟨(R (R (R Z1490 u30 30) u31 31) u157 157),Z5657,(R (R (R Z1490 u30 30) u31 31) u157 157),(R (R (R Z1490 u30 30) u31 31) u157 157)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6742,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3866,Z7416,Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z164,Z4434,(R Z7685 u122 122),Z164⟩,⟨(R u23 Z953 23),(R Z5126 u78 78),(R u23 Z953 23),(R u23 Z953 23)⟩,⟨(R (R Z1884 u108 108) u116 116),(R Z5858 u56 56),(R (R Z1884 u108 108) u116 116),(R (R Z1884 u108 108) u116 116)⟩,⟨(R Z2757 u56 56),Z6942,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z299 u78 78),Z4703,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1128,Z5283,Z1128,Z1128⟩,⟨Z2053,(R Z6236 u16 16),Z2053,Z2053⟩,⟨Z3105,(R (R Z7143 u30 30) u122 122),Z3105,Z3105⟩⟩,⟨⟨Z455,(R Z4885 u56 56),Z455,Z455⟩,⟨Z1301,(R Z5477 u56 56),Z1301,Z1301⟩,⟨(R u43 Z2244 43),Z6470,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3488,(R (R Z7324 u16 16) u31 31),Z3488,Z3488⟩⟩,⟨⟨(R u109 Z663 109),Z5010,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1515,Z5692,Z1515,Z1515⟩,⟨(R u49 Z2496 49),Z6781,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z4062,(R Z7455 u30 30),Z4062,Z4062⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31734 ok31734)
