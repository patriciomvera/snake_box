import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s29656 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162431) (lf 57349) (lf 57349)) (node (lf 8560118009301034123400) (lf 123156980039726) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 13893181639) (lf 9371900852629469298742) (lf 13893181639) (lf 13893181639)) (node (lf 16040927463) (lf 1062947375842558002) (lf 16040927463) (lf 16040927463))) (node (node (lf 110512261243017) (lf 3252619) (lf 110512261243017) (lf 110512261243017)) (node (lf 1071953480082866318) (lf 8264852997332330070040) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 15906513101) (lf 122606552842276) (lf 15906513101) (lf 15906513101)) (lf 132507192058063)) (node (node (lf 10268893319) (lf 864780749256523806) (lf 10268893319) (lf 10268893319)) (node (lf 93694038668630720082395158) (lf 783720903766032414) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103367511432038938879508502) (lf 792711603769704462) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 8523800631)) (node (node (lf 1368103) (lf 1144037463741677664) (lf 1368103) (lf 1368103)) (node (lf 35738356244511) (lf 8265006128515753967656) (lf 35738356244511) (lf 35738356244511)) (node (lf 794719) (lf 1044925280483246116) (lf 794719) (lf 794719)) (lf 141304358904001))) (node (node (node (lf 1597579) (lf 3375437) (lf 1597579) (lf 1597579)) (node (lf 8633913991695816810658) (lf 116560715481146) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 57729796874249) (lf 9371954898024021098554) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506789404841) (lf 1153022668267044920) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11476787339) (lf 3383707) (lf 11476787339) (lf 11476787339)) (node (lf 106114751766697) (lf 7527055291976643887128) (lf 106114751766697) (lf 106114751766697)) (node (lf 8191291231262545068174) (lf 127557509644348) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 132507192107217)) (node (node (lf 119307280490633) (lf 95668451344430) (lf 119307280490633) (lf 119307280490633)) (node (lf 1515577) (lf 7600878300367170224158) (lf 1515577) (lf 1515577)) (node (lf 5973385289) (lf 9003056021156922195982) (lf 5973385289) (lf 5973385289)) (lf 113643749955258445950943288)) (node (node (lf 6715398561535624495238) (lf 10201530392) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 69823216672799) (lf 900819992575541302) (lf 69823216672799) (lf 69823216672799)) (node (lf 843877) (lf 9445561719338782097446) (lf 843877) (lf 843877)) (lf 3293449))) (node (node (node (lf 11074183301) (lf 3424599) (lf 11074183301) (lf 11074183301)) (node (lf 34637904994347) (lf 123158724870216) (lf 34637904994347) (lf 34637904994347)) (node (lf 128107668971721) (lf 1080980472223924296) (lf 128107668971721) (lf 128107668971721)) (node (lf 16846266603) (lf 1098986069003108412) (lf 16846266603) (lf 16846266603))) (node (node (lf 113810124955787) (lf 12886237248) (lf 113810124955787) (lf 113810124955787)) (node (lf 1089973376620322978) (lf 1080966175351324696) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 123709085556937) (lf 9002650693891923230728) (lf 123709085556937) (lf 123709085556937)) (lf 9445818464107210014928)) (node (node (lf 12550660251) (lf 900827140340645946) (lf 12550660251) (lf 12550660251)) (node (lf 66524816023593) (lf 7822320294045380313118) (lf 66524816023593) (lf 66524816023593)) (node (lf 761883) (lf 9002839851673342902292) (lf 761883) (lf 761883)) (lf 1144052310303654074)) (node (node (lf 26940786647049) (lf 11544100904) (lf 26940786647049) (lf 26940786647049)) (node (lf 8657575985) (lf 123156846018656) (lf 8657575985) (lf 8657575985)) (node (lf 1990851) (lf 882798990016872490) (lf 1990851) (lf 1990851)) (lf 3227941))) (node (node (node (lf 11208351879) (lf 3342691) (lf 11208351879) (lf 11208351879)) (node (lf 61027123585063) (lf 16107864148) (lf 61027123585063) (lf 61027123585063)) (node (lf 13893197963) (lf 1144037459111116896) (lf 13893197963) (lf 13893197963)) (node (lf 1080994218402152652) (lf 1153055653616320572) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 5704425491) (lf 1597560) (lf 5704425491) (lf 5704425491)) (node (lf 7852236857) (lf 8265096191712208519192) (lf 7852236857) (lf 7852236857)) (node (lf 102762974726248130400632900) (lf 828737102388068360) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 8121131093)) (node (node (lf 6510092319) (lf 1144019869408149568) (lf 6510092319) (lf 6510092319)) (node (lf 34638576115755) (lf 1144001175227400222) (lf 34638576115755) (lf 34638576115755)) (node (lf 1663131) (lf 765702100633337892) (lf 1663131) (lf 1663131)) (lf 1153061709118619870)) (node (node (lf 101716168335497) (lf 12886310976) (lf 101716168335497) (lf 101716168335497)) (node (lf 46734412161093) (lf 131953073258542) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443580645) (lf 936845484885508144) (lf 16443580645) (lf 16443580645)) (lf 3244337)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10994736881380318601250) (lf 102266795671606) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 13893165191) (lf 1144046258962284598) (lf 13893165191) (lf 13893165191)) (node (lf 16040911015) (lf 8560226096787239862322) (lf 16040911015) (lf 16040911015))) (node (node (lf 900812294652502150) (lf 3449251) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 35737416622121) (lf 7084306412609045069848) (lf 35737416622121) (lf 35737416622121)) (node (lf 61028331806735) (lf 116009617293350) (lf 61028331806735) (lf 61028331806735)) (lf 132507191861423)) (node (node (lf 10671546503) (lf 1008913529518686238) (lf 10671546503) (lf 10671546503)) (node (lf 101717107957927) (lf 94568604172318) (lf 101717107957927) (lf 101717107957927)) (node (lf 2023641) (lf 9002839848374808018958) (lf 2023641) (lf 2023641)) (lf 17114783975)) (node (node (lf 88858040197222780681601030) (lf 92369177608216) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 69823350956087) (lf 1080976072029863976) (lf 69823350956087) (lf 69823350956087)) (node (lf 1843423) (lf 1153011673150750756) (lf 1843423) (lf 1843423)) (lf 141304291786944))) (node (node (node (lf 2483101701) (lf 3359055) (lf 2483101701) (lf 2483101701)) (node (lf 97318390292645) (lf 139650460008506) (lf 97318390292645) (lf 97318390292645)) (node (lf 99135754527527676485861384) (lf 900825486644019264) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1080992019110461640) (lf 9445831945212029468728) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1679499) (lf 3539327) (lf 1679499) (lf 1679499)) (node (lf 864788446912544936) (lf 7527091320773662916632) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1712209) (lf 130856044576828) (lf 1712209) (lf 1712209)) (lf 132507192074417)) (node (node (lf 972861642219094152) (lf 900827140072210486) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 35737953558569) (lf 7084387480700872769566) (lf 35737953558569) (lf 35737953558569)) (node (lf 8120967257) (lf 738671706776043540) (lf 8120967257) (lf 8120967257)) (lf 113643749955257345633878072)) (node (node (lf 8486322024707295297670) (lf 95668115193886) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 35738356260921) (lf 100067101835318) (lf 35738356260921) (lf 35738356260921)) (node (lf 1892581) (lf 1044926379994873894) (lf 1892581) (lf 1892581)) (lf 3211535))) (node (node (node (lf 1006706695) (lf 3440987) (lf 1006706695) (lf 1006706695)) (node (lf 26941189316623) (lf 113263388508236) (lf 26941189316623) (lf 26941189316623)) (node (lf 8560262142083443769540) (lf 954875279242330188) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040943819) (lf 1071971067906097212) (lf 16040943819) (lf 16040943819))) (node (node (lf 113811198697607) (lf 13826023502) (lf 113811198697607) (lf 113811198697607)) (node (lf 4094107699) (lf 7527136356769936703512) (lf 4094107699) (lf 4094107699)) (node (lf 1008921229322191048) (lf 738665109706276872) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 9445818464106941382832)) (node (node (lf 1810581) (lf 131954483085370) (lf 1810581) (lf 1810581)) (node (lf 106115288719513) (lf 7822338308443889827870) (lf 106115288719513) (lf 106115288719513)) (node (lf 104576584825608356753915930) (lf 1044916484390223892) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 7852630077)) (node (node (lf 57727112224777) (lf 105564391079976) (lf 57727112224777) (lf 57727112224777)) (node (lf 140750441873584) (lf 139649520484472) (lf 140750441873584) (lf 140750441873584)) (node (lf 1876069) (lf 1071950177185005610) (lf 1876069) (lf 1876069)) (lf 3211559))) (node (node (node (lf 7305658333200028598407) (lf 3309929) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 97318524510351) (lf 15033368672) (lf 97318524510351) (lf 97318524510351)) (node (lf 59928551710789) (lf 1004393985495842824) (lf 59928551710789) (lf 59928551710789)) (node (lf 1080994217999302828) (lf 9003083072441500418116) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 14295408787) (lf 819744752580083736) (lf 14295408787) (lf 14295408787)) (node (lf 4093943829) (lf 1080987066072563736) (lf 4093943829) (lf 4093943829)) (node (lf 134704738771141) (lf 936823494652952584) (lf 134704738771141) (lf 134704738771141)) (lf 134706416615636)) (node (node (lf 352291) (lf 1144024269602144328) (lf 352291) (lf 352291)) (node (lf 102816283967642) (lf 7084369471799921393704) (lf 102816283967642) (lf 102816283967642)) (node (lf 6510321749) (lf 6789203550022498926628) (lf 6510321749) (lf 6510321749)) (lf 2105473)) (node (node (lf 97318121808009) (lf 14228488276) (lf 97318121808009) (lf 97318121808009)) (node (lf 117111747322053) (lf 7822257256844736544822) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676933) (lf 1098975073886765104) (lf 15906676933) (lf 15906676933)) (lf 3424565)))) (node (node (node (node (lf 1335429) (lf 3293509) (lf 1335429) (lf 1335429)) (node (lf 102816082665643) (lf 116560447045686) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535120453701) (lf 9371810782835944980538) (lf 44535120453701) (lf 44535120453701)) (node (lf 1908841) (lf 936849882932019256) (lf 1908841) (lf 1908841))) (node (node (lf 5033287691) (lf 3219847) (lf 5033287691) (lf 5033287691)) (node (lf 167130062790702) (lf 783720903363379224) (lf 167130062790702) (lf 167130062790702)) (node (lf 100949364644900102929465358) (lf 122607358148656) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 9372026984762366017742)) (node (node (lf 1253401) (lf 1144021518340046878) (lf 1253401) (lf 1253401)) (node (lf 135802102669479) (lf 7527055295275178770462) (lf 135802102669479) (lf 135802102669479)) (node (lf 2023647) (lf 936826793187835918) (lf 2023647) (lf 2023647)) (lf 66528440393833)) (node (node (lf 88859811120685952352403462) (lf 102264782405656) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 34638576148527) (lf 1008898683561574440) (lf 34638576148527) (lf 34638576148527)) (node (lf 1843297) (lf 9445831934216913190948) (lf 1843297) (lf 1843297)) (lf 3227907))) (node (node (node (lf 4630814725) (lf 3244369) (lf 4630814725) (lf 4630814725)) (node (lf 15906218155) (lf 116561118134336) (lf 15906218155) (lf 15906218155)) (node (lf 128107132035271) (lf 1080987068756918336) (lf 128107132035271) (lf 128107132035271)) (node (lf 1080992019110232232) (lf 129749620342844) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 112161729888388) (lf 13087522846) (lf 112161729888388) (lf 112161729888388)) (node (lf 1466419) (lf 1080963976328036376) (lf 1466419) (lf 1466419)) (node (lf 53331750395977) (lf 140746079068220) (lf 53331750395977) (lf 53331750395977)) (lf 132507057856721)) (node (node (lf 972878684850651272) (lf 1008913531129298998) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 66524279136281) (lf 8264979101420431556638) (lf 66524279136281) (lf 66524279136281)) (node (lf 15101272277) (lf 792714902304587796) (lf 15101272277) (lf 15101272277)) (lf 1007675)) (node (node (lf 22542605918217) (lf 109961766567966) (lf 22542605918217) (lf 22542605918217)) (node (lf 70922862583865) (lf 131953878990906) (lf 70922862583865) (lf 70922862583865)) (node (lf 1876131) (lf 1153012772662378534) (lf 1876131) (lf 1876131)) (lf 3408153))) (node (node (node (lf 2617368583) (lf 3408225) (lf 2617368583) (lf 2617368583)) (node (lf 61026184060943) (lf 13691191372) (lf 61026184060943) (lf 61026184060943)) (node (lf 8560262142083443769480) (lf 1080987070099095636) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9224444023324234301610) (lf 1071984262045827132) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 927837190347636870) (lf 15033720928) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 4094058533) (lf 7822320290746845429784) (lf 4094058533) (lf 4094058533)) (node (lf 1080987069898653896) (lf 747672308961034248) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 16846332147)) (node (node (lf 4228112399) (lf 900827140743299136) (lf 4228112399) (lf 4228112399)) (node (lf 105565532897432) (lf 9371873817837565493278) (lf 105565532897432) (lf 105565532897432)) (node (lf 2056413) (lf 1153002877057728532) (lf 2056413) (lf 2056413)) (lf 14020102020550485573692)) (node (node (lf 57728185999369) (lf 116559507521576) (lf 57728185999369) (lf 57728185999369)) (node (lf 140750441873584) (lf 8265006131814288850990) (lf 140750441873584) (lf 140750441873584)) (node (lf 7047258149) (lf 9445831937515448074282) (lf 7047258149) (lf 7047258149)) (lf 3162411))) (node (node (node (lf 9740205152082650513412) (lf 3244397) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 131403519221903) (lf 17046683768) (lf 131403519221903) (lf 131403519221903)) (node (lf 12249052440094493458500) (lf 1044957718224109576) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 13503584176538450182190) (lf 9445831971600308535400) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 14295408773) (lf 1008913529116033048) (lf 14295408773) (lf 14295408773)) (node (lf 11363716799950966112292) (lf 1143997876692516888) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 8117540287063797563540) (lf 1098953083654209544) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 134706416615636)) (node (node (lf 1466531) (lf 1008922877850550356) (lf 1466531) (lf 1466531)) (node (lf 1126002723126591642) (lf 9371765736944066543656) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 761941) (lf 828752495416639524) (lf 761941) (lf 761941)) (lf 70927023808609)) (node (node (lf 128104447385737) (lf 17047060606) (lf 128104447385737) (lf 128104447385737)) (node (lf 117111747289221) (lf 864791192066850870) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369543845) (lf 1062946276330946608) (lf 15369543845) (lf 15369543845)) (lf 3408183)))) (node (node (node (node (lf 1335431) (lf 3408201) (lf 1335431) (lf 1335431)) (node (lf 129205167038635) (lf 139650191573046) (lf 129205167038635) (lf 129205167038635)) (node (lf 57729796874309) (lf 1080980471284400186) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807751456828358694338600) (lf 1098979471933276216) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1171595) (lf 3441021) (lf 1171595) (lf 1171595)) (node (lf 132503030849709) (lf 1008900884732313624) (lf 132503030849709) (lf 132503030849709)) (node (lf 131405532717255) (lf 1098979471933464632) (lf 131405532717255) (lf 131405532717255)) (lf 9372026984762097385646)) (node (node (lf 84122774184073) (lf 1144021519011135528) (lf 84122774184073) (lf 84122774184073)) (node (lf 1107986675685277862) (lf 6863008537417445982238) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 2023575) (lf 1098956382189092878) (lf 2023575) (lf 2023575)) (lf 66528306077753)) (node (node (lf 100616656707719) (lf 113259898847256) (lf 100616656707719) (lf 100616656707719)) (node (lf 69823216705583) (lf 900815594529030190) (lf 69823216705583) (lf 69823216705583)) (node (lf 1013431976714764496) (lf 9445525690541763067942) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3350935))) (node (node (node (lf 13221568645) (lf 3473749) (lf 13221568645) (lf 13221568645)) (node (lf 15906218149) (lf 139650862661696) (lf 15906218149) (lf 15906218149)) (node (lf 114912455598217) (lf 1144046259633373248) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315742763) (lf 936856480001851452) (lf 7315742763) (lf 7315742763))) (node (node (lf 43433863667727) (lf 12215148598) (lf 43433863667727) (lf 43433863667727)) (node (lf 133603213631667) (lf 7527109335172172431384) (lf 133603213631667) (lf 133603213631667)) (node (lf 132505178595533) (lf 1098994320709419076) (lf 132505178595533) (lf 132505178595533)) (lf 141303419314385)) (node (node (lf 1269899) (lf 1144014371850010678) (lf 1269899) (lf 1269899)) (node (lf 3825541145) (lf 7527136360068471586846) (lf 3825541145) (lf 3825541145)) (node (lf 15101272217) (lf 801722101559345172) (lf 15101272217) (lf 15101272217)) (lf 17114816747)) (node (node (lf 57727649128487) (lf 123155906297886) (lf 57727649128487) (lf 57727649128487)) (node (lf 4362575929) (lf 1008922876307046484) (lf 4362575929) (lf 4362575929)) (node (lf 1892515) (lf 8707664936990316838954) (lf 1892515) (lf 1892515)) (lf 3490079))) (node (node (node (lf 10134560903) (lf 3514795) (lf 10134560903) (lf 10134560903)) (node (lf 34637770743823) (lf 16107814990) (lf 34637770743823) (lf 34637770743823)) (node (lf 5167996939) (lf 1144046260975550548) (lf 5167996939) (lf 5167996939)) (node (lf 132507057873069) (lf 1099008059235991612) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10134659219) (lf 1966243) (lf 10134659219) (lf 10134659219)) (node (lf 7852154917) (lf 8265060162915189489688) (lf 7852154917) (lf 7852154917)) (node (lf 1990867) (lf 8560081958509419560968) (lf 1990867) (lf 1990867)) (lf 9224480056519836713138)) (node (node (lf 122056462221454) (lf 954870336271843392) (lf 122056462221454) (lf 122056462221454)) (node (lf 1531963) (lf 1080987066475216926) (lf 1531963) (lf 1531963)) (node (lf 1728715) (lf 6494001601647080685604) (lf 1728715) (lf 1728715)) (lf 115457138711704186634616894)) (node (node (lf 128104447402149) (lf 139649252048936) (lf 128104447402149) (lf 128104447402149)) (node (lf 1614019) (lf 8265060175009817395246) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 9002839867066505691184) (lf 7852564549) (lf 7852564549)) (lf 3326251))) (node (node (node (lf 92919001325703) (lf 3211631) (lf 92919001325703) (lf 92919001325703)) (node (lf 131403384938639) (lf 6862900447727854010392) (lf 131403384938639) (lf 131403384938639)) (node (lf 13758980293) (lf 1098959680724262932) (lf 13758980293) (lf 13758980293)) (lf 140203907735787)) (node (node (lf 3691192343) (lf 83570937323544) (lf 3691192343) (lf 3691192343)) (node (lf 34638441930791) (lf 7084306415907579953182) (lf 34638441930791) (lf 34638441930791)) (node (lf 974937) (lf 666610814203101198) (lf 974937) (lf 974937)) (lf 8523817079)) (node (node (lf 1026915284316102818) (lf 131956429054048) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 499771) (lf 7379562412976084877352) (lf 499771) (lf 499771)) (node (lf 1843421) (lf 9445561718239270469668) (lf 1843421) (lf 1843421)) (lf 8658034753)) (node (node (lf 128105521160329) (lf 109962840309806) (lf 128105521160329) (lf 128105521160329)) (node (lf 8412670172895966150788) (lf 8265060179407863906358) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047274535) (lf 9445831940813982957616) (lf 7047274535) (lf 7047274535)) (lf 3391803))))) (node (node (node (node (node (lf 90117) (lf 3350935) (lf 90117) (lf 90117)) (node (lf 8560118009301034107016) (lf 16107552814) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 15503794375) (lf 1080987068085829686) (lf 15503794375) (lf 15503794375)) (node (lf 16577798375) (lf 1098976173398392882) (lf 16577798375) (lf 16577798375))) (node (node (lf 756688309476966532) (lf 3375481) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1071953480082833550) (lf 711652312061558808) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 15906480325) (lf 1044951123033391140) (lf 15906480325) (lf 15906480325)) (lf 132507192058031)) (node (node (lf 12282175639) (lf 918841536971112478) (lf 12282175639) (lf 12282175639)) (node (lf 93696104730989123407855638) (lf 927836091842150430) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777875) (lf 792711603903922190) (lf 1777875) (lf 1777875)) (lf 7986798647)) (node (node (lf 30239724216359) (lf 16107724920) (lf 30239724216359) (lf 30239724216359)) (node (lf 69823350956091) (lf 864783495485456424) (lf 69823350956091) (lf 69823350956091)) (node (lf 778319) (lf 1062939679261163556) (lf 778319) (lf 778319)) (lf 141304358772929))) (node (node (node (lf 1335443) (lf 3391821) (lf 1335443) (lf 1335443)) (node (lf 8633859947400709554314) (lf 123157785346106) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 99135754527527676485877828) (lf 1144046259230720058) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 132506789388489) (lf 9002893914660080746552) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 13624270987) (lf 3408255) (lf 13624270987) (lf 13624270987)) (node (lf 132503030833321) (lf 1080959578281459736) (lf 132503030833321) (lf 132503030833321)) (node (lf 8781650092566125297806) (lf 127558314950716) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 132507192107185)) (node (node (lf 119309428007061) (lf 837769597188259894) (lf 119309428007061) (lf 119309428007061)) (node (lf 4362543159) (lf 7822239229252087496734) (lf 4362543159) (lf 4362543159)) (node (lf 8120901717) (lf 9445831922122285285390) (lf 8120901717) (lf 8120901717)) (lf 113643749955258445950812216)) (node (node (lf 8486322024707362447522) (lf 139648178307096) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 69823216607263) (lf 918834391085056054) (lf 69823216607263) (lf 69823216607263)) (node (lf 876645) (lf 91263626346534) (lf 876645) (lf 876645)) (lf 3326217))) (node (node (node (lf 13221666949) (lf 3490135) (lf 13221666949) (lf 13221666949)) (node (lf 26941189349391) (lf 16107765832) (lf 26941189349391) (lf 26941189349391)) (node (lf 119311039013001) (lf 1080987069293789256) (lf 119311039013001) (lf 119311039013001)) (node (lf 15906726091) (lf 1153029265336860732) (lf 15906726091) (lf 15906726091))) (node (node (lf 113811198697611) (lf 13087801408) (lf 113811198697611) (lf 113811198697611)) (node (lf 1089971177395601554) (lf 837753101628162072) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 132505178579145) (lf 666607515668217864) (lf 132505178579145) (lf 132505178579145)) (lf 9445818464107210014896)) (node (node (lf 12550627475) (lf 954870335869190202) (lf 12550627475) (lf 12550627475)) (node (lf 66524816023577) (lf 8265042151815214858270) (lf 66524816023577) (lf 66524816023577)) (node (lf 679963) (lf 81368021696532) (lf 679963) (lf 679963)) (lf 8255348845)) (node (node (lf 57727649128485) (lf 95668786282536) (lf 57727649128485) (lf 57727649128485)) (node (lf 96718788228421268288241712) (lf 1144037462198173792) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1990819) (lf 936842186350624810) (lf 1990819) (lf 1990819)) (lf 3309861))) (node (node (node (lf 13355835527) (lf 3178857) (lf 13355835527) (lf 13355835527)) (node (lf 61026049777679) (lf 14228062292) (lf 61026049777679) (lf 61026049777679)) (node (lf 8634004080183119200394) (lf 139654083887224) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1080994218402152620) (lf 1044949469739221054) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 5704458261) (lf 17046986878) (lf 5704458261) (lf 5704458261)) (node (lf 3825508373) (lf 1080980469002698776) (lf 3825508373) (lf 3825508373)) (node (lf 102762089264516544363790356) (lf 9445561702846107680776) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 991349)) (node (node (lf 6510092313) (lf 1144021520621748288) (lf 6510092313) (lf 6510092313)) (node (lf 94905178124558541550665754) (lf 6715398561528040243240) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2056347) (lf 792723698397610020) (lf 2056347) (lf 2056347)) (lf 1153061709118554334)) (node (node (lf 128105521160359) (lf 13423181896) (lf 128105521160359) (lf 128105521160359)) (node (lf 97926681079912863791333380) (lf 1144009971320422446) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241477) (lf 1044931877553012784) (lf 15638241477) (lf 15638241477)) (lf 3326257)))) (node (node (node (node (lf 1106053) (lf 3178821) (lf 1106053) (lf 1106053)) (node (lf 10994736874783047434250) (lf 105565330604086) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 15503777927) (lf 7379562422871689527354) (lf 15503777927) (lf 15503777927)) (node (lf 16577781927) (lf 9445831941913494585394) (lf 16577781927) (lf 16577781927))) (node (node (lf 900812294652502148) (lf 3506553) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1369129474381430824) (lf 8264898033328603856920) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 61028197523471) (lf 122606687060006) (lf 61028197523471) (lf 61028197523471)) (lf 140203773485231)) (node (node (lf 12282224791) (lf 131954482855966) (lf 12282224791) (lf 12282224791)) (node (lf 101717107957911) (lf 1144008873956327454) (lf 101717107957911) (lf 101717107957911)) (node (lf 1777815) (lf 9445561706144642564110) (lf 1777815) (lf 1777815)) (lf 17114783927)) (node (node (lf 88859811120685952419553314) (lf 11543969816) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 35738356146207) (lf 8265096200508301541416) (lf 35738356146207) (lf 35738356146207)) (node (lf 1827023) (lf 1098968476817014820) (lf 1827023) (lf 1827023)) (lf 141304291655872))) (node (node (node (lf 4630585349) (lf 3440975) (lf 4630585349) (lf 4630585349)) (node (lf 11879686315) (lf 109964048269376) (lf 11879686315) (lf 11879686315)) (node (lf 114912455614661) (lf 9371846814931498893376) (lf 114912455614661) (lf 114912455614661)) (node (lf 1080992019110461608) (lf 107756703432764) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1417349) (lf 10939990040) (lf 1417349) (lf 1417349)) (node (lf 1080961229026328744) (lf 7600878297068635340824) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 44535523156041) (lf 134154579509308) (lf 44535523156041) (lf 44535523156041)) (lf 141303419363537)) (node (node (lf 972878684850667668) (lf 918841538581725238) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 35737953558553) (lf 7379535385880762466334) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510288921) (lf 9002749779680795328532) (lf 6510288921) (lf 6510288921)) (lf 2056315)) (node (node (lf 1384489) (lf 100066161770526) (lf 1384489) (lf 1384489)) (node (lf 4362592317) (lf 1144014372453990454) (lf 4362592317) (lf 4362592317)) (node (lf 1925349) (lf 1062940778772791334) (lf 1925349) (lf 1925349)) (lf 3244303))) (node (node (node (lf 1543577607) (lf 3490139) (lf 1543577607) (lf 1543577607)) (node (lf 61026184060967) (lf 116561923440716) (lf 61026184060967) (lf 61026184060967)) (node (lf 7969930299079227113608) (lf 1080987069562224716) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040943787) (lf 1098992666072973372) (lf 16040943787) (lf 16040943787))) (node (node (lf 113811198828687) (lf 14228414548) (lf 113811198828687) (lf 113811198828687)) (node (lf 3825623077) (lf 8265006119719660945432) (lf 3825623077) (lf 3825623077)) (node (lf 1080978823360118984) (lf 8560027915313891016712) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 9445818463007429755056)) (node (node (lf 14765211796) (lf 102265521111098) (lf 14765211796) (lf 14765211796)) (node (lf 101717107875993) (lf 918821193455861790) (lf 101717107875993) (lf 101717107875993)) (node (lf 1827037) (lf 1062930883168141332) (lf 1827037) (lf 1827037)) (lf 14020102023849557459036)) (node (node (lf 31339370061833) (lf 109962437656616) (lf 31339370061833) (lf 31339370061833)) (node (lf 17181450424) (lf 8264961095818015064110) (lf 17181450424) (lf 17181450424)) (node (lf 7315726437) (lf 1098971775351881770) (lf 7315726437) (lf 7315726437)) (lf 3227943))) (node (node (node (lf 1122313) (lf 3342697) (lf 1122313) (lf 1122313)) (node (lf 131403519221931) (lf 139653010145376) (lf 131403519221931) (lf 131403519221931)) (node (lf 59928820162629) (lf 1004399483054063624) (lf 59928820162629) (lf 59928820162629)) (node (lf 1957999) (lf 9445831951809099235396) (lf 1957999) (lf 1957999))) (node (node (lf 10268876933) (lf 837759151089598488) (lf 10268876933) (lf 10268876933)) (node (lf 7852236837) (lf 1008889887468552216) (lf 7852236837) (lf 7852236837)) (node (lf 134704738771093) (lf 1044909887320457224) (lf 134704738771093) (lf 134704738771093)) (lf 16443654372)) (node (node (lf 1351843) (lf 954875284275494988) (lf 1351843) (lf 1351843)) (node (lf 137451504287914) (lf 8264961092519480180776) (lf 137451504287914) (lf 137451504287914)) (node (lf 6510321741) (lf 801730897652367396) (lf 6510321741) (lf 6510321741)) (lf 8658083961)) (node (node (lf 128104984289445) (lf 15033794656) (lf 128104984289445) (lf 128104984289445)) (node (lf 125908377215173) (lf 8264979114614571089974) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906676901) (lf 1153018270220517424) (lf 15906676901) (lf 15906676901)) (lf 3506485)))) (node (node (node (node (lf 1597573) (lf 3342661) (lf 1597573) (lf 1597573)) (node (lf 96218878664843) (lf 123157516910646) (lf 96218878664843) (lf 96218878664843)) (node (lf 57729259987013) (lf 8265060181606887161914) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500509225) (lf 1044936275599523896) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 2885902347) (lf 3375485) (lf 2885902347) (lf 2885902347)) (node (lf 1369129474381430824) (lf 819749700382408728) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 131405666967755) (lf 1044957720908464176) (lf 131405666967755) (lf 131405666967755)) (lf 9372026984762366017710)) (node (node (lf 1677893641) (lf 878307491728326696) (lf 1677893641) (lf 1677893641)) (node (lf 100617327796375) (lf 7822203200455068467230) (lf 100617327796375) (lf 100617327796375)) (node (lf 1826967) (lf 1044913185855340558) (lf 1826967) (lf 1826967)) (lf 70926621139049)) (node (node (lf 100617059377319) (lf 105563317338136) (lf 100617059377319) (lf 100617059377319)) (node (lf 34638576148511) (lf 9371954888128416448552) (lf 34638576148511) (lf 34638576148511)) (node (lf 8657838161) (lf 765703200144965670) (lf 8657838161) (lf 8657838161)) (lf 3252619))) (node (node (node (lf 1122437) (lf 3375445) (lf 1122437) (lf 1122437)) (node (lf 11879686309) (lf 123158187999296) (lf 11879686309) (lf 11879686309)) (node (lf 114912455614601) (lf 1008911877701107776) (lf 114912455614601) (lf 114912455614601)) (node (lf 1080992018976014504) (lf 130849266188348) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1171471) (lf 1409187) (lf 1171471) (lf 1171471)) (node (lf 3959873587) (lf 819738703118647320) (lf 3959873587) (lf 3959873587)) (node (lf 1513254010252525640) (lf 140752454680636) (lf 1513254010252525640) (lf 1513254010252525640)) (lf 132507057856689)) (node (node (lf 3959676955) (lf 131953610481718) (lf 3959676955) (lf 3959676955)) (node (lf 4362543145) (lf 1080966175753977886) (lf 4362543145) (lf 4362543145)) (node (lf 14564368585) (lf 792714902438805524) (lf 14564368585) (lf 14564368585)) (lf 8523833459)) (node (node (lf 57727112241189) (lf 112160789856286) (lf 57727112241189) (lf 57727112241189)) (node (lf 4362592305) (lf 102266125090874) (lf 4362592305) (lf 4362592305)) (node (lf 1925351) (lf 1098969576328642598) (lf 1925351) (lf 1925351)) (lf 3490073))) (node (node (node (lf 2617434119) (lf 3440993) (lf 2617434119) (lf 2617434119)) (node (lf 34637770743847) (lf 139651667968076) (lf 34637770743847) (lf 34637770743847)) (node (lf 8560262142083443753096) (lf 1008922872817385556) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1941613) (lf 1099005860212703292) (lf 1941613) (lf 1941613))) (node (node (lf 927837191354310794) (lf 15033172035) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 4094058517) (lf 1080973871932833816) (lf 4094058517) (lf 4094058517)) (node (lf 696403) (lf 8560036922513145774088) (lf 696403) (lf 696403)) (lf 16443662515)) (node (node (lf 86441664369572064459407374) (lf 918841539252813888) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 101717040758936) (lf 8265096195010743402526) (lf 101717040758936) (lf 101717040758936)) (node (lf 1810587) (lf 1098959680723992596) (lf 1810587) (lf 1810587)) (lf 2089087)) (node (node (lf 97318121824421) (lf 123156577386536) (lf 97318121824421) (lf 97318121824421)) (node (lf 565315) (lf 1080969475362652206) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 828759092486406192) (lf 7852630117) (lf 7852630117)) (lf 3195179))) (node (node (node (lf 79791760605869319544422404) (lf 3309933) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 96218744414351) (lf 774706007527112728) (lf 96218744414351) (lf 96218744414351)) (node (lf 12249124504285802504266) (lf 1098994316682887176) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 13503516619794991923246) (lf 9445831973799331790956) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 954846693886673028) (lf 131954482806808) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11363716799950966112276) (lf 6420223629252828135454) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 9003002018649834406036) (lf 1152996279987961864) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16443539668)) (node (node (lf 10773348921001831055364) (lf 131955624009812) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1126002723126591642) (lf 7084387486198430908456) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 761933) (lf 828752495550857252) (lf 761933) (lf 761933)) (lf 70927023808577)) (node (node (lf 101716705222793) (lf 100067235512366) (lf 101716705222793) (lf 101716705222793)) (node (lf 8412670172896167502018) (lf 9371810780636921724982) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9003074085041038983332) (lf 1098975073886781488) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3424567)))) (node (node (node (node (lf 1597575) (lf 3424585) (lf 1597575) (lf 1597575)) (node (lf 102816082649227) (lf 105565599039546) (lf 102816082649227) (lf 102816082649227)) (node (lf 44535120437257) (lf 9371900854828492554298) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282196222757367775272) (lf 1153022668267028536) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1269899) (lf 3506557) (lf 1269899) (lf 1269899)) (node (lf 106114751783081) (lf 131952939302936) (lf 106114751783081) (lf 106114751783081)) (node (lf 131405532717199) (lf 1098979471933562936) (lf 131405532717199) (lf 131405532717199)) (lf 9372022478413690945710)) (node (node (lf 101715094462613) (lf 13087637624) (lf 101715094462613) (lf 101715094462613)) (node (lf 1107986675685277846) (lf 7084369466302363254814) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 9076798002143725928598) (lf 1152999578522845198) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 70926621024313)) (node (node (lf 127005875314855) (lf 116558433779736) (lf 127005875314855) (lf 127005875314855)) (node (lf 69823216705567) (lf 918829993038544942) (lf 69823216705567) (lf 69823216705567)) (node (lf 1153045214564942040) (lf 801731997298212902) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3547567))) (node (node (node (lf 1220741) (lf 3490133) (lf 1220741) (lf 1220741)) (node (lf 1062946280693907620) (lf 112163608428616) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 128107668906181) (lf 1144019866925072448) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449960491) (lf 1044942872669356092) (lf 7449960491) (lf 7449960491))) (node (node (lf 9961448981879698046982) (lf 13087719478) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 133602945163411) (lf 7600896311467144855576) (lf 133602945163411) (lf 133602945163411)) (node (lf 123709085573321) (lf 1099005866588143720) (lf 123709085573321) (lf 123709085573321)) (lf 141303419314353)) (node (node (lf 1532059) (lf 1144021519950659638) (lf 1532059) (lf 1532059)) (node (lf 8120639529) (lf 7822284265248361283614) (lf 8120639529) (lf 8120639529)) (node (lf 14564270233) (lf 9002812830075578630164) (lf 14564270233) (lf 14564270233)) (lf 17114816699)) (node (node (lf 31338833174537) (lf 16107421726) (lf 31338833174537) (lf 31338833174537)) (node (lf 4362575921) (lf 131955623821396) (lf 4362575921) (lf 4362575921)) (node (lf 1990891) (lf 828755793951522858) (lf 1990891) (lf 1990891)) (lf 3522847))) (node (node (node (lf 11208302727) (lf 3162467) (lf 11208302727) (lf 11208302727)) (node (lf 61027123585067) (lf 13825409102) (lf 61027123585067) (lf 61027123585067)) (node (lf 99740291179273090748661770) (lf 1144030862041350228) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132507057823949) (lf 1153051255569743932) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 12013707411) (lf 1966147) (lf 12013707411) (lf 12013707411)) (node (lf 7852154901) (lf 1080976070956122136) (lf 7852154901) (lf 7852154901)) (node (lf 1728659) (lf 9445525674049088651272) (lf 1728659) (lf 1728659)) (lf 2007157)) (node (node (lf 999886538786652302) (lf 1008913531800387648) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 34638710399027) (lf 1008893186003435550) (lf 34638710399027) (lf 34638710399027)) (node (lf 2056403) (lf 747687702123823140) (lf 2056403) (lf 2056403)) (lf 141304358985967)) (node (node (lf 101716705222823) (lf 11678351406) (lf 101716705222823) (lf 101716705222823)) (node (lf 1630403) (lf 1080987067548958766) (lf 1630403) (lf 1630403)) (node (lf 7852564517) (lf 9445561724836340236336) (lf 7852564517) (lf 7852564517)) (lf 3359023))) (node (node (node (lf 110511187370119) (lf 3244399) (lf 110511187370119) (lf 110511187370119)) (node (lf 792729753094504590) (lf 7379409281792660979736) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 15906480331) (lf 1004393987374891044) (lf 15906480331) (lf 15906480331)) (lf 132507192090831)) (node (node (lf 3691241495) (lf 1144021517937393688) (lf 3691241495) (lf 3691241495)) (node (lf 31339772698647) (lf 8264898036627138740254) (lf 31339772698647) (lf 31339772698647)) (node (lf 729111) (lf 738668408241160206) (lf 729111) (lf 729111)) (lf 8121147495)) (node (node (lf 8412490009117514285188) (lf 131956429316192) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 532541) (lf 7527136365566029725736) (lf 532541) (lf 532541)) (node (lf 14832804045) (lf 90164114718756) (lf 14832804045) (lf 14832804045)) (lf 8657838145)) (node (node (lf 6789194545579406164104) (lf 112161863598126) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1630279) (lf 8265069186607118663734) (lf 1630279) (lf 1630279)) (node (lf 7449927719) (lf 828760191998033970) (lf 7449927719) (lf 7449927719)) (lf 3440955))))) (node (node (node (node (node (lf 548869) (lf 3375425) (lf 548869) (lf 548869)) (node (lf 1400875) (lf 11677925422) (lf 1400875) (lf 1400875)) (node (lf 13490512007) (lf 1008906380142968886) (lf 13490512007) (lf 13490512007)) (node (lf 15638257863) (lf 1153019369732145202) (lf 15638257863) (lf 15638257863))) (node (node (lf 900803497552822404) (lf 3408249) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1071952929991475342) (lf 9371657641756916432920) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8707854109071898132676) (lf 1044957720103157796) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 140203907735759)) (node (node (lf 10671546515) (lf 954870333990141982) (lf 10671546515) (lf 10671546515)) (node (lf 93696104703966975552176150) (lf 954857689606422558) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1827033) (lf 828740400788733966) (lf 1827033) (lf 1827033)) (lf 17114783987)) (node (node (lf 30239321546759) (lf 139654084452478) (lf 30239321546759) (lf 30239321546759)) (node (lf 35738356211759) (lf 9371810772940340330536) (lf 35738356211759) (lf 35738356211759)) (node (lf 1040479) (lf 1071946878650122276) (lf 1040479) (lf 1040479)) (lf 141303419248833))) (node (node (node (lf 1597587) (lf 3457357) (lf 1597587) (lf 1597587)) (node (lf 8633913990596238000266) (lf 16107651130) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 99135164195684672269221896) (lf 7600959383852160712768) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 132506789388457) (lf 9003056044246666379320) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 13624500363) (lf 3441023) (lf 13624500363) (lf 13624500363)) (node (lf 132504104607917) (lf 783709906099617816) (lf 132504104607917) (lf 132504104607917)) (node (lf 8781650092566125265038) (lf 129756532932668) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 141303419363561)) (node (node (lf 119309428007049) (lf 878304194132918326) (lf 119309428007049) (lf 119309428007049)) (node (lf 3825655833) (lf 8264961087021922041886) (lf 3825655833) (lf 3825655833)) (node (lf 5973385241) (lf 6567779561946705330196) (lf 5973385241) (lf 5973385241)) (lf 113643491687329514818043960)) (node (node (lf 8486285992611741450374) (lf 92369580261406) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 96114251527134608856891422) (lf 927841590339813430) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (node (lf 876647) (lf 882796790993616934) (lf 876647) (lf 876647)) (lf 3490059))) (node (node (node (lf 13221798021) (lf 3359067) (lf 13221798021) (lf 13221798021)) (node (lf 61026184060971) (lf 13422755912) (lf 61026184060971) (lf 61026184060971)) (node (lf 128107132035209) (lf 131954818089032) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906726059) (lf 1044949469739221052) (lf 15906726059) (lf 15906726059))) (node (node (lf 96217938911367) (lf 13423370312) (lf 96217938911367) (lf 96217938911367)) (node (lf 1089973376418857106) (lf 9371783742546483036184) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 132506252353741) (lf 6125057697579801018376) (lf 132506252353741) (lf 132506252353741)) (lf 8892402629997261095088)) (node (node (lf 12550627467) (lf 1008908582051905594) (lf 12550627467) (lf 12550627467)) (node (lf 66524279021593) (lf 900806794946347038) (lf 66524279021593) (lf 66524279021593)) (node (lf 1007691) (lf 882786895388966932) (lf 1007691) (lf 1007691)) (lf 8658002029)) (node (node (lf 31338833158153) (lf 100066832859176) (lf 31338833158153) (lf 31338833158153)) (node (lf 141300197695665) (lf 16107536504) (lf 141300197695665) (lf 141300197695665)) (node (lf 1597603) (lf 1044928579018129450) (lf 1597603) (lf 1597603)) (lf 3326245))) (node (node (node (lf 11208417415) (lf 3211625) (lf 11208417415) (lf 11208417415)) (node (lf 91277957943850287122137102) (lf 139652204838996) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1679437) (lf 950349690455752712) (lf 1679437) (lf 1679437)) (node (lf 1080994218401956012) (lf 1099005860212703294) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 5704425477) (lf 17047249022) (lf 5704425477) (lf 5704425477)) (node (lf 7852204069) (lf 954846691940007960) (lf 7852204069) (lf 7852204069)) (node (lf 102762974726248130400632852) (lf 74770951929864) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8121131093)) (node (node (lf 303139) (lf 918844288233209928) (lf 303139) (lf 303139)) (node (lf 94905178124558541550600218) (lf 1080959579355201576) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956932425629850) (lf 8560081973902582349860) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 1153061708850118878)) (node (node (lf 128104447402121) (lf 13691617356) (lf 128104447402121) (lf 128104447402121)) (node (lf 97926681115941660810297348) (lf 7084387493895012302902) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241445) (lf 1062946276330930224) (lf 15638241445) (lf 15638241445)) (lf 3375413)))) (node (node (node (node (lf 1138821) (lf 3195205) (lf 1138821) (lf 1138821)) (node (lf 10994736881380117200906) (lf 109963377180726) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8486430125394151096454) (lf 7822284280641524072506) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15503777959) (lf 101159230996536) (lf 15503777959) (lf 15503777959))) (node (node (lf 1138699) (lf 3539321) (lf 1138699) (lf 1138699)) (node (lf 1369129474381430824) (lf 1080956279746527256) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 100949364644900102929465414) (lf 1044957720237375526) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 140203773452463)) (node (node (lf 12282159239) (lf 89620801847326) (lf 12282159239) (lf 12282159239)) (node (lf 135802102669491) (lf 7084333437505344225310) (lf 135802102669491) (lf 135802102669491)) (node (lf 2023635) (lf 78069486813198) (lf 2023635) (lf 2023635)) (lf 16577781943)) (node (node (lf 88859811084653856798556166) (lf 95667712540696) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 69823350956079) (lf 1080980470076440616) (lf 69823350956079) (lf 69823350956079)) (node (lf 2089183) (lf 9445669804630327558180) (lf 2089183) (lf 2089183)) (lf 141303352131776))) (node (node (node (lf 2483200005) (lf 3457359) (lf 2483200005) (lf 2483200005)) (node (lf 11611234469) (lf 112163071557696) (lf 11611234469) (lf 11611234469)) (node (lf 128106595147973) (lf 8265069192104676802624) (lf 128106595147973) (lf 128106595147973)) (node (lf 8855486620552901755048) (lf 114354578505788) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1679493) (lf 13087473688) (lf 1679493) (lf 1679493)) (node (lf 1080969475564880044) (lf 7822239225953552613400) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 53331750412365) (lf 140746078969916) (lf 53331750412365) (lf 53331750412365)) (lf 141303419363505)) (node (node (lf 7969822186296669536392) (lf 954870335600754742) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 66524816023607) (lf 7527109338470707314718) (lf 66524816023607) (lf 66524816023607)) (node (lf 8120901705) (lf 9445471637450629873684) (lf 8120901705) (lf 8120901705)) (lf 1040507)) (node (node (lf 26940786663461) (lf 102265185058846) (lf 26940786663461) (lf 26940786663461)) (node (lf 35738356228145) (lf 918836590108311610) (lf 35738356228145) (lf 35738356228145)) (node (lf 1990885) (lf 1071947978161750054) (lf 1990885) (lf 1990885)) (lf 3293455))) (node (node (node (lf 2617319431) (lf 3318163) (lf 2617319431) (lf 2617319431)) (node (lf 34637904994319) (lf 123158993305676) (lf 34637904994319) (lf 34637904994319)) (node (lf 8560226109437932765320) (lf 1008918474770874444) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16846250155) (lf 1153035862406725692) (lf 16846250155) (lf 16846250155))) (node (node (lf 783713206178758790) (lf 14228676692) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 3825623061) (lf 864774699392434200) (lf 3825623061) (lf 3825623061)) (node (lf 1080987069898670284) (lf 9445471630853560107016) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 1990771)) (node (node (lf 1302559) (lf 1144016570873266234) (lf 1302559) (lf 1302559)) (node (lf 106115288604825) (lf 9371864810638310735902) (lf 106115288604825) (lf 106115288604825)) (node (lf 1810643) (lf 1071938082557100052) (lf 1810643) (lf 1810643)) (lf 14020102023849557327932)) (node (node (lf 57728186064937) (lf 112161460944936) (lf 57728186064937) (lf 57728186064937)) (node (lf 17181450416) (lf 8264979110216524578862) (lf 17181450416) (lf 17181450416)) (node (lf 7852597349) (lf 1153014971685634090) (lf 7852597349) (lf 7852597349)) (lf 3309863))) (node (node (node (lf 40134926082057) (lf 3178861) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318524477583) (lf 1966200) (lf 97318524477583) (lf 97318524477583)) (node (lf 59929625468997) (lf 116007604027400) (lf 59929625468997) (lf 59929625468997)) (node (lf 69826438094895) (lf 9445831958406169002064) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 14295441557) (lf 878304192119652376) (lf 14295441557) (lf 14295441557)) (node (lf 7852236821) (lf 9371954879332323426328) (lf 7852236821) (lf 7852236821)) (node (lf 134704470204565) (lf 1062924286098374664) (lf 134704470204565) (lf 134704470204565)) (lf 16443654356)) (node (node (lf 1368227) (lf 131955087138892) (lf 1368227) (lf 1368227)) (node (lf 137451504287898) (lf 1080963977401778216) (lf 137451504287898) (lf 137451504287898)) (node (lf 794717) (lf 9002812838871671652388) (lf 794717) (lf 794717)) (lf 8658083937)) (node (node (lf 101716168319113) (lf 1966252) (lf 101716168319113) (lf 101716168319113)) (node (lf 117111478853765) (lf 9371783759039157452854) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443547845) (lf 882802288551772208) (lf 16443547845) (lf 16443547845)) (lf 3522869)))) (node (node (node (node (lf 1138823) (lf 3342663) (lf 1138823) (lf 1138823)) (node (lf 129204361732267) (lf 16107618358) (lf 129204361732267) (lf 129204361732267)) (node (lf 40136939708425) (lf 9371864826031473524794) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282196222757368004648) (lf 1062950674377441336) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 5033517067) (lf 3391869) (lf 5033517067) (lf 5033517067)) (node (lf 167130062790696) (lf 837764098891923480) (lf 167130062790696) (lf 167130062790696)) (node (lf 114912858267791) (lf 1062965522348212272) (lf 114912858267791) (lf 114912858267791)) (lf 8855513644349823500462)) (node (node (lf 3825410057) (lf 954870334661230632) (lf 3825410057) (lf 3825410057)) (node (lf 135801968418983) (lf 8264925058224903012382) (lf 135801968418983) (lf 135801968418983)) (node (lf 2023623) (lf 1062927584633257998) (lf 2023623) (lf 2023623)) (lf 70926621122665)) (node (node (lf 96218610196615) (lf 109961363914776) (lf 96218610196615) (lf 96218610196615)) (node (lf 69823216705591) (lf 131952670605352) (lf 69823216705591) (lf 69823216705591)) (node (lf 106390194929471084095537232) (lf 792724797909237798) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3293443))) (node (node (node (lf 10000343173) (lf 3391829) (lf 10000343173) (lf 10000343173)) (node (lf 130304007577765) (lf 16107700288) (lf 130304007577765) (lf 130304007577765)) (node (lf 128106595147913) (lf 9371954901322555981888) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449976939) (lf 134148203724860) (lf 7449976939) (lf 7449976939))) (node (node (lf 43432789794827) (lf 1597612) (lf 43432789794827) (lf 43432789794827)) (node (lf 7717969971) (lf 9371765728147973521432) (lf 7717969971) (lf 7717969971)) (node (lf 114912858317001) (lf 134154579509310) (lf 114912858317001) (lf 114912858317001)) (lf 141303419347153)) (node (node (lf 1302683) (lf 131954483052598) (lf 1302683) (lf 1302683)) (node (lf 4362543129) (lf 9371783745845017919518) (lf 4362543129) (lf 4362543129)) (node (lf 14564368537) (lf 9002803822876323872788) (lf 14564368537) (lf 14564368537)) (lf 8523833403)) (node (node (lf 31339370061863) (lf 113260301500446) (lf 31339370061863) (lf 31339370061863)) (node (lf 70922862583857) (lf 1144016571477246010) (lf 70922862583857) (lf 70922862583857)) (node (lf 1990887) (lf 9003056034351061729318) (lf 1990887) (lf 1990887)) (lf 3522841))) (node (node (node (lf 4765048839) (lf 3473761) (lf 4765048839) (lf 4765048839)) (node (lf 25841409253391) (lf 116562057658446) (lf 25841409253391) (lf 25841409253391)) (node (lf 1663051) (lf 9371954912317672259668) (lf 1663051) (lf 1663051)) (node (lf 1639370194860933196) (lf 1153049056546455612) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 927837191354310790) (lf 15033983072) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 7852236851) (lf 900803496411463704) (lf 7852236851) (lf 7852236851)) (node (lf 1745107) (lf 765686707470549000) (lf 1745107) (lf 1745107)) (lf 16577880243)) (node (node (lf 122056462254230) (lf 927847087293972544) (lf 122056462254230) (lf 122056462254230)) (node (lf 864792845495894168) (lf 954849990474891294) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 2056415) (lf 9445669795834234535956) (lf 2056415) (lf 2056415)) (lf 70927023726655)) (node (node (lf 101716168335525) (lf 16107503656) (lf 101716168335525) (lf 101716168335525)) (node (lf 581699) (lf 864786794020339758) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 828759092620623920) (lf 7315693637) (lf 7315693637)) (lf 3244331))) (node (node (node (lf 9740205152083657170950) (lf 3342701) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 131403384971431) (lf 6420178589958019465240) (lf 131403384971431) (lf 131403384971431)) (node (lf 12249124504285802504260) (lf 116008006680590) (lf 12249124504285802504260) (lf 12249124504285802504260)) (lf 13503584176538449985582)) (node (node (lf 1237015) (lf 83570937061400) (lf 1237015) (lf 1237015)) (node (lf 11363716799950965997588) (lf 6715371534432717832222) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 9003002017000365523092) (lf 1098953083654225928) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2023543)) (node (node (lf 125905692598437) (lf 1144030864524427348) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362575931) (lf 8264979106917989695528) (lf 4362575931) (lf 4362575931)) (node (lf 15101305045) (lf 8707691955289546227748) (lf 15101305045) (lf 15101305045)) (lf 70927023611969)) (node (node (lf 128105521225897) (lf 102266258800686) (lf 128105521225897) (lf 128105521225897)) (node (lf 7822338331541218279556) (lf 8265042165009354391606) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7449944167) (lf 9002893910262034235440) (lf 7449944167) (lf 7449944167)) (lf 3522871)))) (node (node (node (node (lf 1204363) (lf 3457353) (lf 1204363) (lf 1204363)) (node (lf 129205167055019) (lf 109963645616186) (lf 129205167055019) (lf 129205167055019)) (node (lf 57730333745221) (lf 1080987068354265146) (lf 57730333745221) (lf 57730333745221)) (node (lf 13282196222757233557544) (lf 1062950674377457720) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 1400971) (lf 3539325) (lf 1400971) (lf 1400971)) (node (lf 132503030849705) (lf 94568201519128) (lf 132503030849705) (lf 132503030849705)) (node (lf 131405532684431) (lf 116011630624828) (lf 131405532684431) (lf 131405532684431)) (lf 132507192107241)) (node (node (lf 101715094462601) (lf 819750800632234030) (lf 101715094462601) (lf 101715094462601)) (node (lf 1107986675685179542) (lf 7379517371482252951582) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1777753) (lf 1098956382189109262) (lf 1777753) (lf 1777753)) (lf 70926620893241)) (node (node (lf 100617059360903) (lf 123155503644696) (lf 100617059360903) (lf 100617059360903)) (node (lf 34638307647519) (lf 954858790057574446) (lf 34638307647519) (lf 34638307647519)) (node (lf 1153045214564942032) (lf 828753594928267302) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3178761))) (node (node (node (lf 1351813) (lf 3539285) (lf 1351813) (lf 1351813)) (node (lf 1433647) (lf 113263120072776) (lf 1433647) (lf 1433647)) (node (lf 119310502109321) (lf 1080976074177347656) (lf 119310502109321) (lf 119310502109321)) (node (lf 7181262891) (lf 1062957271447273532) (lf 7181262891) (lf 7181262891))) (node (node (lf 9961593105863866925062) (lf 12483584058) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 133603213598867) (lf 7822257240352062128152) (lf 133603213598867) (lf 133603213598867)) (node (lf 132505178595529) (lf 639585917903945736) (lf 132505178595529) (lf 132505178595529)) (lf 132506789224625)) (node (node (lf 10671579283) (lf 864793393975787578) (lf 10671579283) (lf 10671579283)) (node (lf 8120639513) (lf 1080969474288910366) (lf 8120639513) (lf 8120639513)) (node (lf 778333) (lf 9445534687845413175316) (lf 778333) (lf 778333)) (lf 16846315707)) (node (node (lf 57727112241161) (lf 10604183582) (lf 57727112241161) (lf 57727112241161)) (node (lf 4362543153) (lf 116559776251988) (lf 4362543153) (lf 4362543153)) (node (lf 1925315) (lf 9445561721537805353002) (lf 1925315) (lf 1925315)) (lf 3178789))) (node (node (node (lf 13355786375) (lf 3195235) (lf 13355786375) (lf 13355786375)) (node (lf 61026049810447) (lf 139651802185806) (lf 61026049810447) (lf 61026049810447)) (node (lf 13893214411) (lf 131956428701792) (lf 13893214411) (lf 13893214411)) (node (lf 132507057823917) (lf 1099009158747635772) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7748434236364146507923) (lf 1966275) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094107685) (lf 918817894920978456) (lf 4094107685) (lf 4094107685)) (node (lf 1744981) (lf 801715504489578504) (lf 1744981) (lf 1744981)) (lf 958579)) (node (node (lf 4362330137) (lf 131954483134528) (lf 4362330137) (lf 4362330137)) (node (lf 34638710399019) (lf 9371954882630858309662) (lf 34638710399019) (lf 34638710399019)) (node (lf 1728667) (lf 8560036937906308562980) (lf 1728667) (lf 1728667)) (lf 141304358953199)) (node (node (lf 97318121824393) (lf 12215222326) (lf 97318121824393) (lf 97318121824393)) (node (lf 1663171) (lf 1008901982096457774) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 96761184485424) (lf 6778560549) (lf 6778560549)) (lf 3178801))) (node (node (node (lf 110512261111943) (lf 3342703) (lf 110512261111943) (lf 110512261111943)) (node (lf 1071953480082866342) (lf 7526983234382605828120) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 14027432133) (lf 1004399484933111844) (lf 14027432133) (lf 14027432133)) (lf 132507192090799)) (node (node (lf 10268893331) (lf 107213927727134) (lf 10268893331) (lf 10268893331)) (node (lf 65424767508519) (lf 756691606870229022) (lf 65424767508519) (lf 65424767508519)) (node (lf 974919) (lf 747675607495917582) (lf 974919) (lf 974919)) (lf 8121147447)) (node (node (lf 1026913085091496068) (lf 123156242038880) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 35738356244535) (lf 7600923341861002149928) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810645) (lf 882795691481989156) (lf 1810645) (lf 1810645)) (lf 70926620958785)) (node (node (lf 8560118009301034123428) (lf 113261375242286) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5302198343) (lf 8265096208204882935862) (lf 5302198343) (lf 5302198343)) (node (lf 7986798631) (lf 9002839868166017318962) (lf 7986798631) (lf 7986798631)) (lf 3506491))))) (node (node (node (node (node (lf 90119) (lf 3522881) (lf 90119) (lf 90119)) (node (lf 10994520702000933650442) (lf 139649654702126) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 15503843527) (lf 9371954895824997842998) (lf 15503843527) (lf 15503843527)) (node (lf 15638257831) (lf 1062947375842574386) (lf 15638257831) (lf 15638257831))) (node (node (lf 900812293645844612) (lf 3424633) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1450033) (lf 6715371531134182948888) (lf 1450033) (lf 1450033)) (node (lf 1695823) (lf 1004399485067329574) (lf 1695823) (lf 1695823)) (lf 140203907735727)) (node (node (lf 12282159251) (lf 1008895937332641822) (lf 12282159251) (lf 12282159251)) (node (lf 93696104730989123407757334) (lf 131952939352094) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1777863) (lf 7231952417295469838350) (lf 1777863) (lf 1777863)) (lf 16577880247)) (node (node (lf 56628540153895) (lf 86871619387416) (lf 56628540153895) (lf 56628540153895)) (node (lf 35738356211743) (lf 8265060171711282511912) (lf 35738356211743) (lf 35738356211743)) (node (lf 778271) (lf 1098968476816998436) (lf 778271) (lf 778271)) (lf 141304291786976))) (node (node (node (lf 7158066364012550996100) (lf 3490125) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8633913991695749628042) (lf 12483231802) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 99135754527527676485877768) (lf 8265042170506912530496) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 132506789159081) (lf 9003074058645175894072) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1417355) (lf 3473791) (lf 1417355) (lf 1417355)) (node (lf 132504104607913) (lf 6863008534118911098904) (lf 132504104607913) (lf 132504104607913)) (node (lf 8781650092016033906830) (lf 129757338239036) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 132507192074449)) (node (node (lf 828746454143238280) (lf 864791194952532022) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8120639543) (lf 9371765731446508404766) (lf 8120639543) (lf 8120639543)) (node (lf 6510288969) (lf 6789140490831622602772) (lf 6510288969) (lf 6510288969)) (lf 113643749955258445145505848)) (node (node (lf 8486322021408760414342) (lf 11544018974) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1581121) (lf 954863188104085558) (lf 1581121) (lf 1581121)) (node (lf 106994141370981130044981282) (lf 936839987327369254) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3162383))) (node (node (node (lf 1105927) (lf 3391835) (lf 1105927) (lf 1105927)) (node (lf 34637904994343) (lf 139651399532616) (lf 34637904994343) (lf 34637904994343)) (node (lf 128107668906121) (lf 1144046260170244168) (lf 128107668906121) (lf 128107668906121)) (node (lf 16846282987) (lf 1062963868517138492) (lf 16846282987) (lf 16846282987))) (node (node (lf 113810124955783) (lf 13691805772) (lf 113810124955783) (lf 113810124955783)) (node (lf 8929061901273685835922) (lf 7379562404179991855128) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 132506252353737) (lf 6493992579054663139336) (lf 132506252353737) (lf 132506252353737)) (lf 9445818464107209818288)) (node (node (lf 1269909) (lf 1008913531397734458) (lf 1269909) (lf 1269909)) (node (lf 106115288719529) (lf 9371846796239801221150) (lf 106115288719529) (lf 106115288719529)) (node (lf 1007643) (lf 936830091722719252) (lf 1007643) (lf 1007643)) (lf 8657936445)) (node (node (lf 57728185999397) (lf 102265856147496) (lf 57728185999397) (lf 57728185999397)) (node (lf 12953518256) (lf 139654084264062) (lf 12953518256) (lf 12953518256)) (node (lf 8929278100447367282850) (lf 1062942977796046890) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162407))) (node (node (node (lf 13356032135) (lf 3228009) (lf 13356032135) (lf 13356032135)) (node (lf 97318524510375) (lf 16107962464) (lf 97318524510375) (lf 97318524510375)) (node (lf 44535388921925) (lf 1004392885984198664) (lf 44535388921925) (lf 44535388921925)) (node (lf 1067481769849749676) (lf 1153055653616320574) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10268876947) (lf 734173610880778264) (lf 10268876947) (lf 10268876947)) (node (lf 7852204053) (lf 9371900836136794882072) (lf 7852204053) (lf 7852204053)) (node (lf 102762974708232082422267924) (lf 882780298319200264) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 958549)) (node (node (lf 319523) (lf 131954818703432) (lf 319523) (lf 319523)) (node (lf 138001260109995) (lf 9371729708147047514152) (lf 138001260109995) (lf 138001260109995)) (node (lf 1810525) (lf 9445525689442251440164) (lf 1810525) (lf 1810525)) (lf 1148555360443678942)) (node (node (lf 101716705222821) (lf 13825835086) (lf 101716705222821) (lf 101716705222821)) (node (lf 97926681115943859833552900) (lf 7379535399074901999670) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443613413) (lf 1071953475719888944) (lf 16443613413) (lf 16443613413)) (lf 3391797)))) (node (node (node (node (lf 1204357) (lf 3227973) (lf 1204357) (lf 1204357)) (node (lf 90068884532267569981440010) (lf 112162400469046) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1646665) (lf 1080969476167958586) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266164902) (lf 882806686598266936) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 2885804043) (lf 3187075) (lf 2885804043) (lf 2885804043)) (node (lf 167129056133160) (lf 756688308335345688) (lf 167129056133160) (lf 167129056133160)) (node (lf 100948774286038799349235726) (lf 116010288382000) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 140203773255855)) (node (node (lf 6715326495144419672198) (lf 1144003926154002462) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101717107859607) (lf 7379481342685233922078) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728663) (lf 882783596854083598) (lf 1728663) (lf 1728663)) (lf 1144050111280365750)) (node (node (lf 88859811120682653817520134) (lf 100065759117336) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 69823350956063) (lf 1080987067146305576) (lf 69823350956063) (lf 69823350956063)) (node (lf 1826975) (lf 9003074047650059616292) (lf 1826975) (lf 1826975)) (lf 3187075))) (node (node (node (lf 4630683653) (lf 3539279) (lf 4630683653) (lf 4630683653)) (node (lf 130303739125925) (lf 113262583201856) (lf 130303739125925) (lf 130303739125925)) (node (lf 110514274869385) (lf 954868682172563520) (lf 110514274869385) (lf 110514274869385)) (node (lf 1049465172316979368) (lf 127550328651836) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1679533) (lf 10940039198) (lf 1679533) (lf 1679533)) (node (lf 1080969475564880040) (lf 8264961083723387158552) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 53331750412361) (lf 140751649374268) (lf 53331750412361) (lf 53331750412361)) (lf 132507191877809)) (node (node (lf 972878684850667656) (lf 1008906383028650038) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 66524279136297) (lf 7822257243650597011486) (lf 66524279136297) (lf 66524279136297)) (node (lf 8120901657) (lf 747678906030800916) (lf 8120901657) (lf 8120901657)) (lf 1007723)) (node (node (lf 31338833174565) (lf 105563719991326) (lf 31338833174565) (lf 31338833174565)) (node (lf 4362592313) (lf 1008908582655885370) (lf 4362592313) (lf 4362592313)) (node (lf 1876163) (lf 1098969576328626214) (lf 1876163) (lf 1876163)) (lf 3375385))) (node (node (node (lf 4764803079) (lf 3375457) (lf 4764803079) (lf 4764803079)) (node (lf 61027123601455) (lf 16107798604) (lf 61027123601455) (lf 61027123601455)) (node (lf 8560262138234951729288) (lf 9371954907919625748556) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15772246187) (lf 1062977062656868412) (lf 15772246187) (lf 15772246187))) (node (node (lf 927828394254614662) (lf 15033172003) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 7852204083) (lf 7527172385566955733016) (lf 7852204083) (lf 7852204083)) (node (lf 1080987069898670280) (lf 6494001586253917896712) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 16577896691)) (node (node (lf 4228112411) (lf 900825489529700416) (lf 4228112411) (lf 4228112411)) (node (lf 105565532897448) (lf 8265069173412979130398) (lf 105565532897448) (lf 105565532897448)) (node (lf 1810635) (lf 1098959680723976212) (lf 1810635) (lf 1810635)) (lf 14020074998952721350716)) (node (node (lf 57727649128457) (lf 113260972589096) (lf 57727649128457) (lf 57727649128457)) (node (lf 140750441873584) (lf 7379562416274619760686) (lf 140750441873584) (lf 140750441873584)) (node (lf 7047258181) (lf 1062942977796063274) (lf 7047258181) (lf 7047258181)) (lf 3326247))) (node (node (node (lf 9740061028098481635332) (lf 3195245) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 131403519221927) (lf 17047617662) (lf 131403519221927) (lf 131403519221927)) (node (lf 100344827939109294114947140) (lf 1044951121154342920) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13503584176538450182222) (lf 9445795942803289505896) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 117108257235077) (lf 1008895936929988632) (lf 117108257235077) (lf 117108257235077)) (node (lf 7852040213) (lf 1144046256949018648) (lf 7852040213) (lf 7852040213)) (node (lf 9003002018649834406084) (lf 1071931485487333384) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 134706416615636)) (node (node (lf 1400995) (lf 1144026468625399884) (lf 1400995) (lf 1400995)) (node (lf 137451504222362) (lf 819747499211669544) (lf 137451504222362) (lf 137451504222362)) (node (lf 6241820749) (lf 9445534696641506197540) (lf 6241820749) (lf 6241820749)) (lf 8658083905)) (node (node (lf 128105521160357) (lf 1409144) (lf 128105521160357) (lf 128105521160357)) (node (lf 125908377247941) (lf 8265006136212335362102) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443547813) (lf 936845484885524528) (lf 16443547813) (lf 16443547813)) (lf 3359031)))) (node (node (node (node (lf 1204359) (lf 3375433) (lf 1204359) (lf 1204359)) (node (lf 102815948431499) (lf 12214796342) (lf 102815948431499) (lf 102815948431499)) (node (lf 57729259986953) (lf 8265096210403906191418) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282128667113555558440) (lf 1071957873766400056) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 9814001136677396004875) (lf 3416479) (lf 9814001136677396004875) (lf 9814001136677396004875)) (node (lf 106114751783085) (lf 918828892184739864) (lf 106114751783085) (lf 106114751783085)) (node (lf 131405666967695) (lf 1098994319367241776) (lf 131405666967695) (lf 131405666967695)) (lf 9372026984762365821102)) (node (node (lf 84628054252196339615170568) (lf 107213658980392) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 828762948696850582) (lf 783713204634501150) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1630359) (lf 1071934784022216718) (lf 1630359) (lf 1630359)) (lf 70926621122617)) (node (node (lf 127005338443943) (lf 112160387203096) (lf 127005338443943) (lf 127005338443943)) (node (lf 34638576082975) (lf 1144046258022760488) (lf 34638576082975) (lf 34638576082975)) (node (lf 9445746397716005191888) (lf 8560081975002093977638) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3326211))) (node (node (node (lf 11074084997) (lf 3424597) (lf 11074084997) (lf 11074084997)) (node (lf 15906250925) (lf 12885884992) (lf 15906250925) (lf 15906250925)) (node (lf 128107132035269) (lf 131954281218112) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315742795) (lf 140746078797884) (lf 7315742795) (lf 7315742795))) (node (node (lf 43432789794823) (lf 13087653934) (lf 43432789794823) (lf 43432789794823)) (node (lf 102816619585683) (lf 7379535382582227583000) (lf 102816619585683) (lf 102816619585683)) (node (lf 123709085573325) (lf 134155384815678) (lf 123709085573325) (lf 123709085573325)) (lf 132507057660081)) (node (node (lf 1269907) (lf 100066497855542) (lf 1269907) (lf 1269907)) (node (lf 8120705081) (lf 7379562407478526738462) (lf 8120705081) (lf 8120705081)) (node (lf 15101272265) (lf 6789203541226405904404) (lf 15101272265) (lf 15101272265)) (lf 17114816755)) (node (node (lf 26940786663433) (lf 116558836432926) (lf 26940786663433) (lf 26940786663433)) (node (lf 8657575999) (lf 131954818515016) (lf 8657575999) (lf 8657575999)) (node (lf 1892547) (lf 792726996932493354) (lf 1892547) (lf 1892547)) (lf 3359007))) (node (node (node (lf 9597689991) (lf 3490145) (lf 9597689991) (lf 9597689991)) (node (lf 61026049810471) (lf 123159127523406) (lf 61026049810471) (lf 61026049810471)) (node (lf 5302231115) (lf 131955623395412) (lf 5302231115) (lf 5302231115)) (node (lf 132507057873101) (lf 1071986461069115452) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1204243) (lf 1966115) (lf 1204243) (lf 1204243)) (node (lf 3422855189) (lf 7822338305145354944536) (lf 3422855189) (lf 3422855189)) (node (lf 1728707) (lf 792708305234821128) (lf 1728707) (lf 1728707)) (lf 16846315699)) (node (node (lf 122056462254222) (lf 927848738507571264) (lf 122056462254222) (lf 122056462254222)) (node (lf 105565532782744) (lf 9371900839435329765406) (lf 105565532782744) (lf 105565532782744)) (node (lf 1826971) (lf 9445831925420820168724) (lf 1826971) (lf 1826971)) (lf 115457138711704186634747998)) (node (node (lf 92919941079177) (lf 11275272232) (lf 92919941079177) (lf 92919941079177)) (node (lf 614467) (lf 9371846805035894243374) (lf 614467) (lf 614467)) (node (lf 7315693605) (lf 8707691961886615994416) (lf 7315693605) (lf 7315693605)) (lf 3309867))) (node (node (node (lf 9740205152083657170948) (lf 3162479) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 131403384971407) (lf 6715326495137909162008) (lf 131403384971407) (lf 131403384971407)) (node (lf 14027432139) (lf 1098994317085540366) (lf 14027432139) (lf 14027432139)) (lf 13503584176538181550126)) (node (node (lf 2080579607) (lf 89620399194136) (lf 2080579607) (lf 2080579607)) (node (lf 1499191) (lf 6862945487022662680606) (lf 1499191) (lf 1499191)) (node (lf 778329) (lf 9445831918823750402056) (lf 778329) (lf 778329)) (lf 8121147507)) (node (node (lf 774711505958748292) (lf 1144030866671910996) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 4362575931) (lf 1080966176425066536) (lf 4362575931) (lf 4362575931)) (node (lf 15101305037) (lf 9002839860469435924516) (lf 15101305037) (lf 15101305037)) (lf 8658034785)) (node (node (lf 128104984289417) (lf 105564793733166) (lf 128104984289417) (lf 128104984289417)) (node (lf 8412634141899923931268) (lf 1080973873946099766) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986815079) (lf 9003056039848619868208) (lf 7986815079) (lf 7986815079)) (lf 3359035)))) (node (node (node (node (lf 1335435) (lf 3293515) (lf 1335435) (lf 1335435)) (node (lf 6862972516324592599178) (lf 112162668904506) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 57729259970569) (lf 1008908579166224442) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789404873) (lf 1098979471933292600) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1663115) (lf 3359103) (lf 1663115) (lf 1663115)) (node (lf 132504104607919) (lf 1144008873553674264) (lf 132504104607919) (lf 132504104607919)) (node (lf 8781650092566125297862) (lf 116012436029500) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 141303419363565)) (node (node (lf 101715094446217) (lf 1008901984982138926) (lf 101715094446217) (lf 101715094446217)) (node (lf 1107986125593821334) (lf 7527091324072197799966) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510288981) (lf 9002893891570336563214) (lf 6510288981) (lf 6510288981)) (lf 113643749955258445950943320)) (node (node (lf 127005875364007) (lf 16107372568) (lf 127005875364007) (lf 127005875364007)) (node (lf 69823216672815) (lf 837769597792239670) (lf 69823216672815) (lf 69823216672815)) (node (lf 1153045214564909264) (lf 828753595062485030) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3227913))) (node (node (node (lf 1613957) (lf 3359063) (lf 1613957) (lf 1613957)) (node (lf 26941189349415) (lf 116561655005256) (lf 26941189349415) (lf 26941189349415)) (node (lf 128106595131529) (lf 8265096218100487585864) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040960235) (lf 1071964470836232252) (lf 16040960235) (lf 16040960235))) (node (node (lf 96217938911371) (lf 13087752250) (lf 96217938911371) (lf 96217938911371)) (node (lf 837769598262853778) (lf 8264979098121896673304) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 132506252353743) (lf 639585918038163464) (lf 132506252353743) (lf 132506252353743)) (lf 141303419117745)) (node (node (lf 10671579275) (lf 878307492936286266) (lf 10671579275) (lf 10671579275)) (node (lf 35737953443865) (lf 9371810767442782191646) (lf 35737953443865) (lf 35737953443865)) (node (lf 1007709) (lf 828743699323617300) (lf 1007709) (lf 1007709)) (lf 16846250171)) (node (node (lf 31339370061861) (lf 139648580960286) (lf 31339370061861) (lf 31339370061861)) (node (lf 70922862534705) (lf 131956429127776) (lf 70922862534705) (lf 70922862534705)) (node (lf 1925283) (lf 93462649602090) (lf 1925283) (lf 1925283)) (lf 3195173))) (node (node (node (lf 10134610055) (lf 3309923) (lf 10134610055) (lf 10134610055)) (node (lf 34637770711055) (lf 123159530176596) (lf 34637770711055) (lf 34637770711055)) (node (lf 15772278987) (lf 1144046261780856928) (lf 15772278987) (lf 15772278987)) (node (lf 132507057627309) (lf 1153052355081388092) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1220629) (lf 1335416) (lf 1220629) (lf 1220629)) (node (lf 4094107669) (lf 7822347312344609701912) (lf 4094107669) (lf 4094107669)) (node (lf 64327135043605) (lf 828737102253850632) (lf 64327135043605) (lf 64327135043605)) (lf 7852679253)) (node (node (lf 6509813785) (lf 107215269593152) (lf 6509813785) (lf 6509813785)) (node (lf 33539064487979) (lf 1144046257351671838) (lf 33539064487979) (lf 33539064487979)) (node (lf 2056395) (lf 9445480653445977653284) (lf 2056395) (lf 2056395)) (lf 9445881521099734106334)) (node (node (lf 128104984289447) (lf 12483657786) (lf 128104984289447) (lf 128104984289447)) (node (lf 1613893) (lf 9371954891426951331886) (lf 1613893) (lf 1613893)) (node (lf 15906709733) (lf 882802288551755824) (lf 15906709733) (lf 15906709733)) (lf 3211569))) (node (node (node (lf 110511187370117) (lf 3482023) (lf 110511187370117) (lf 110511187370117)) (node (lf 8781442908838841073806) (lf 7822131139562495524888) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14832771277) (lf 116009483075620) (lf 14832771277) (lf 14832771277)) (lf 140203907735783)) (node (node (lf 10671562903) (lf 837759151492251678) (lf 10671562903) (lf 10671562903)) (node (lf 34638307581975) (lf 9371702681051725103134) (lf 34638307581975) (lf 34638307581975)) (node (lf 974871) (lf 765690006005432334) (lf 974871) (lf 974871)) (lf 7986896951)) (node (node (lf 1026915284114751620) (lf 123158389522528) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 35738356244527) (lf 7822284270745919422504) (lf 35738356244527) (lf 35738356244527)) (node (lf 1810637) (lf 936838887815741476) (lf 1810637) (lf 1810637)) (lf 141304358904033)) (node (node (lf 8560081976655523119240) (lf 116559910174766) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 98531217785703672605851654) (lf 1080980471015964726) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6912794663) (lf 97860696113202) (lf 6912794663) (lf 6912794663)) (lf 3522875))))))
set_option maxRecDepth 524288 in
private def p29656 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5040ad4fe58d0e1e327a8cf510e453f8e2c487831ead0c6644b8884862f0c5c28c83189fc31cc43718fdf86f21d327eec78107953f6e07681030a6a04aa7ecc5510aa60db27ebc4d30dc213927eac409010d3dae2c78f6a9f1b125c069454b8aa6152c7c64fd38c3a22127e8c6e50e453f3e37c8f629d9b13547664fcd86061fc61b187f10ff3225c3fc4fcb89a60f842704fc98e5a3dfa7e3cf0b06051fbe45087ee9f8b163c07f8e789f0315f47c0468b8d163ef27e1c099004d3f063918f0b9e161fba7dfcf85110520fe450883f0a013ef638287090b8d3b2e26a8eca9f77162426385370b2d201e40488069f73037c0a5482d90fe20b27dbc6e30e4539fe37e83271cfd3df67508f7c9f6b04d47c74fb389b215927bec36d06de0ae47be4fb18c0e18b27d7c0bf004d3eb62bb84c50b2d3a062c78e808a23144428c8e809e6b135479a47bb90121eea7d5c2eb1add3ea618187f391121fca7d3c685093d3e962c687610ac605527d1c58d1cf13e8639c87370b8d3e7e26c87370db13e7612e8de69f37163439d876689e713542794f998bbe198a277c4d509dd215e42c885681171634343876481130224005808a9e2b18042ef8f148d1b1a2c34685c69f2f1cc41bb874c9f2b0acc6ff4f938cf219fc2e34f91864a0c0a7c7c58f1f1b042c0aa4f8b8af2052a3fac8090fe93da67b488349f1319141114f87909e3e16450889e9f0705042c78e8106da041408582c29f0303b40a54f7f8b0a1c041d087589efb08742e34f7b8e020e247b14f7981d6039c0134f77880211427bac897112920de41b874d111222627b9c2b305e53dc62148f6f906a206644b88189edb222441b4f6b82163a027b1c5850e5a1dbc7b18759112a3da644b88a29ecf18043af47b990b21ee27b2c85710b2222a18dc1030e160c6a7b1c76f1ec31cb43a64f5f81fe3a02334c5890cd104fe09f815482e700c40b94f5d8a6615f42784f5b8af60fa42784ebf813a09d475f47c780e21f1c447879c9eb31834305851a9eaf1cec38587609eab173438a86149e2705b43068f129e6705b41a783110a3618347994f538b7e16cc02d81a49ea3222c3d9c8590f653d3e1da828c9e9b181c7a5c5df0c553d262d085a30ce13d1e2f0862a9e8b16d43754f318b761baa112c645013a0892779cef30f7d0be617c85fb1e613d0e303806103513d0635985df0c0e077c315487582e221d279fc63b04ba023c1054f3d84da181c0ef8ef49e77033402f851a9e73036c15fc171057d3cde047825504153cd62ba84f29e67019c0d24f3182ca06bc130818a9e5f02740584f2d82e21b4c1614f2b82e21b5c1614811909a2042794c5df0cc13c9e77787bc9e4b179c3754f238bc21baa790c405004d3c7e1e984df07c93c760b880170585089611882249e3717847704f198a66146a78bc5e10c593c5634e862c9e27019c0d34e9d80863a72788c0990199219e3f081459102219a0a1c1450286009a787c4651dad3c362f28ed89e1722844414f098faa1e4c3db4f07849e0a32782c64d0ac93c0e44088709e031f4414943f987b2120c1fc47b587a6176426f83e68f371e6c3da417d82d617940be4eff82d605f277ec0630a353bee1ec83f89df3019c28d4ef79de621ba77ac06103493bce44887de9de306840d180150b66089a0bcc16b02f121d606d8ec68f331e6443a4eef911e1f1a0bbc22d02ed3bb60b580450be205f2775c16b0bde00f40be47cb8d9a1bba3c9c7930f9521862d3879910c13ba631c82089dcf1984772c6410c8615923e8c7c7111e1f723c7c7d10f1e3b8e3ee828e9dc31b4c37547d391221f4a76ec1d31db93b460e9816b04ce3b7c0bd85a90b563b4276fc00b001a06942d982229dbb08cc0bbc16b007a05da76dc13b06d905fe0b5817e9db305ac01e817e9daf0f6402285f107ed3b560b585e502f13b4e44787d09da3069400a82229d9f142c18e4ecd8a663b2e2be84f29d9322044074ec78da60b12762c16b02ed3b0e0b580450be205ea760c8710f8322043e04ebf8c96088a75ec6551d771f44447886c8cd315d429885988ccb19942d586688f6f05a402882550319035645087b681a7034c00a80d49d73290c52784ab14b12a1e1a0832d06862a1a75bc76b0ef230e275ac6e714c53ace02685f903193ac624b80d29d5f02942b24ead8da61784374481d81461592319c87f103918c631985a90c613aae35f82ae9d53162426a85310a35332e0dc81ad19953a9e2c484b708ba1282747c58b1d1d3a9632682229d47191c3484ea18e7e1cf42e34e9f9d0a056c229c13f004d1136229850708993a761ec84ed0bda0fe274dc16b0be205fa323c6490c8e159274cc45f0aca191c253412d8a7604b274bc1370272009a74ac53b025d3a4e428861d912e20d230dc61d0b42186a238c45708e13a462c5840108ba12d42504e8f88021292746c4010b1212ec2504e8b8e761d8a744c45d09091a6639d86d705891a5e325822686d71a642d986968263087c111813b0c9a193c2b241278262142c093436986d6158c1b44e878bea18ec3394e85820a04f40ad4e8384f206a2740c14102a939fe15983029cfb14bc19887229cf728dc534853d82c226f227bc4d309ee14f42724e79826a05525f8ce79066a0c945f84e79959a0c8c559409b8136027c2b24e7781b60b0a73ac16502e5) (ReplayFast.packedGroup 6 0x3e843af50a18df21c8a7efc7311fbd427e39d836ca13b09bc34a421d843a0dba84dcfa10ec142660e08ddaa12f204c3e250958a722092849c5e907ed4246206851a904b15e47fc44718ade11c441284e0a11f1cc4401508d8f2e222a845c50111491ffe1b187ff1139422636886eaa10f0c9c39150858802127a841c103025d420603c8101025141fe342875ea0fb115c401507b8a12146409450798be641de01f83f4818b0ff474140bf817e0314013475980c21d6283ac57f1d2e052a744c4b91d111b6615c86d8a0631c0481850738be23bea838c0ff02b141be28c812e90ab20b442a506d81fe04ba835c101204d41a602d81fca0cf14542535065867a1c8a81ec5a920793dc61f0856f1ee2138a831cfe909c9418601f83f6a0bf1b5c73b505d813202c282dc8a30c3a139282cc51902a940ee25e903a8c6f18dc76f50578ae2038c37384e48c1f066c386860ea0ab00e404250538e161d9a828c0570109413e39d8760a09b14ac0718f36a09713fc39145458a8a1d5a824c09b0161411e2e3904588be19ec24f50438c6a172c30b865510962192820c72d0df21d5a7bfcf7f1f7e39f281fc14102b540f62da86e8885310a47b7cf6f09c1191e01980b1002a021224dc6470936118a81dc4010941123e1fe848ea07300e41fa4107821a041a749ce9309c120964128838a06f1fbc73f4f378ad23cda774cee902b120d62b783e1106a138a40cc423103211ba81ac105004d40ce37c90318e5a1612817c5ed07ed3f4e7e984e08de7117424f46ed8de616b4376502d8af21662805ce751de60a527ffc3fd08ae123a7f8c5d11ce93e9e2b487771e6f1b842ca8e9309c93bc641f88329dd302cc2474edf8f2a210a759c7350b093ac638587609d3f178c1fb4e9b83260c7274cc7770dc239f2741c4570919332e02183f6914300d401c84f0912f0434448c05d0a35223e329874a820f041c01348898ada3ffa443c58f1d3d04c60b7813091031c047f8487f8b163a6243ec03d1d3521de176900a90df12f47d341738bba05ca435c16f1de1217e0b38f3690bb06dc665485b84e23ac242cc1bd1d6521360b48ee8901305bc76f418982ce06223acc16d1d0506360b3818c8323059c0c8418b82ce062a105c1690415081e0b48206841b05a4106420982d20822107c169041d0f8e1e983e287cb0f4c1f243e787a60f9a273c4d309cd123e2c1848e89cb134c27244e189a613822cac5810b2916162c2875882a7161c0a947578b0a1d5a246c583091912462c184908fff20243ff47ed90121fb240fc859103d1e5e42c8796812f216404b479191021e423cfc8810f3d21064488840901b224440647bf91221efa425c89110dd209643f88248a03222428048239112221a3f4c8890fd11e9644b87a4902b225c41147e7912e1f9a401c8a110291fde45087f68fb722843ed43ff90060ffa424c80310f9211e401886a9027200c409445b909a116a3d6c84d0f591e8642687a08b4f223c2d34845911e21da400c88f10011e9e44787a68b4f216c2d3484390be169a420c85d0b4d15264248548903f212c2a44815908a15223d2c8470a91140642085008f2f210c280445b903e116a1ffc81507fd025e3d2809680131e5c00447918f220022815c5f9031f059c0c7502981fe055273ec6fd1cf93d9e2c68f66827f163c09f4f5d89aa3d723dac02f0f693d0e0b68f429e7f05a479f4ef582da3bd275fc16f1d7d3b1e0b88ec69d4b05bc7524e8b8b1a3a2a34cc1710d311a5e0b7869687e70f641f946d989b21b6206ec4db01b905ee0b5817a834f05b40d341a982da06a210fc16f043d16762c4859c8b3316242cc45978b12165a0d2c16d0349068e0b681a2834305b40d044f589aa13d2278c4d509e1118e1ee846287eb0f641fa43f787b20fda250c58b0941167e2c4859e881b0f6c206422782de089a110c16f0441088e0b782228947162c251449f8b16127a252c58b0949129e2c584a68ecf16343b3475f8b1a1d7a3b1c58d0ec50b160b882c4858f05c416342c382e20b0a160c171058139de0b88e7682b3163c0ac41558b1e05523b0c58d0ec11d962c68764898314dc2604f9f8e0a3e7a112c16f04493cf60b68f3c9da308a47684e858b1e3a12813c0271ef203f409450258af2166e2c485370b35408e2bc85890a6e131c2cc5021826a042c0adc58f02b539e62c78e78a03f15440a5501d802e03ca80dc14102af163c0ab50199f7e1c8a808c58d2021405e0198082a02b16d431550138ada1cb437c8ffea023042c73c4f678e123d9a807c519025540362c584010a35402e17382ef1ae13c0e21a851a89831624260480f9e06203a413c89b10b2209a804c83b11353eb62c48fac903320644115007830636c241acf6f08451ec641a84ff112e1ec408b44c18aee13042cc4fff8a521ddc7ff5005865e1bf4391500386321d32800c577096e12127ffc8950e991c7e442871e9037222440d4ffd8e4e220c44fc8a10b0a227c3ac4ffb8e6a16141ca87010eb1138e26984e29ff316242cd4ff78c262eda3cac009109a1e527abc58d1ead3e9e2008fa69077216441d4ff58b1214e42cd4ff380c60342414c8a110513e260b78f889fe30e7c7f64f5b89aa3d6a7afc58d1ebd3fbe2c78f5e9fdb060c1834feb897a3a3a44ac72306330c6444a4fe99fa61c8a7f3c58f0216)) (q (ReplayFast.packedGroup 6 0x3ce406f83210dfa1fac73f8be90eee15b429f815f15792fa660b8be90dc60de47014e7f86421bf4370857109ca20f43f690ef0eee3dcc5114aab872639fa3f5c6fd0e4a1fac554cb53165e20d63bb856d0a7d1fae37e85710dc243bc2728777107a2cc43f68f7289cf22342738783069a15e47fc851d09ee0d1c58280df106a26ac37189ad06423dcc3f5883b136e415c4c348358af2139c3c1859b111a1b8c7fc851d0dda0d1c5828f3901be0c84554883515560de48674aab9442283637e80f70b0e1b8c20a8a1c906b284450480f70b0e1b8c7fc851d0b3a12a42cd857120ae3db444c8a0d1fc2105427e8713142a20d486d8a0e9553161c44686e309ce1e0c1a685791ff2147458280df068e3dfc5568aa709a615c4398813309ca20cc4018ab121e2436c555845715513dfe44686e309ce1e0c1a685791ff2147458280df0642266c4c8857121c1306e37e90ee98031ce43b34be9982e0acc5fe488d868e285c5828a2705662232454c6870d0a0342446c6ed068e2c1479c8a6306f21b9c70144f789ce0d3427b47e5a1be3dca27bd0e51f45139e582834d068e139c79c80df064222a427b8a628f5f3dcc60f44f78dce435a273cb0501be0d1c19084e709ee1b8c3b590dd14321dac2bc87691ff214742b884e5107a1fb47b98a2889ef2c1406f834d068e0c8460d86f921de13dc3d7852f155a1b8c3f247af8642037c60d86f921de1cb437187230fca220c7c28585073642ac591453f8dc6434a27bc32101be1be4877872d160a0d341a38be9157a223437181351efe2cba273c347160a0d3406f83210e4a139c09a853f0f5e13dc37e8c1b21da22363968b0511191ebe1a3834d01be2c1429f87250642306c3d78abf8dc60de4809488d8dc643a23d7c6f90f5e3fec45288231f6d1ebe44690eb17f914fe190853e89cf139c29fc53f0ed61ddc610453f8a7e1dac3bb8c068a7f1c943b5877718aa2bb43718f7321be415a273c4e70f5e1bf429f47af8f5e1b8c55f453f89ce1c9429f8c1b20b60e5488844e78e4a306c2738c010ada15c488c453f81f60e4c600853f222a22942c28c1aa22b1fcc73f44e78df2139c27b410f81b2043a80ec00b2039441e02090e78bde05fa855c13521cd2b86006801d01e513de5f686f909ed2afe29486fd21f22afc570912515792b867fd8395114a449c3f98a7f01f6436255fd10716ad22363728bfc89cf0e6c27347afa2062b845f58abf182e2cc461086e5222a3dfa392c52915c110562698415106620f430e883f0f36221408b84170e49139e5928b2309ce2c9a27bcbeb17d22fb4273c6e52211105626984f709ce105408b87af0f3620fc44690aa882b105420f883f11061c92893c0f902be39fc5ab87f3114a3fea892c15f165d3e1e7c38594a24703ec07c8a8295c3148c2978ae0a24315bc272511f888210c428d511d8c0a180c28d51158a7e418a889c15f153944263b890f89f5705a40b94e0b9c1644247d58e04a2130b5416c8d889c1736447058e60913f227c2ca51018bd608e40bf50ff8df2447a87cc56920c53a962918b498dca15bc8314b05869a00ec07980d91d02036c00e90ff21f204ec06f834706420db41b485550e563a941e68b4904222c1282dc5712239138e1f084e2989340247b04b05960a29c44de8c490ae2298a624ca9d14c63ad482d8a16960b312488091131609441e0af8ae6989315c488a4b49807603cc26d801d0292037c09880af220e31242b8857322262d22624c5710ae63122883d1090f0a29b488a91018a46441c2919101223f1bf450c511da2361be437e8b26a237148c8805115936e444e5328a11222a266a884d0fd221230045328a11074226da752c2a105363a9282dc52520b63f22600d109180244642949112a2332b8462a8bfd16a6445e39691158dc63dfa889d11102be443c573511196ae443e371910d8e5a40642c2510b955a057c5914c018df21bf460051098a46442488086f90dfa2ad40af8b26a213148c8819100a20f1b9437c9062a20b1c8c7b2cf650b292ad637c86fd1569440e37c86fd180d44063709062a1ff0d3484f80db21c543f64d089bd02be29a287dc73b213e1d8436a8e76a1f31da41a6813b079a0a8414d803b01e6007406d90f786da3a941b450f587c211c2879c08f0486081a878c4bf0b393e261188f889c170b4470550d184220dba572c2190b8d22a63768ae50dce43423fac7f5115143be29190ed8dc243ae2b89062a1d3037c1a683210fca2af47bf8b2f21cf0554872c10521c700ec07947e59ee63fec7c287e49837438c5738c0118361b8c73e8f730fda2232871c5230dc215c483184e50dfa3db45f688991fc143867b984e521bf20ec3f550dd8ed6299286dc4c50b3943661ca8e7ea1af149482b883d0fda285c5138f7386f23dca86ac563203d4346561837921a1434e44a8fe09f531c047d488a4a1a32acc867c2b31c0543363e987dea197100425e8450a19302041a581031d29427e09d909e87db0fb40788f5ca16742cc22450c78f321952862c6870ec5227e44f884ea1870ae437850c18142009a85fc0cb094d42f63258275044542ee1668362a173027411150b78972128a85ac05b202d42ce01c8efaa1630f742b250658dc64192857c2a7079142b63438e8aa157104c39250a98d0a127a853c6850ec9429628c815aa147) (ReplayFast.packedGroup 6 0x10fc1fb47578df21d5a89ec2a5052e1a4a6acc26b0445333e07684f0998f103c3144cc5998e070c0dc81cf1989331e66381c90366333a663cd59198d44ee32590b8a2731a1426486caa26f06cc0dc8d62a26b1a747a55133944644c64c8912f82be26b2896c0f506a544ae135864b044135660de8d58a25307a47625127983e0acc6025125a24a449c6b682e71a49449e17282e31a7544966fe8d3705de35a20bcc5eb02f11d663048758a24715d42988ff88c07180c38751098ec61d943848fa0a197189c86541058a2e0414084910909413ace37c8eb2a23315ac2ca51158b62170c37551118b5e1704375510b818e44260608026a2031324875c6cb092e1b0a874c041008a13c2872c5b70b7a1a5282fc1a90e1218243b3504d8afa29da7e1d0db1cf204d407881091f86055a7dfc1590ac2145c2534fafa1b6200473c813502ae03c40848fae9eb71bac2f684f09a6b15442a9836e97cf1dac39687578e463efc3ab4ae788c2009a56fc5331eb52b5e2998450956b1e041e64aa9807600fc2784aa786de417c1b44453a1b605640ab810908a520f67de8764900315f473c90db026a142c084815709e2026401f80268fdb00f488047eb8e621d323d7c09901a11e6e7d0868b8ec21a2c3b147978c2e139e42387c4882304d42bf814a874b1cd444f42f18a16145c22740f581ea0d3417887ed0e4a2aa43d7841109ce1bb437280e31aa60d64190815f0ad2139430e888515ae0e9c0d58e99074a20043ee87771aae0f1414a8d3481eb1fb455486e50822038c3d7834d05e21c942b484e50c3a221427383470dda3a6439286e50ad2038c272883d0f360c840af861d01ea045c03588850fd639e428585170eee413439484a90c2210842288d4f06f22f9a07ac0f501f239e43f544118f5e2aa43f6834d05e21c941a3832108222ad42b48797132215a43b490e88f2f1da455387970a7d2ad63d787ed0eee0d1c1a687af0fda0bc43928aa908221b9455a86fd15bd2ad62b48321069a14fc4c844118822139c1a3813b079a29dc150829b0aa215fc7ec836f013a088c05885bb001e0b0a208c7af155215a43f686e5069a0bc439284e7068e0c8453b85511fb205c420887690b2a214c41187230dfa1e5e55a8781156110463b485690dca134c4c786fd0e46221430e84e10ed21c8c441888b1f0a10444c789871f92267c3c089a288230f7c254813b06de02742c08e7921b63e0c28580f50a2e04242e08797004e1044019844b13292b7e56f8aa68ddf16ec3774adf8dda1ddc1bc8e6095af1be48844ad181f62ab67fd87f521b12aa63d7856d0fda1ddc371834d05e21c9427383470642439488586fd0e46220c4458f8510ae16542548aa914ee153c2bf90eb14fe2b5c7e484ad09622b9c56f8ae3155a2b42875c15f136d2ab620090a89553442c37e856d0eee1c94554815f155943962b68777026a39e486d8157029604248728a210a7e1bf45084aad955a2af4874c6fd0a7d439604c8fd902e20b0c2e090e1804e02ac4f447ed8fda298a86dc13d020a05527bfc76907991fb627387ed05e20d341a3813b21fa3a0486b8a770212055c7ec82c3013205c42e08027015627ba3f6c4e7069a1b9c37689a101c63dfc51347af85e20d341a390db0642301457590fd18a61494071897d12fe04d43739057107a1fb43d78e8121ae04240ab8099178202ac01350db85e2436c52f5097a12e0f8a86dc34705e2284c86d80e306421bf487782f113d6437e3b490dd85420f323f8c13306f21cc43f850db869a0bc44ce50d7820a3a023a8c72306321d42869c61700e21e8443450cf8e7614443b050ab892e1332248c4570921416e161836ca06b157c3b14fa59d0231e608490348fe30acc1c987f1103d2aae291852d15a128363c188f51ff214242858fa48e4f423439348f98ed629ba47ac5530aa241643b0488d8d0e1b0a3dcc57721b51d3e29b84c70b3d1056065815685e30d1c1a684e7111a0bc43a784150dda1ee240fc0fb15551ee615986e50af229dc1bc87b8882b2fa42bc8a7706421bb429184d30dfa1b9420a8a790b0e03ec47a8723110622147c2883f0c3a3f2456287830b3a166c55b881f07fa12dc55d48f58dca148c26987690b362b0455b90f121b62aec40f83fd1de1105637285230dfa038c07c8c7921de10543b4859b141a2caa40fc57120ae138455b83e115711ff609b84630ac91d3e2738be90e9e26da3dcc14b1c0604dc15f474f911a139c2bc8a77068e052c09b82bf14421c0e159839306f237fa31bc5630ec10bc6531834d068e139c44686e70af20c8453b8be905e2038c86b4301857e04dc0a542f189a6448c47c88f515862a0c15981330726161c2b886e70e620de41b187fb0ffa1fdc3f487f30f72207c4498f7305e20c0418181530e9e039407086ff0e06024402885d70c6d3dfe1bc8d4e911b0d1c50b888d068e284273fc5730a7d2fa62bc8b05826a052a446c4e70af2223453bc13b0295223627386ed068e2824446834d068e263a446c3790dca13da3f5c6e5163229dc1bc84f781c6353a273c4e709ee2234582834d068e1c943f58be91cfe2c6453b8b250ae21ddc82b90091fc139fe1a3834d160a223427b87eb17d21c9406f8a130ad21b942728f6d113215a43bb8fe102be2a9a5f4d10b17f91fae1a6888d0e4a13dc3768347160a))) (q (q (ReplayFast.packedGroup 6 0x48b629a91f495630cf41938ab0874b0e6c1d2522b94ce48a60af899ea31303b48358f71914204a25f6c38707022fb259ad1891ee22cd2913c37b0dc61d32912c53709763dda911c0e901e2009a910c3190e95487e31086251f41438e34382829c0f438c0a54dcf8e760d826dcc6fd0df22fca1b0c13b21a10d7e1b08dcf1c0e0d7c718436186c2371c1ad8db886c30d841ae8e00a43b0f6c26b851a8ffb007426d87fca437264c82b8a309fa7148c7e9521984de1d9a835cccf0a6a40bc8fa500f8a1641aa716c0fd01b937c6284900e9bdb04040344d339a660ecc1d58ddf1bd2137c6984d339be20eec6f98d3309be37b26f8cd431c56137c71a4def9bde0ecc1d58ddf1bc211ac6f24def9c5a0eec6f78df108d637b2716ce311c5611ac7165217a42e0ee41de8deaa42f376c1dd8e1a9bab375490ac3b9075e0ef46ee4dd5a42a37541dd8e0ca42b0ecc1d58dd2a42710140344f7187023dc2908c4510896178c77d520f8afa14d48fc520d80ae482e0198086a413413c7f28f9aa40f14ec094812b01020d3a902ca1302c226aa8ffd1ff1e31480e4db816114bd3f462918fd0a40314ec66780ed087204a28ffc53b199e03b421781289edf228c3fc83628f4b3fe42cc84c70f111ca6269856f0f49108e296857307c21b8403bcf6f084501d603a800100ed1c8639084f90e5147f63449084a3e31be42b986e306f63d8a847c6fd065a47c27e9cfd30e513f06099908e903f1bf47e0881e988f311c6048c590dfa47da74dc70b02060d2c74d51fb820201ec09451f9999e47d42f68aa907ed086e10d8211016147de29691eaa3eb03b476551f387060ddc8f946ef8b561bba8f9c6f90ade1b847b151f19f7243ba8f7c537097616628f6c37b0dc622528f5c57307c23d828f4c52f01c62d228f3c5070b31455e8ab8a2907122822271c56f09c5479608480d9004d455e1be838314313dc61be8383164d3cde4c3816113392f9e0dc915696531be45f3445b8a523cda1ffc5211ee10b9e1c48b2882330b9c08c43d787ae116a1eac3d507fd478e3b991e2a38315a48e050b583ba42d289ac6012269043e02c810e9ab3192c6ac5129806e44a2555c52f1555415e292905690df1634437417382ca05ca8dfc531237d478e39a83830b09453e1a48103229d161637c858495cf1294251840915cd478615391d58f020f227f4c7090e0a3e847c987629e33135478c4f618dc23fa4270448d895e0ff4246449b89aa15f4051c5650146126a44ac6f9112a3d82206c05d085e1032713c3d90b8216bc2be91d49b1f1dec3bb895e9aeb363c71382e105d635d2713ce151cb20b946c14d8f9c4e363c16e8e58906f1b9c41b84e4a3bf1b9c46651dd91463dd43a54ccf8afa333a800c3d907ba40028edc5310aea13ba8ecc3d90b8216bc298857523a9475e1ec85c10b5e14d48eac6eb09dd474e3a08564a3a316bc2de8663239f02bc3304d5d8742399266cc693094d334e0f4817a998b23540af88ac90bb331466c885d1aba070466951cd852e0f228e5d141047542be07a90aea38f0a941e850a98e16471a6cbcddf1a1e090c6e04ccf8a6a333a6b2c3dd07b642a266cccc519b235940d88d96a39307ac76a51c78206146a8e2c95307c225628e1c96f12d20f844bb51c18a3e16528dfc57509e146f64f380b913b53e9e2948fa6a2b302843259158a377057c4c551b987420e6c5cf51b78bc218ba8dac00b0d07005405843f9807e17a41fc467d8d0619f42e351b382be268a8d8ca29072628628d7cc5d0eda318a7c4c09d1f110dc60b8816f06e14556028915490b3059c42c4c6b80b6020a633cc6718d546b62738614a357181c0d151a98bca07c401b817aa33b07948ce51a7908a218a8d2c38f07062cb28d1c7c30f4201ba649c071190b1e843e14c7189121e9c05e4557891229622aac5570aaa4342633cc6718e207046424c678386319a63ec609034d31ae63e8c6b0392324a8d0c607034d467e02d805704fd2cee59d83e1166d46164df838114512cfe8c28b3e97cb0e6c5f2519d8c0e016c0d3519b8c72082a633c1cf18cd3aee75d8f3e990f18240d14c7b80c20682634cc69190e31ac0d88c7c98d331a40d681b718cd31a663481c118f5466631a8654a32f122474351958ed62f728c9cc81192206b46455191806a021a8c7c05b0349463602d81a0a317181c0d24c8da316463463d81c3191946360dc81ad1909462e63e8c930366321a5b8c76d0ed62e4257fd18b15fe0e745b8518b87460e7c57a5189871e0e241c18b1896530e841ca8b28a30f01348b95185872630428c1c609034946063ef828ea2ff01340c7517d8c76082a8bdc5f50c2d45e6028826322e545de1528786a2eb045403751738bf606328b8c0a10d2d45be5c08b7d095a2dea8b6c0710f3e1f828b5c61722d3211c3e7516780ae033a8b2c9a522c7274c0af8988a2c3182477a411985be0b8c6c3410f8232043a8afc0291ce9457603380610941456e7608654a19b18ec122828f219a082a8abc05122ad456613b8222a2af17e48aac249051e1f440c651538b42169432a515180e2204c3d14d37a2a234dc1748d68a2a30b4c1688d26a29f14e4095514d8a321d828a5c63f0cc145263408407093d40ce3b59032a28f149c2578594a28b149c2b68594a287018482f5141813a089a89fc0390bc6) (ReplayFast.packedGroup 6 0x301a767cecf07360e8c5e64ecf98420e5c5ef4baf8df2443a2c0c379175d053e0a789b90b02053c0048ecf1aa9421e2be8ecd246541fe2f386e89d9f2674198813b05ee11947678781209e1434569857d225a1bb43718e289d9f445c19886fd23d2413462a4d558fe244ca2c0c14f001235542c08b24969f15f42b2458195020cf42c08b3118a22d7437c91e9209a2d4a5a1c2a50799160619e852f0ae61b8c1bc8fe10a7e2254449889b0dea13f45ae882910761e0482b876516a619ac3428581169e2d0c2558e829aab053c4ce814f0012284c2b98d551d9e3f4e8998f5b9d6629aa767cd5514d6413437c8a5f1d970cf48f44e21842209f26dec57d1b1b3d6c7654d558f021c2c86a876097f7054469145818a663b347ae83eb1c4e1602593c6130ade0f847e9435d8f021c2c8ea8e210eca386c152912b1b7a0d745d74b1d88aa115c4378bfa92f70324013414f8012053c4bd8987163a14a4591885310461b8c73e4b1d86621bf4294856b0a7e1b8c58e913092f7053c004815f0dfa14a437187f1064e2644391888312f63e147e489a29647446425889b0963b0cc42948e7d1116215c88c84a9095a26d453b854f156242144df866b16512c662a78561029525ee29487811d161a144bd9119095a26624bdc6fd10a6208c3919005064247848b1414f92f6053c4c34ae9840600cc574414f92f600240a78b190a5215ac19e86e3163a26c44df84b10df2441258ec56b08ca1e0438587610eca1cac34284c9136212c42ca8e6d1aaa21448448f750bde1d341748d8c963314a42b58465163a0cf437184b108ce1654591885110a613542be8f7510463f843918b190df204ec5698b26964308ec058497b8012053c0af85290ad62654258859510a23dd47f09131209a25ea574cae9040525ee4ca899b08cf14a42b5897a829f053c4c3814f16423b3c7668f5d07b20fac233907e8b031604375507f8a5215ac3758581067a26fc37c90698a7e44c2767cecf0dda1e043718d5701c626da767c33d137e26dc37c91e896430cf48348ecd1eba41341f58b190db614a42b5853f1fbe422437a86f911362c9c42b8ecf223212b45905069867a44b459180e30dca1bb46a04f65820e4032759c6e31d6511a623488a320653b3e3c0907e829f15ac499814f1d9a3d741ec83eb08ce1b6c3758581226246cc759d2391fbd160638385c30b6a1e0484d4467827648d20a7c93302be14a42b58581029e1b8c898899b1fbe04cc39884d31126226c40188571076446423384e0829f14a42c08c510dc646cc53b899b0a9e34d40a79119095212b44cc9085020a19ac89d8b29054a0c841e3414f8e5a213c4288f8508d2053c8194c518f023d5a604c16f0475300e32c85c697ef14247674ae9a0d20212571d1390d852b4e2c687810e763a2c75785650cf21a142314ab18aa21e043b183cd1a6a1a1c152913a92f30e6c759493382be263a0c2c29f0799041625e91fc801300247e280091f6a04140c28ae91806310c29783310dfa24cc8f48c5101e225e2499cfb518061bf42b991eb18a2413429f8c1c830b06147da86e30dfa14a455887231116215c9179118830b2b4c0c28fb517fe03c449949358df23022499cfb5126a24cc6ac4ad38dc6061456985290ad62c142be8ae3188239f42588f6495a73ed48f28bfe830b14a42b5818512f71b9474941859f6a061437e908715a5061626e85290ad61b840c24105820a2ba45fb8c5107da47944bcc97912f635628f2c57d16092fde7da8bf71805421e19891e8820b1b8c0824d59826a479473c41058a523ed40828d5915622c1484386fd0e4622143f38fb5156204d401d80df11b223747b98a251d0247960ab809923c9421e7da8a149ab315f45304bf786621bf48f441058a523ed408280df156243e437e8a14820b3ed455885290ad604d450a86fd0e46222c42b9119029612b42a784a90a523ed44cf8a1511b2237452c83310dfa10048428f610cd60f7c5948a6f1f46142c082803308952d2605984a68013002451a48db8a12413a004d22b1376299c00483491fb61b8c376857311b61e1c714852917ee432419d89d491b714a400486e306921c2c081831d06363f6c2b983c711b6039c34c8767243218245a48bf794c23a4c5214b498206432474a807b0349236e38581030692049c095853b24810026232800911b6300c62f910307420c9c887852311ae314246dc52907a9235e076924287ab29bc87f8a15030f0e84193910e80130024533418597fe3a4c5fb40098a52002406f80ed142a298437e83271691025e37e9086801314a42c3857308ca490c3718a1511ae236c53092310dfa03ec19384d316923a4c7b0813b0e76427c7e880e101ca0dbc1588883111608146ac87ef107e215c1a68305060644644ea8185030e05440a784ad08ce0f5404b8008a487333c2be853523ea475c7c0803f0bda41ac37591fb0b863a5a6acc09d1be235641e3524180660f1c18e923f83ba1ca602d808688d33dd430e85730a461b8427084690e513a4e25883e11d261652915d22b137548f62f786eaa4770da4184827c95470e8c551523991260e6c7c290329d5f163439d8eaf06dd11a6234874aa46f08b476c4d599f3608ac6ac5235a1121bac15c836ca4673b5c27a5231942a289440fc327103d2b4650a8a2515a229ba917c4b11485)) (q (ReplayFast.packedGroup 6 0x11483951e181be29da8eec3f507e63b5c01c85e30405471e350875e8a9314042a44ffd8df21cd41cd8ffca363010477f5117888a18c261fc0db058913d62be84f51d9a30fc8304f518812146a737c52f1ea239ba834c6cf0dd616a4387501d8342068c0328f589e63180c88f4f258a623cd481791be9d6310e445083f69d3f17b48304e6f8a5e03dc08b4d21814a089a685c4051e31308673281511a412f2e1d183a11795236e46d839b0726301a46dcc2107422faa321c78311b63fe221bc6430bd2159439f8660830f10dc74f414f829e061a684c29b078d2fee2918fd697eb04ec5e3c73b06dd2ec63c383ca95df051c2b24ae19c3e054468446438bd2190c330485b85420f42395c2a1078d0f9601885dd07ca10ae40887c302e50f562d98660829f1b8c21583d5074e05340a78bf50e560c842bc80df15c22bbc2ce8ff90a122f1c1e687651cce216c5fd4aef88560f541d3814d029e1cac19080df0f062f1a551c24913851cae1d3814d029e15e43c283d521e22fd4371814d15c240740678d2302a2399a215c3a7029a053c91c872b07aa0e9c0a6814f085615e409d8e0701b63cc2546c297078d1cae1d3814d029e10ac79284758f0a471a215c3a7029a053c91c83d5007603cc1ea842b0076036c5d8442b97ea0e9c0a6814f0af21e14878859d07a20a7c35b86bd1a1610ac38c8e550e9239ba215c14d01a646f469143d597ea0e9c0a6814f224619a48ed87830f0a2a341e2842b1e4a04ec4cf84a90dc614bc19083df07aa0d1c77691170ca608c423a872b06dd10ae1d3814d029e448c3c28a9b074e05340a7866917ea476c2988a8d22461e0c3c2906902760c8407884d50b12037c2328f2f06d22a9c185830d068e146c21586e324652a361d3814d029e2fd489187850f063ac455183c705422a32551d1b115de1b8c1e38e1f052e2a8a5facbf50dd93cc61e3822b06d12f1e53786f921de29825d8c46508d23cbc1b444698b0e47745e38bb1026611a2685c14d01a646f46854bf588ca0e9c0a6814f22461e0c3c28bf523c20f148f4813b1e62267c190852f07aa48d42f791178476084488b43d58a5e0f52798c3a7029a053c8f091e90276448c1e2878501e2135423291071e6242242f080b11e5e00541b48aa706120d1c041885d13a948ce07b852f178e1be4391888b0f662edc4e0806d022d47a61d3814d029e448c3c287831e493cc62bc8589209116ae2d58f30a3c30e9c0a6814f22461e143c18eb1133e46c619e83c70a5e0a5c88bca6f222e280a792ca6f225628925facbf51e493ac61d3814d029e448c3c289ec951b0cf419d8a8c9b2346c41cd83a114112b0602b80828e971cb46c84187830e1d2c8f085790296158c07a832114ee0d4c5608b758f063ac2560cb750ae62b0453786f9225647a460c51e1a3c2061c2bc8a7716ea0f1c91992398f060f2a234c39b08d148ce2b986e3158241a4119833d246511a65e38469177548ce6a0922b9c320ba46bb49358dfa24d290cc6f923d5479669a8a76a3c31d2c376510f8066209e1158f2e8e97061c2988f35237e17b433491230f06389c82685890afa1354232814b15524184215910e88eb15cc23a88270e954776398872d1845443e2f68b750dd6170c3678e970a3604345684ac195823acc5775069978e44ac5d84187874e05340c34fc18e161d926c8d1dd2065355e11b86648a0b14142b24d558fe2284a61fc5e70bd213d25fac5ad0b7619825bac3a7029a053c3c291230af21bb43718d570296398409c8b430dda1194058803d05d23642591c5871f812c76291852d187d2b4e3f88b74912b1b8c2b9858717d6443c5fe81330e623f8426985231126226c401883b163a13841f08bf485eb2f0c44a912b06762dd20a7c009029e061c17a89b894e7101422842f585ea2b4c591813b05ee14a46aa8a85064e2ebc1cf8aa714ea08445394b2395a62c8c294833102760bdc5d7839f154e26a410889a696470bdc6aa89be95a714a42b58ad314f21bf4193853e95a71bf42b5906885eb261c56991e113561be409d8529067a1b8c8f48b290e4619ac44588af116226dc4d3885701e20a9488c8b23014e0f1c2569223020e0bd44da51e1937e31446aa4ad38ad62b4c37c90698a520cf48344ad3937e2ad415289a685eb162c2048f19097a4214186855f06d9061e004814f05ea061c5695163895a44620c3d1630a521bf417b8d55030e46ca8b1c7f1226143ee06a81529aab1e0487d4ad385ea0024569814e82ff17ac0bf4ad3933a037c2328d550dc62b4a89cc78121592b4e09d86fd066243bc73e88831f0a297c7e484d50afa2b4c53542f585ea24cc00482f502be458c00491e1227247928fed2210e4544e619085290dc62ebc59483a30cd6262c4c682a522714796004898b054a0f1a8f0cc512365458e0af916323662ad4152898aa2c744ac8984217842e0dba17ac2f5133944ae2b98eb285eb053c00482f522563144509512b8012053c17a912b14d6284c14f852f067a1b8c594866b13d60f1c89cc211247544ae535852f067a2ebc1d18a00a22f0e8c5d74fd38bde3bfa1aecc21182e40cc7b48fd685eb037c7e98573067a0d7489986e3067a03dc2978fe106f2226c44c87b30fd2208c08b82f50e42284c0e4834713a50d763c0835d1c360de45f54fd38ae63f4a887cbeb1d66) (ReplayFast.packedGroup 6 0x1fbc18381831402373c4f5499980fe0bd44e9809b133224d43858a5f0dc228cc37690e314463d5c904878d1f3642cc50050e38dc2134c2b98f9711262c8c533845508ae21bc52b42f58136297c370852309a615cc23889990a7601fc51985870102432450986fd065a03ec3918f6111060f7c41f83fb089e189c533412d8dfa0d041bb8f971126226444e87ef1046201c183872103720f0a04dc07f146604b44e9834108e2266429d91f5199e17b4076893508ca1bac77686d301360d3c17a409b81da163404d412d88e22664076812d142601fc040853b23ea333c2f683ed0afa135446a88d1126a16343f89089144604ec903900f8aca027c80743f38bd20fca4ccca4100fe28cc238899913a60d048718a5f0dc22c9a4ccca410a5a01fc519893508e2443c52f91251332284a892ca5f0dc23a6c1a58a010dda0e2c19b8e1ea21f11c4871c465241d42ce1c582890d5a37ca856c6fd0ea1421e1f08e40825b040c040834b02592ffe2b98f96926b2ffc8318a6a88e301fc23889348b2f14dc25d8596a0b71a242514ec79dae3b1c1fb4eaf8e763abc825c36f188f193c231447188e22db4811899e93331bf419691ea932b208c825447188e22db44cf447196da421c6238aab133626544cc83e10dc212ac2384c47988e416a843c57919ea416e82d8b6d1346418e1c791f0a0b72db44c94fe58efe42b27efcdd3045636ea7b2c5311e693d7629b84010976112a790c3db1e412db60ae8b6c9d8f17a411d4b6d96da3b1c7adc57919b228d2763cec716d9316637c8fb696db2db462c8b6d0dda1b8c2328a2b146a28c43bf83e120ee39aa623c77f22452db619e8c470a5e2db44f04f458a622aa47924b6d88ca230451c88c3145628d42b986e3175e1cb437c8b2907420e8c8f591fd0cd6282c4fb8a310ca6084414c8361047609f40538b6d033a488a763c5370af21e92759c77f1ead399e25d84010a6e42cc9124d8b8bd2177c2244d5d83ea0d5a623c15d188d354e385808a9a6f029c0834d238efe022a67ac77f21e130460c9829d21c53036385875e981730346089219181533663bf8fba988f15cc6238a1b1fc2226c41d8c59243532de071883698b3448c62ac77f1469311e2b98a1b1d6628e2620c6fd065a1c8a60cc5df0c51301e3b08fe50ecd2ffe03f8a32971b20b441c4b778a16389a5b6d0870bde42220cccb231125043600b8199021a3b1c18f4ad18b523d1249ac07f1466235e0a6815d1e6d026e2998f5d1d9a0fac71385ab0dd642242e186cf07da026c09c8e970fff041c685409b87da14cc2be84d50aca026c7b2846285eb34dc6b88dfb05ae34fa0a7c7ff1fbd01fe0a782f5212a1e143c185790a7216240a68465180e01fc190834d11ae2b4409d8a77154e037c07380eb0236047c0b7809d0e56409c49a91ef0436034c909901d09b2156c82d4935926a311c31886ed0dc63a945b68c4117fe184c6ae4ad1980e42543c2878315a12db65b68b8d064e43ba03fc46500fe15e453b80eb0276301c1e38827154d11a67ac81a687ab16bc2db862a859b16a41ea407fa12a1e0c3c2846900fe301c07680df126a2dda03fc469180e15e429c8599212a1e143c1814d0256049c07e8101057e30648f7843900fe333c7c58139019e237474b816b0dda24d41668b76983311a429c812b0202482c093472b8b6e1704387921c88d311948f490950f0a1e0c3958468982f17042de83dd23a52b862d785b70c5111861ee84611ef10b3660b91250dca0b345704c07a12a1e143c185790a7216642c484650692040c7ed914f025e1bb40758c0702760f1c6ab882706d20dbc0b8855b0abe1cfc60c8c5523de01ec219851b0e1a0c547518c59104e0a5c82e828498b342543c282ab014e23747bc4c55a41a46442659241002a017438680b1227a129a60cc349078e209c1b4817102760dbc7ed810321920a840f481f720ee490405885f30e1a00847504c07a29e039c1a48fdb020614e409790950f0a1e0c6038b97058a016c234816d014e0a5c7bc85b703492e5e1a483c696ef305c752833b172e44ac5bb4c1798b244ac60c4c078a72453c0738103069204bc1e381dd05892f2e2db83db0b7a0f7466c4bc38b6216e431542f585ea0e9c0044bb98a46418a17ac2f524661bb4371814d08ca0f3473382a5053e05446918099019a2e2e00580b091b7129c35584a0912b02642c042f5874e002444a813b2466053c17a86e30dda0f141a4834d06421e0488188db01be048c08f8aa721de31545fe8b8b07422ee465a8cb71be633d410881b7203a36ca46dc781112a48cc0a782f50dc61bb41a48a7723ca15444f58361045a236c71a8d5305d2362a46dcbcb180e0e745ef4895874e00242b987811eb6288a17ac3a705ea00221aec23322510bd6919814f06ba0bd22c0c05701990d763c08465078e0a9c152835d01be2f0c37c8bb913820cec752435d878e049c88791e485eb48cc37683c7054a16043718573029e1e0444a835d05ea037c5e1872d2256305c291883685eb040c2b9812b0a3a0bd21aec14f02061b8c2b988db2192037c0738b1d058a064c767835d1d662f0a162c31d062e1c1c16248db820637c4093831d03ae064c7678e1f1aa60b8c6c548958dc6225446d83271c3d48ce0a7846511ad47a60768ccf069a049c040803920d5216e07a885aa0e7)))) (q (q (q (ReplayFast.packedGroup 6 0x488c76648d382e205bc1b448cf8bc618aa212c3fd09561092421c061034d200e07d839d1fd9179e2f485e709dd1fde37180968e4f14bc19886fd0e4d1e961d18bce892312b405c84908e5f16cc3314721a0663da405a46fb8ae232da37bc6bb0f1918ce37c872d1ec21c8c23591fc8af7015c013454788fa41da27fc6e11f2d12de29d91fb004d11e62d7802687e31c2c60343ef8aee13142cc43e981be43ba1ebc06101990d961f0899901890c1e67a8685056b12fc2a78551093e14543af4193957612ac55b40c589560312097c19301cb1c2c18e40d582763e0205bc0df016b15c45fd409181aa02dc097814d02c2024405a85230a5a480c5268a4107d2333a048c161012202dc53540d591ae02de04883a7016e15dc07285391fea03542cc40e5874e03942608aab016a05744d140e58cd2448c06ac4c50f1102de048812f074e15e405b85390f4a294c51d852d016902de0ae8996816b0cdc1c78bae81230cdc0b0812f0b0e0534371837b012202dc1eb8365240a480c52688cf11a61bf41c380fb09a6148c2b8857f21de3f447b0875101ca0384441888507be194c2ea80d50fde20fc7ba8e89060e0c0c2ff8055244e295c15a85470e5e054c05a8ede87af02dc1bd86e3074e1e342068365816e02440ae81610b1a04bc0a684d5149a15ec79b9205199e48b43f883ef1446422423c40b781221b8c19b83a7016e1dfc89186ed1c5242541a840b781221b8c0978b49016e0f5c1f8836487af14e427f84c10aee166425b83370b0e28545218a5907ae298227fc5790276292c8478a0e87af1bf407d852d07fa134c8468fd0816f2d2404886e3016e0f5c1f8c4c10c650f5e0978365941e1fc450f40b78aea03b453b409186f61b8c19b8161025e161c0a68b27171a0fc43768c0b2406288c46788d309a6148c2b8813307021cc429f8fe1106e13fc37d86f71126226c44c80e501c203543fb88031076208c0a98365012218f427087210b9e3b7c42180b707ad302e38583a7029a48247cd86851402034c52b838b17cb02e468e4b8d964e0dec37183a70f1a0fc4206c6ed1cc10fc60978b27171a1c2c2c684d511ae040c29a851b1fb603b466791ff081a0d2c09483f11fa92e360b08a4c964f2c9c2388be5171a1bb4593857709822d2429c8599096e302c1c5833714c2289452c85230ae204cc05c853f1fc213fc87d889298171b8c5018a43144a3a6c1c0863113aa184c7324be5971a1bb459385770dc60cdc2c683a7029a3acc5f285390206166425b8c0b047a0e2c0698e1f196a34741a58f33055e36cc1248df298171cec501836113d92f967598b48971b2c9c38586690a62131425b8b4902063aa4206d22d01da333c568840d02512d260ae899e964f05740978a4f0efe42544cb4995987a184c5c449578aee12dc8f386f288f304ec2b28479199d1ffe1f687ff2445255642487c4929f15b4391c5292209122e343905288e31dfc3dc43eb89f62652097c16107d5026e342812c80ff11c404d807f01da11942bc8f450a7203b42328ccf0af2166479a85ed1d620f6426a83ed0a7204a408085790b121c8a03fc3eb00fe04bc51843eb813615e4238853908ca0fac8fc848a8c67290c296923087d718cc238809b0a7215e42cc85890102122c26a83ed199e03b479a920123ae0fac8408723a1121bac2e18e97201d18ce319847100fe11941a78723091620e6667906b01da00e4093472380fe18cc1a78471013614e42bc85990916333c0768439024d18ce232809b0af211c429c81030c664624245463388e2026c29c85790b32040c900848b891604bc530448ba0c611c404d90950a7215e42cc84c70efe04bc23291f914c906661d08be4825f0664238809b212a01fc3c4807f164e06640978db908e2026c29c85790b323abc391412f88e2026c0cc909500fe1e24238809b020614e45a48321025e01ac09580eb01be2c9c2b7852309ba15e42cc84a9212a01fc26384bf0d561bb437184e5107218cc2458079129e0f8421283fd12aa255c5c6494f929e25445c6cf79014e2782245c4dd08ca0fd40358523010e015c5c683e11a3e39a4212848b145d2e3619d8b7896932e3437c8471164e066404d85390af2166484a807f0f121c8e2b7852309ba15e426386e30e46221429f8b4918152e36593819900fe28e24cccb8d13312c9e19b86e5164e06647119004a1670f844cc50058a46401437c838f2219401629190ff23d6291a711c199013615e4238853900fe1e92593c19908e2026c84a807f0f1206642b7852309ba11c404d85390af2166484a84c70d7e1bb480291eb0df21b8c1f084dd08ca2c9c4ec834b23ba388a802d1ed148d3abe1938a0a833301fc04d8471212a3154372809b08e215e484a877f0332148c9188a150276423a0ccc6e5066e0664238809b020642543bf85230a7215e42cc84a914862c9c1f091eb133213f441c8633084a01ac097834b13a90666238809b212a15e43bf856f09a647bc52c837b08ae3abc512819917fd3abe04d8471212a1dfc52c84dd0dda05344f68dcf01a6280c05c8d18969304ec291861d1f7244824ccc5230ade138249aceaf0ac911561168f2e85eb035407d813307262c8c0a98455169104b63858f9a813701fc51989350ae6026c52f85230dc20bd44e983411332284c37e838701f6401409688831446) (ReplayFast.packedGroup 6 0x298c4cd833d14aa27fc37686e31c3e057c1d18a5f1fc6299252ac09114aa28c24e8c09114620d244e88a55951a27a24e8c091146214044ff89d114ca314453049d18f76024451883490a020f1c53186e30dda3fbc4db875307461e1c70f82a7067627423ddc0910f7628c2510c1df2315229e3c2874e8a971e143dc45018a022884531854b136e229c3b486ed0dc61dac5328a611f82354c34289ff14aa034c1cb8be4914f298c2a589b70a0228844538ee914ca25e44518f751f3d3ba60488a3114c6229c0af899b069204cc18d86ed05620de42b686e3029e0e5c4ff8e9b13a20cec714878114c1229e5318a5f114e266c19e852f1dd229941cd8bae9dd3298c4cd833d012228c43c18b750dda15443718e2901ea166c7819004914f297c0488a31212a1eee3c28a608a973ed4280c5010a963f144db454b9422152c5104501944214043dd89b6905f057c52f47bb9422152e3f88a628a0328444cd80f9064a2884159850114ca0e5438083030fe622947fd876b14c514065108a11133602445188325141a486452f447185663dbc7fd409188e2480c280847114be1dec0b1899b01fe3ed474080911441140628089b708e2297c09a8f8f243628847af920088e311c44db850185a6298a0a9c587105620bc28087bb02a511c65308a631f6a28441969023147e14b43bc854b08e229941c48bae88e3408c51f85790efe11c467a88250b3a292c52a850b09520ff422b8ee88a97298c3bc9023147e14b47da8a110dfa20ac4118e64892b14e408585890e163e3c2a59071027e15742cc851b092a3fca416c1e5010d02465088a6324360df41d38a652062229c048882d136e43644cd80ff212a48140ac87890952131425f80b32046292c52a8fff147d4366508837d14c640c445287f301f2436290dca1114be0c8c90cca63240f1bf441a414f8e62053a902c539205901ee080807b1d2948060b1899aa0fb12b488c907d109d475e14687e10f2645e2784cf0910bd3c4e13986071de93c0e4cd89d100da28fa6c7c46b08360f8a62fc5390b3d12ce24484b280cb142c18780648eeb317c3ba420d8c7208326b6c4471e05019678981a700ca146a4bfc6b31e95256e6c7895b0ef225fa5eac43f23ad2f465ea8bdd0ef22f425eac77b0eee2f5269dc48913f90b6e2fd81ad22a90b4e3bc809085a30b4c174920105d60b4469d42d3a40a0b4c6c382db1ad50b4e16982ed1ad948166928d2905aa34aa900c2e91a720b646a742e985de0ba416b8e02a3ff1ddc3b58a6aa3fb005400680829a8b47f401680311a8947f6694802f1af947ee188919ca3f32b0402b8fc5019d47d60928447011147b62208630990b00ac6428070a3d7023c79f80bd0f5a1f5a8f4c7cf0fb2479e0c6800704154796085905323bb158c0ad50a38d0a3ef485151d78bc618ba8eac78521e1474e02b87ae9d6348b466785ed01da15f429a81271d6219a279bc98b02ba269a6b7c9e102c627aa69ecf37132534b68e98d3d1a5a0b4c6b74d3d85d20b4469e51d39b12354416b8e04a38f33cc20f8e42a323008400980b0a313117c2534c63802e00740684775986e31743ba8c6298bf317c61c87711861317e3b9877d18bd2e563bb8b949fdb0de47f6512d8eda2d82776c77722593216642817298cf40740d1860718cd113e7768eff0bca113a89ec0a1044d44b6371894e8407080c0fe805b035144ae3bb876b18bd11e60b584791dfd449601b817c9ee3028410f40ef8a6a03bc7b851218da60b02887c5cb0bf2108430b51058b9e2164852c3e31bfb20343e440a38146429209ec0990106009c2c0813d1c5935de6bb8d6d1c060b746fe4d779aee361c1658e189aef0b241688d76a1f7163c09a8f44a1f31e0c89150e386923f6a862c5791f8542de09a905d02b542c624f84a308120332853c0510492063219cc33906762a72848c13502ad423e7ac909084431934110507d8b0615ac83e508d89aa136437848038dfa0cbc4014fc3826a435c53b8fc31c0d150e7ab870b044e19343af41538a86054a6a0c73b0ebd34fe20f83e2845f023c103417f845e05fa693cd3f1a820bac69350818dce20de41b84f91ec520d62948834a0f71b94831506f827602a405790f698771dec61d4b35a25a0d42593cb2716691b6638386d8963b14a458e44e38a42138a833c53b23f534863278d20a0c7148c87c44298a4210a280cc70b21353e0e4698f82a01f419c3b25005811233da7f6c56d0a3e20da7f4c4db09b20b0a61dc76d18753f5e3c090c49efb006c01083db019a1282734c5291cd1067e0cf8f7c9f2f188c7cb4fd5807a11527dbc50b063d3ece1d190329f3f15b47f04f978c3e171a7a2c4d72161388e3428e229e6b1ad48e34f338d0a1e3276fc45d0945025e37280969cd315a47eb4e65866e3eda224c6270891388e22e90b69b7b037c6de497b854a475223dc48108f6127a061c0c312f536e68a883e2833f067c1414db3901a219268ec45d096a421265bc5c71d423eca61ec70b214d302e0768126980f3e7c7c9481b8a1241ba212c82b103610925fdcfe90ec10dc609d837097db0cf419d8a88979f0a3c3e8818889e721243e744f189e240bc2794b8780fe2e1a5c6c0411d89212e4258878969341ec3b3481f8a461b9440f4b27871e2fb2567c07f159d2aae37c901923c526660db918691af)) (q (ReplayFast.packedGroup 6 0x3bc20cdc9ed0d0a33d2021c0432072049a097c9ef178a1da441283ff05ea0ad45e283970a12142c29c8a9b06620d1450a89c116ea04bc18e873903361a521ffc2f5178a283415a8b070e2e1c6c3b4912321ce0e5c34783ff142a1c2c5ba85511ff21674155850b092e0c740ef86ed18410ffe5e282b50ed20cc484a8a9a85eb2f1450682b5160e1c7438b871b0ed2448c5dd84d3072e3a2c7e08a1506620cbc54d89c11fea317c2a885670aee12a43af85190a2a37c440d8be501be01ac5db84cb09ca0ffc41982f517590ad68738bc50ed20a9c4e091230e9e152c4f7871b0e2e0cbc65f8fc1056a2e9c5d08ba321d22e9265fd0e7054e27044f7832f178a1da4357859d197e277267acbc50ed20ad615a8cf4a1d315cc03b50e7872e1da41e7508fa1d2439a77ccef9211d01de29083e109560ff403b50b793ca12c44f15059888a134280cd1bb134d3b0676081729fef1c141604d3f805634fa7cacfc10cfe40623f2c6e701c6415c19287e49c4b233466846378d0e022c31b87629b37365468082551b6d30f60c18c3c8abb136c26a855d1c0d340e01a80f28087010c1fa4397a43a0e5c4f546378ac641620abc15902ae146431b4c3d8722366a617c4bd21092efe2f086e9160716d431743978ed20e5c5df909506a5166e09a90b7092b00ec0a5439793de12544f0839713b627b43b58c2f13e10e5e24a89e10692262c4f78397178a12544f08bbf0ed23ed45818bc90e162dd43b2855113ce1a144e091230b3a3fe42cd86ed092e47b47fb8a3118412c0e3b48b030ed62c1c61e8b0a997f15445ba4397978a12544f089ef1f6a0e5c05c89a6872f121c11e8349177e1da40698d0317922dd42a889a7138227b44ef8fbb072e02244f1806d197d340e3b48f5717931dac4f84bc5a43a27aa24ad219177e27043b48bc51792354c4ed8289074e3f0434284951f2a0e2c06982a9237a340a24acd53074e12541ab4bc98ede2f225dfcbbf068e2f064f0877913dd2efe5e08e25177d2f263bc8bc89f2b1de45844bc58ef22f127bfc37d1f292f065df876922462cd25dfd21d17821de44f08bbf054e3dfa90ec77713dd3cd679a859ca43715e42ce52198ef61de45e05203a24603d2900c5df0d3a198a8f3d0b101a52f4e5e9877b17b5061e23e8186a38b178c83047198e3210840e8861aa2ff09bc8c1516b8a360c44234511b8bf2185c8b487b6a21b211433950f58a6a13ba870c6bf0f1943660de90d88f4700cc04c920d04e247e468e80b080e73bbc43487a322fe18641988072a1b317e420f85d522d6216278fc02f1e3d047602c811d010542a613781a4a06f10e47f980849d9b077c7d843f7807e0fdc7668efaa06b4254268500f8bf2349a669c03719a5401601c90929fff36cc30d4ff3a0d60fd27f1c26d07ad3dbe299808889c73dbc2714fcd98f2146a7b3cf670c5d03961a480e493d315f40768b0491130ddc39886fd065a27a44444c978b1e3ed43954c958dc21be48864545992a323c3a48c96827b015c019813c891b451c336884f10523e142a2848c9edf20cc41480c49dd31da48914ee1a06a403a324c52d0dc243d2231c64908c53ad689186ed1c513a5684a83eb0f1139be87c8783166a0f3a20bc135082d38963b4909486d7125c1b54e1f8bde3b841b4431782e205b418b4d3f8b9e34fa5e3c141178d35ae2fd863b04ae479a6b4ceef1da61edc2d2885e9a4f06348b486149937397c6e682571b61326606587670abe158c253851702b5315e19b86f90ee6446a62ac5710dc23f3a617c7811aa530a6538876d14d11b5e7f48e770dae15925f2c0811d292d0e03082730341298e3bb8c36803f1b9419e8bb88033006400f80d0923718e478448938dfa0fa23fdca63146d0fae1f590950f0631522a0c2d313550fae7e2891a86c71cc4371837b066e0acc37e83630a82489c29f889309f640da1b1c6fd06c63f341f587fa923742543bf8a6491fb246c16988fc94cb29b416989ba94c726bc530c07f1459297e37186e716a929568e28950949716348544a3f985e0f84614472f8b521cba518c6e31d69284637186e7185d27a637189e893ff05b40b7827e93d31b6c9168eb493a31b8c3738c56936f386c6c481af1b61266e03f8bd8919b07140dd8d5a90ef349c43b922a85d70bac6b442d585aa35da167c8cd059e0b946b548cd9ae20b646fd48cb823221dc70c4217804e050c10b46998e160c6c34c876088530f84214482f8cf6421224ec49d01a51ece08f87b28f7700a48bf8f271ce91ece01a81f3158114061258672882f15e41fdc14b022f00ec6ac4091822e02445188a61168627a208bc1170f76297a08bc3fb14c614a44e88a11012228c428081171fde26dc3b48a610f0229941d08bae87f7298c4e883271421045e53189d114220244518899b0662045c59a86ed0dc638941e386bb14c1045e4178a6313a228444cd833101f214bc37e87690a02184459a86ed0dc6419464d8c991106222c41f87b307f604ec08b806b082e28fc3dd8a5f02be253c4db84a902aa142c228482f8a022334465813b105e26dc84890d702aa026408490e0905f140406f899b14ee15e441749d18a02024451889ff1ed626dc07a8a6313a2266c19e876902be297c7f1857900fe299453b8a4b0df21b8c06f84c11e0639ba4ffc9d1012228c47da89b70a02) (ReplayFast.packedGroup 6 0x355a64bc099092e018464b4d3b8d5e42aa032c51900c9326612e91ea86c71de41b14c9584a234ea62fc02b220926562b88994926300c449840e582060392623c5d51b1d30f63bb8f9e982f0c9c903456b8ad6317a4a3c5dd128d2fb631f9200905f117c4174bcb83f247d22ecc5d91e3d2e9e3b5904092d70f744b54b719796022a56bc037174d08e611991c882f308e40bc40a5814a311a558cd65011527fe800808a833f27fc0cf49958a463d824c0c52f20c925c63bc8e648e971dac3a5496f8ef2489a04bc523012d25ae7be808a929f0cdc5f64199871e06624a3c03107cd1b6639e86d8927f0ed4783493b8afe15f477d49318bba425c0b9492b80b645fa492c5390f19244601f83f909062b5c849427984f24582482c5d71ce9240e121808f233523ee2568a5891db05bc00680210142114a464c7c11187175c8af48bb96e2276242ac27722e113f63ef828c82ab0a343e8818a808304d4020816b21b6163c0aa90290a1603cc6ac857d0b5e0f647a2908909dd11265a986e116b50bc62d69014856b1a3c64c40ff847a068c61e408b81fe022c15a8cc505e213f406a82b502760e9c04588e11192004c01088d5118e02443bb852910aa458c7d3884f01be3e1453b85510162434445b80091f662ac447242f1815e22d215ac2b50b0e237215ac2b509f903fe461808b05a62382045c8e101fe022c45d88ed0a5e11244a388b1026a15e4178893f06863e3c8ec89250ef2250c37e8fb921d923c626b8c1685e322c404584491176251c2bc81350b1e135c17848bb81fe112445888e1117623c47da8e811262142c37e83311c4e25c447d80df21de1da43b590cf130123ee45885c114ee15447c148bf8dc22ca245dc0ff056b476415a488f8ed6258a07fc8b11fde22c4224808b128e0fac07f4449916211247e2808b111e22fa456c6fd01f220fa447ce810a16389c80d8f6b0042006c068888f053e2372447cb35078d215625688c689fb022c45f44499162022c27e893f08923f1445846998a163a0227ec8c302c63fbc45644f98a223e6a271c57106f6138a224c16311d90d6e256856b09f213f42ca88551d050c161588304856b04ec2bc80251c0d022e470808b11920d6c46e82b50af211248ec87850a96167425486988e4b0a9405846998122231432488c6856b0ad41ad8cc48c671b844bb44258dc225ca1adc8dd056a022c012835b084a23943c083a4884b1fc445d43a586921a621adc08b0b0e0f6466782b511921be439a813307b20f7446a80910a5215a43b884d3074a41f44bc84a9118e228c2bf84851eea1b8444742b591620ad404588c90042006c7e2835b084a0a7c0689090884b2ad47da81350b1e0d6426b8c170e62159c2be857f0e4a0f1c1e683210ed21094319893112e20e5464a463391f60e544968633125523ee37c8c95113e12b44b544259276260447d896f12ee1bf419884ad0dc2253a1adc08b026a163c1ac84d70af20bc65068c16856b022c1ac84d7056a16242bc88b1141a109215ac90b0116008400d8fc50e3e389c84882b501ea240c1e342b5811624147d185191f6a0bc43b290e5056a0d4c1e742f18b5e16dc315808b120a47447d18359004a17047da82c7074e0f64009801b0ed2020c17884cf186a3ae44888e631c120d6c722491180122652482cfb5120a0d4c5d8808a920b1c7c713808b0f0e03d4010801b21220f3c481c29b01a11c7e2858e788a6f240c27f444b8dc21c7a224c3d900260f6c00d85370892131c225490386323f4247ec53b14951c9e07c8726884b04d460b408b91ba230c6cc88fd01160fac456815d1161022e3bf802100362094284850b0116109247ed1d911fa23842bc85c106b216f43a090fb05a6240c48891f3120923f62bc85c106b216f43a090fb015e23f26ccc8c311aa058c6838fc51159341e0b088b08897020c2254cf58dc2256265fd1bf220e476a38fc74d1eea1c7a224c3d907b614dc2638448992f09e40684c5f8a3e3a4a175cd7718be0bac1674c5f9aee0b841674b238ae6134c1f0852116462084419846f0e8a1382271c6e71ef510960688158818b0f8429284e3018a044c2124c3587b20f742bf848498471cec2c4857902763d12601c52506f61bea5f2c3430df23f423a4c74908dd03fe29c80ff192d18ce370856d0eee14a43194be383e2449233bd1ff14e119d633a85a50ced2f165e28c3b18c12f261c08c22978b1de43bb8c34978319746014bb784da3bd25d7c8490fb12eb61148cd2974f07b47e94ba588fa3fca5d1c23523912e2e04c8b8b0f5d2e863b58bae96eb1ddc3b68be2960f1dac64a486182ce17ec4304897999206dc6ad4223a1ee088c2dd82c2903706fc6cc471d872a1c0438e8ffa8feb0cac1968a9c8e9f225c45080828e3b1fd438e43078efe0c1a38ec0f905663e4238bc6e50dfa0c9c83145878a721e1441245778afe4782156c27105590ffe2638668872f408c74a412f825e278a17ac5230dc242b215ac2712121066e793915e825f408c4f6407780fe27ba021c9ef17922f0403b819b008501de4f68bc50ed21d3c4f14043978a28344d3840f13da04bc5e28a0d072e1da403b85391fea448c7d68551012227940218fd707c2034c8de8d0680ef279c2c383fd13de14b44f68bc50ed2448c2a5898b0122279407b84d30ade1b8403b90b30e26))) (q (q (ReplayFast.packedGroup 6 0x475e549912310b640948e8c0890c6208cc5c94f058476472c6908f04a1eb386c6c489b7038a20c46794b3b8c9a1d02225c6f90e5a112a59ccb3b1671423e29a887d211e43d28dec39f206146ee6c182cb1c0145de8bb83caa34f094c6db5197939201b45154ae59d422b92440c8a50fe622027dfc78522452fae20a80cb1f7d2f365e6837f17d545f60d68d8897f705d484b49f593ea2fea8b8c63b009a17ec12b9161831a13cc3384bcd86fa0e145e6512594260d8c511510f861a146a572cae506dd2e9601f8ba48a6f15c429b45018bf614023ddc1b10f7511c639a84709af33fbc6bc50c5a3b24312757c3371d5d2b9e24f8ae69b1f172c8cc4329874e0ca2259c02b096515763bb8d8e89ff15c427f454d8a9a1572583c523160d01962878064a20f06f4887467d87b619f21b9c73b06e51e6e014879a988f00ac6234187807e061a417c4bd105d441633f86790d0a022c2e350f784e23e32876c0a70cc914de3bc853685eb15c417a50e98492475a238c39508e143164f490c496db04445b648ad8a5e22b227fc77909fd2f963b58be49f2b09748cb4e6f8f023e52324c4ab0c911bee1f58e6e8a4b149437d401f81c6007a821c5f520850d8e1be8362a1cf0b4c4c350478e1a145438390469e8b12241318e6493eb0df41c289f488bf19ec10c845e891f115c247467d8b5e170433e468d87b60f747a2468b8d1a1a2a872ce171b76097468250d3a2460242217c42f010d123e255848ea1a309d434d474f89aa1d3a2f3c4d50bce3b9a022c045089942fe1df8e0c8cfb19f41ee90bf011542ce7228d7f0366369a596c01503512cae59583e1165918b62f1862c89cb312427250ad8d0a3faa84cca05137a29b43bf830701a6296c05c8d1a968b0f845a250978b52189410144539c6e0eb470d42b5856a436c0458452856b0ad4065851902b1424e38590928e731d8c39c913ca07f40fc7cd50938f1a1d927cecd011f3a36da7facff51a0142363b287630a32477283ed04f207f146481f437382820dca7e1cd5f04750c8e1918aae8327064c55c4bfb94120dfc4f94651835a35fa22fc45f0ca12d9e2af856106d925de5b38bfa92eb25dc4ba80269ecb0b7c17690a09e8b129c0454ef98dc637a2684c0f51a11376e1cd81330e6a376a051c73b0145376e1bc8470814705042c7904f01463a2a387c3110e1d3686188830f1df1332e2d89115199535e64698fc2885710ac4a34d6785860b426afc03d02f92fc60b8816b05a12e4e6798d89039239523b9c9d70ee62e4a4a7c94f17e1338e045858b1e892e4e5c18b810ee22e123b9c77d0ee62e4a387c6cf0e1d2c0e2d68b0299b701342fc90d28b9b173438a8d26999b37241288cfe9037333466d919d1036376c0d68da0903706bc40d4ccd9af2359c0e581b5199a46746af4cdb9eca338c0df8cda9ecb071484c45a18b42168c339449f87b60f7424f808a9dab07bc76a4d4f8ade353a33ec689011619f2767cf651d9e2c541cc8b5ca00709246c942bb85760c7a7b2cecf1661114e05f84529e5744743174ba9952627025cac22b1a692e3e7ac918e96c740942654affa24642540794af386d23cac1b74ab3972a2e3a549c2a1054a2752547caff15e62d8a41ec5a90b6620f2543c5510ebd1fd62b8872d0ede0d0c37c86e120063f42194ca8f150e0ca219fca930fea2ea2194c33f06522aca051c50d01450cce19982890785332e8ed8ccb1ec934f669e907d02c605744dc507d9466057c4d74bd784ee015c24b8b6981420342547cb6915122a1c5474b6997ae2da41988b8297af0cac5438b6e87170e2c1c6838f161d0e2e5eb838b168d1d863b386ad0ec11e6e2e881c91ce91a5631d825704151a4604586950f361a42832c1d904f11e3e121878f1205418e11d80428d1b1cdc39c868d10793e4e2fc8f089bf705b40b7827c96cf1cdc39c8f93107913be6fd8cd086370c6c7e043cf864a2d9a1d2c5e70d86178c2f084ee86370d2407283a506360f3c06d8831024d41060078086a073172c31a8615202b469c3384d2780a217e41248d269bf737ec6d450018a6a36327facd9504c6379a7e5c1bd1bc537ee0e48d5a96cf0acc6fd4af396ce0e84579418b8496062a65ac4392071320e128828e98ef31dc0a88cb495270d0c3fa8a9298df31fc0e18ca098cb31940e181c118dd319663281cf19053eb60dc8f1e9f3f075c8c7418b8bf6062a7c8c1cd05193e1e122917c9f072044439886922a6185a6d9cdb30c2d3c064cc824b036e3c027bec1ef02f93d8635a86609e3f17e48534f078ba206cc2fc86169a070a540b1807498771a9c8554999849626625e2c11f1a050b565e282d5187630ca62fc41f18bd2ef637386e317793bd6351863f0d293bc638d8a369d271114905457b809201c2282c5e12119135e01984d709b602642bd45038a061412259c46b096539962fd917909e619ca731c5f50052072421087978f2e39d25a7c4d5169d35de00d802101992f163b58bc49a9f14847e548778a9e127a170c237046617ca16ac76f1789046643b82e1023234a41728d4e859f0b541678d769a5714b45d042eb802e007406642d585aa0baa170c87702320b741708d2a9c1317ec3dd492b82e6241471e483183ba24aa259cc4708363b2441884b29b3310644984d8f8ada14a47c38ba69acb1b848594d598d66) (ReplayFast.packedGroup 6 0xc8c84a857901660cac21b8fbb011233cc09c815702d237ac10389c08413125410d42078382072c0e78d891c363b5472a416982d21adc90d416982ae08f484a85791f76022467983591cb627041038db104da09bc1338d1b1cbe3734024808f0c6a05a410787d70fb21e641048ec31c3e390c65f8e6107a600ac781879509be035c01e80f31aa108266c48b930bae1af48e286551c9a11ac7214207836206f46c482391ca9055e11e90950af23eec0448cf306b20a641088deb1b9a055c10381c102f23622103cee31dde3b4c87982070412346c00385a50c76063472f82791b61055e6e68deb212a15e47dd808919e60d6472d884d1da61f7449a828e82730c8c84a832b0af202cc21b8fbb011233cc09c81571bd60ca44e04157a12a15e47dd8089055220948ea91230b3a41dc28586bd1c86166c72a8909238e26c209cc323212a0cac2bc80b3086e3eec0448cf3027237ac0ab8329838206dc0e78d891b623954303820d8bca18ba0abc0b306460cac21b90950af23eec0448cf3224643c44eb8f03139a272c32489ce827308dc15290950af23eec0448157046633cc84a8d89038a04e20abc22b0466396c6e682a5212a15e47dd808919e60d646c488c30f7a3b4c106808f1a361674878815701a63dac194443793da1a644029025147e37ac84a808919e610dc0e081b7039e36246d88e550bd63ec221bca3f212a02242bc813b195e32cc7728f29086e39548e389ca947f37ac1088a3e900b1a64108823d06b208dc6e690951cb621343ea87c1204a022467982331b12230c3188b928d3327b484a857902761a646f58805204a02246798caf19663b9479484371caa471c0e789ca900b201434c8deb147f4254812808919e6275449ac1cf1f863952402c6991bd642548128805045a3622402c08919e607044ea4699a12a0abc81291d115250cae19180b306561a622ffc0991a350cae2ff832b00ef269c03b89e48bff15e47dd832b0bfe448c42d88048d330c8c0598699126a0a6c1e649358bfe0cac51f48f59b6218d473247258e7624d234cc3230d321c943edd20307a11c960598323065642543ed89af14da2b245b68a2c8d3302cc191832b0af21c943ed86990fb602cc1918725065620123d2cb370f4a30aa402d12320ee298472147db816617fc19141eb83d207ac5a24725a04a0a8489190771776390a34cc59701a62c3c68d45ff865617fa31bcacf14f517fe8128aa886571a644124323865602cc7b5832288930c644b74335881e1322191ca67065602cc19183cb079a0a9c19a432386560c8c7e28c3317de2b2c19891e086470cac059813b06463e047af86ed1cc21b8c6308c0509c6314a191c32323c10cd67f7835286470cd419140558bfe01540c643c39f5a36c2195c44913710996115836e818b1a1c84640b3818a1c7c05941839dde3b8a0abccf3054a1af41518233232e2e4c54440b3818a3ed405981571446284c535871d1339055e7e280c4818f00cc56040b3818a3ed40628b3d0c6e031459e8157146602cc6f583b31c6d02ce06388f502ae28cc84880b3050e103c7e28a01179a2934509832b1c360f0c40287db030619ac13282a30e4909965098c7b200e274a0c1c28704ca060c56a89d2949b29341518a98949b2abc63d900715151c967b881db1935031e0ab9091018e3f14500899d0e4a0a8c6b748f5899239345268a5709562902392ca1313a606848034157826a055c47a814b079a00ec04c8724968b471c72a4b3d818a299c38fc71f10491936326913c95ab06ac0fa81f303ce076c72a8cf31b1236c42e8915f09ce3c1a0c2c4df1c85031659e80c503092b3e5678ad4967327e403689c2961f26bc4fb80b9145d0ca619483551c352b36627807f18c106160c29023224641dc7218aa914c3298459c4aa9a24641dc7219095168a2b320c2ce7b137104e61ab8e1a818b04e459e8aa90af2409441290f10a6241dc72180c5030a24260698d1b012224241f091dc818b4094412853120ee390c2bc859d21e242548ed8b2b030a390c60780d31a3603146f582a70d7a022471b8e55238e0e645874aa982722cf40c28ecf1c6d12de5c389d682732cf409c84b7060e20942848d2301a6346c484807f213124264fd80b9149112de1838579212a409441290f920ee14242ce8e431a46303c0698d1b018a37ac3578764818b02444d889b5136612dc12880c4896f2c3c1f08b12827304e461c89b88273313409c4449a3ae29a209cc909120e112466785350afa48b40768f81026e04e474f8aa9096d1126224840c968b05744cb4a6194c228da597cb4b168a2d52595cb2b165d2b364d9809107c226c2564cac900fe2b324cbc9a100fe265a8f0c3511c35477603f8a44a3b72d345ab83e1168d475e03f8a4c967b2cf48ed91d6989b313403f8a68989b0c6c6098c4d0fe22fe28edcb3d212a293403f8c5ca3af42545ac50e78dce398273dca4d00fe39ea59ecb3d21ce475c4dc50e7967a475c61cca4d00fe43f2607ca7d14fe0f8453d4b3d94ca2cf25e4d0e713412cf669e8a3fa24628fc8129077167928fe5169123204a41dc721807f147d2d7e1c189ac967b2ce47214b339666303c5e48c3896672cf45af83831665303e1c7839b181d475e891902520ee390c5dd885b23ae02243188deb19e639540e789d49777293c5dd83e1025d)) (q (ReplayFast.packedGroup 6 0x1a144828f8113b200044e4809109c6063a09cc033104e373431c81f303ba04e40408e1b1b62218c43285f91dde1efc1078905133e0004192818e885b39547268e5b0066209c6e68639216e0ca415186c1241a20c42168d1a840f44fc721844b081e081a1e1c033104e37342eb8639030a39541e1840f0872390c21b81731cbe10c63e2884722f50f0e0c28e550066209c6e684d10d5e397c2fa820f241a021c68d805b1e1236c2107c033104e37340ee82a31b6202c478485fe830b1af482c404f809600cc0598deb009e083c0d58be31caa06e40e68db11c36016c56b8e61010648b408f90731aa20614048402f87c600bc6a8432b823a021c219844322d5083e72d8deb0b220cac01984551b9a18e4107840f0786395436585cb088227540eb8db08787393472d913f03e2390c23589cc841f16441958e4d06521b2c10781f113990cae6f5803308aa3734195840f088a113c72a8d1b011e168a195c03308aa37346f58e5b09a21324243832b1a3610c44818e550d861f5434086890f263e7c1e1443183e246a474986a7045a016c72f8c9b11e9013e6f5804b195e32cc6c4804f035606fc0e181ad1c3639546d8805b233a47ec1878d6d2415013e72d8d89009602cc02784311cb63624027840f1c9a112c721913f0d962754040899f079a058c51a444b88d624c2218c40f0bae12a421c84451c8639540b983e50f8a470442388530c2e186c41185f71f4e0b8c7e8404f9cb636240278e4d040e1b2c19442078bae184489f8e4302e611ac3e2893108561e6425785270ad246641948a491cbe1a14528844b14a5013e72d8deb1b1200cc2c884d10992121c02784310d86346c34482071e5e191c6e68ff3199e090c7218b9d17320f845cd42078b2213442648e5b006637ac6c48487009e1b0c33d84930d021a242188cb30476472c09d82071c860fd48178b4f06ce382a103cd1b1caa396c6f58d890bae00c40b987bd1dde3eb46d8918f03c2081a027d13f0d4e390c72f81730c6a1ef442285011b62016c416404b8096180c027468383563b12301ccf31cb608e472a8233007a209c0588dcd0132346c76e8db104aa436421dc87d1c8510b67c98db0809f012c01e8cf3016637ac02781ab039e05f472a404f99e6396c2c8804f08763934365842d089a41cc2998f770bc723ec527443b9cb639542e58deb0876103c2278d1b17ce1e3c6d88dcd013a08b485e8e5f22f613ce4338c82889f396c72a85cb1bd600f404c80b1045a373431c84411b62325c72f86c322f617d412284cd10c6121c8864441847e17e430b884723d110ee6f58e5b087610c688084d0809f37ac6798e5b0bca013c726842d0862346c3c792371b9910c604c803d0b2202c41168dcd0862275452781ef14da386c19b8008886339346f586c70c4e41944e68db1095a08fc4e78689138510b676b82a91c8611ac51d404f9bd600f46798591030e390c015804f081e10c468d857b0f3a3b4c481842c88631644679804f088210c420781871c8600ac01e8c3b1cbe13cc6d881d9089d13ce02687c71331013e027843b9a3600f43c7842d88aa3732027c5e5007a132461d84871cbe18d40278db103b23bfa027c99909e61402025ccf31cb602cc6c4804b1bd6013c01481c111861f0c3d0840f0bae01d40b1900a819b018413980cd1f6a3d0a027ccf31cb63624059804b1bd6070446187bf0fbe1f0c3d08591009e10b472d8d891bd6070446187bf0fbe37ac26884c921d6346c71b824d051d10b60598d891bd6070472d88c30f861e843df87df009e16442168dcd09a21a9c72f8245051d10b66f581c111861efc3ef87bd1dde175c01480b30b2213443538e5f133236c46418d1b1e26078c103d2172015013e6f58e4d0552340a025ce5b1b12175c67980290b2210b4726804f1186012c3de87c30f8a061c01f88450f42211c72a88271b9a081c207917b1cbe34ec2bd8d1a840f18e47268591205e13442648e610d5e121c72f856d0e8617d48bd8e870c2a19bc293825b0e22227a027cd8919e632bc65981ab172606c40e286bd1b62386c26684d11e7a181c8f680650802146c18882f1203a180c1378ee08097390c726859119e6175c0b987c5108e10ec268840f07ca4704427851f195a32c41038e55190a012c027883f0bee185a103cc8500920134103443b8d7a1abc72a8e5f083e45ea216cd8919e632bc65984a90f2a390c01f871903562e4c0d881c5238a178c21d842d1b62386c908860700ca3c64188862b203a11a414c86828e3312a42eb8cf30052230c3e187c50f42211c40285a90bc617b472a8e610842441c30b871900e236c42fa8e1b008e397c56a90a8900b00fc67990611df6103c2998071008e01240268d1b1b623cf41368f770f5d1e566c485d719e6106c2358c47126220440d58b93036207144398db11c3646643038e5f0d5209bc8d583091e8e382a2d1d0cd1cbe1a6414787e10fba0514769820b0b46169430b4699848608fc68d8db103ae09e22cdc5eb046a334a24ac6a1215510de69d88311a3636c40d98d690f7a05ca1acc41907c50cae01b805721d607c40434329a45e293a107ce4d1cb61b2c235820e864717a483042a98842106c72a820fa38a390a103cd1b1e7a36c20b4ccf31b122e4c0d885df1d9a36c20abc1b31ca904e620781f703ba39547838db08167) (q (ReplayFast.packedGroup 6 0x12c72d8e5508ca11f4017847f0b9637ac23280531b6206e42fc80551b9a08b40b381ed1381059e116809480a700dc0b58caf1966016c0eb8c7d04f2182404380830206463c26184b50866110c47e808b0a363a8c71b88870622050c59991cd012900be7218e5b1caa37ac6568cb11cbe00bc6d8824b0372059c2fa863507a6172c8218d8f083a104c43688710f323bbc42285a7028a1f8c0c5818d0ce21bfc3998615051a0e24029908b0b0900be01b8e5b1bd6016c0eb80870106103c2e590431b1e07344388e1b1d92047c0174323809e0bfe5f1809e8313015c04340558c7208fc86391e8809f013c02a80938d96024a027ce5b1bd6012c6c485d708ca06246d881ad04ea397c17f8d1b009e373431c823f0caa21b44388ed30f82466c0018904809f013c8ac42ff849245541478ef722a509d60d685d72332092c43688711dde1f048b980011209062672d8deb1b12175c04f804b08ca181c0f2918f031209e413a8d1b1b9a18e475e8902831301543638093809602bc4f640559cb637ac6c485d7013e012c232847d1c8600c402a8e550386241421587c509ba1e6442391530c2a1b8420640559b1200c472d8deb0bae32b46588611040e36c40d68905126210ac3de87c50a423bbc76987992332397c0c48dcd047608fc4e0919b00aa07e400380931c350626254806b195a32c45eb8d1b049201448538055031217f42138817107e0bfc71b420780b60794749409f840e1fb404f42fd8902012a17dc6090c96125c42a87591eae1a6a107c85922d2441a103c207009e27b43658f0d013d081e72d809f19e637ac025846508fa390c2ea804f1e1a39540e791c71f0634fa04acdeb08a60f244f040938baa1ef43e18eef1da620440c4919b109a0f9c17e82fb012602542b887310a9102ce0ec8d5e813f33cc025809f1bd636240e084650902120c7268e43083624c204fc04b08ca37ac72d8d890bae33cc01481c1120a1f143cc91991cbe1efc3ef8655051e18e411e8dcd015e44ea027c0af009702cc025809f046e013c01980b1041e395404c88271b9a081c19186a31aad0c8e7268d1b1cbe122412e8e8710f21f4c79f420f8d6643b2103c09f009e00cc103409f8fda027a105c4870669027e027820b1c9a00cc10780b10132027c85b89e5095a279c81d89ec841f013c1058e4d1b1237ac0198231014e37341918e5503860f0c201840f041e390c1ec83f90bd224ec21b842d1b6110de0e1823f080910b60b6805b1d2e488c0a544058ba217e4783886310ca3bbc3df818d06bb000473a420f9bd6083c1ae44038ba2070c19490051c8600c420c8fab07ca24c41ae87c5095a09044238a3d2016186c62a8685148d0f0e72a85d11bd6070c7268e5f0d920ca4207917b10c6219476987bf1f0e000c73a43238462373489f8e430646397c34e83c3035644d21e1d13f1c8627540f2835d047e36c2191c033195e32cc1228323086a111c1ae81ab037e06b470d8db123f6047428d435d9f560c963df9180864700cc15481ab035a021c02d8db085533eac3de8eef1da635ac79f8db11a360794906420b9b1237ac019859104163cbc6e683231cbe1a84332420b8b220aa472a81c30952194c1188dcd0646397c35090ab09a2346c20784390486023c7218fab07ca24c43de856923823b4c428820b102a18f42394323855239542e881c30646103c21c917b1c8621943df8faa864709141548e550386132480284871c863a1c4aa8faa85531ac482c404f8fda013a103c2370d6e43b4058404f9b120aa472a85d11726081c7268cf3009e08dc6578cb30646113401f85e91276412432086668647108419486a31cbe17d430b88690f4201d44e582a702c628aa154cd59009d081e02786b71aad013e3f68cf31bd636240e08029195e32cc0278e4d040e395421085d119b636c40b682a9089a0f6401f83f90bd224442be84030802101474b8ee50b8e199c0538f2111ae1b443fe42a99caa37ac6798e4d08420ca451d86c9095a28f43448f8913f23734107c2411c6d081e6f58d89040e177c107914b1c9a083c2ef8caf1966178c842854f0ac23b9a107c40f038200a434e86271cbe27041188dcd048a4334147800722d9081e6f58e4d1b120ca48e282a90d3a390c72f85dd0382457c64289e30f7a001c1188ed31f0e3732027ccf31bd636242c8804f1caa081c207879b0ba2070401487c30f8a1e84423857b22f6346c24a8e5e840f36242e88cf31bd6070426886a11cbe0c8c72191c7030b45ec09cc8650f7e05ca027cd891bd6061c72185dd0b221ac4268840f09520704014865322be0f9449887bd0f8615a48e08eef1da61e84428857b102a346c239849508b2397c7c389991b9a36c41398f88809702cc025804f06ba00cc72d8caf1966362409c81ab030a39540e381b31c3636c408e90b500b6047c0928469061234b20c2c5911b12061472681ab0066209c6e685d70c7244fc721803108d6081c20783e3102221cc32a4207a27e390c2358033104e373431c8329241a1aa468d86551d76397a0c2c1ab006632bc65981851caa071c0d98e1b1b62047485a805b024a021c2348433031f0c4428d41399cb600cc4138dcd0bae16441e18e4d040e3954216840f027227044ea82a505321b044188db10bf2446c7838d1b10c6219402b8ac1112a1ebc77787bf026a) (ReplayFast.packedGroup 6 0x402c1df8e16812b00a404a40d7990638cc1da900a812b3414680808d877e402a039c4c905aa256c851405383c600bc831809d04e601847a1804b8f5e150c25f83c905a900be0178053011a02542cd82350bd633cc8e48e55009606ac0de817b1b62002c8bf404b805e023404a804b0b3633cc2328483047205e47218e5503a6079c0f585cf005634fc6d88e1b10162044409804d0bf201ca04ac053005e02340258d89012a06ac06b8cf3106236c40d991351ca9035e6c4863f0d4601ac0d88b9302d236c43008f3d1d22427204ac08d00a600bc025809519e605146e688311b62362411b81091a362fb472a85f901ae37f43db4109846e1a8c13882ad055607cc1e540959b12023402581091b620254726804d005211942418e430bba106c6dc4145811a014c017826b1f1104266c48053011a18fc01786a3009609bc3048ef50d26117404a915d034a06a40ed8f571c360b9417182cb1cc2354443a8e04812b0bf4046c053005e012c72d808d1caa02546c4803d04661a0c04a8d89046604248948cf2821302546c4823308ca05146d8810902ce3932084c09f1b9a119423e8e4318be09540848d1a82cf441c432880d1a7e10ea084c2710d5e125c87b836b0f5e04247d1414580d609bc30481d3034a3b0c0238e43238e34fc0159150812b027c6e6863908ca025467988311b6206cc4188db10bf2027c6e686390b963c2468d865510da21c477787c1028a241430a8001005a40ac6a883270f66386a04ac5cb08ca456c3cd408d80a600bc025808d1b6218043548e5b08ca08e46c4809f1b9a18e40b381ab21ea06c4679819b1a360144047885f0faa02540bf8e42812b00c404a419b806609c402b920d112a2b0474987af087e40a422e85530909059e11c8d89013e37342eb86010d52059c68d8d690f7a230c0b98cf31c8607dc0bfc43f0c59059e11c8d890d5209c40bf8e1b026233cc0fb8166826300a48af87c30f4204c20bfc1f502cf2ea41574131809a45d204fc26b0c96024a046c053005e1aa4025826f03be02bc1554053805e012c72f8053011a166c679809f1caa04c46d881bd0bea33cc23284831c86471c2e78db31a7d04c60178053011a074c0bc409f805e014c5d1808d80a6012c6c4808d1caa027c6d884810906035c7268e43102210644348f0681af1744232848109063934721803106b1027e72f808d1caa17d46c485d100a600bc025846501ae373424084831c9a390c018841907c6202c408884510d23e5430b8d1b013e2e4a06bc13100a502366c4808d00a6397c017804b08ca1acc7a08db101ae326c24084831c9a390c0b38cf303ee03820b3c5dd006206c4026841b214a45ca098c02f04ce3e22070c2ab0f460a1206bc02f00a61acc04686451f310256764816507a6251c3c884dd01ae03845e28d50811b014c11b802e80a7397c72d8635005e012c23280531caa17d46c7886d10e23b4c4228ec9012a04c467981e9006e059c6d8817f1b9a326c79f86950ce6346c046848723f105fe0f48bad045217bc2f88e611c861ed45c68d5082cf00dc0f48caf19663b4402d8dcd1e7e346c5db826d1582021c8c681030a763d62098c0951cbe012c2328d8f10e23b244368eef1a7e390c0988db110b2098471b4131805e074c1198ec2812b397c02584651b1e21c43e0886d1da63bbc0178d890f3633cc04a8dcd1e7e346c04f8db1036635aa04fc26d03ba015c3d78d1d2419025602584651b1e21c43e08d890f3633cc0a2886d1dde05bc04a8db103663c1c482917902e6103c0168d1b1c8602746a8805707b23de482a40959b121e6c679802f03ba099c7a98093845642e2029c053047200ba029ce5b1cbe00bc025805319e607dc6c485d70c6a11940498dcd012a346c75e8f3e812b175c906840f087e390c8cc8031101e0f8a049cd890bae18d42328caf196608ac04e857f026208f413482671a3636c42fd80931c9a4664244910d10d9024e0fb86bd222d014e6c485d71cbe00bc02580531b9a024c6d88c9b009a06c42fd819b0319024e2eb84651e7a346c79f87d90f324662029c5d7005e08ac0298db10362457c4e087bd03ea3bbc70d82f91c6d014e04e802f0456012c0ef82671382087c8d581c51c360c24837402f80a639340bf8e55012a024c017809f009637ac232848302f2390c0d581d703da173c20c8db102ce17e46e686170d32218c4328eef101a063400083e282ff0bfc04acd891bd605fc72a81c300a63934017804b08ca02520bfcd890096027c01780931bd605fc6d881ad0d3a180423284831c8624c42078c1882ff1a7430085df0c7e05b40f28f1504f23a44348409380a639346f58e5f005e027c025809305fe39540bf8dcd0c76120c0bc8e430356075c20c85cf088236c20bfc093005e027c01b817e8127014c726802f1bd6012c2328d89012639540e180958906366472140939b1237ac72f80931a36025416d8db0812b3624049802f0bbe027c303919d03ca463c140809f00b605b4029849f005e00cc1128143033d024e6f58e5f005e027c0258465012636c40d68483012a390c6e68931081e0aa204ac231138207e404a409380a6127c017809f009632bc65981e5233a181c0b685df006602649068107086a111c315851b0cae1c1c7cb405385fa00ba027c1e51e2500be0178323012500be191804f013e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35ec3aa893f02ce19c20b4c0530146332402b8d830c6a00bc05590630d86012c2228e931ab641440fc85fb049642546b884c9077e121c146867302cf21243f140a3805e014c05181670d8605a41e183e71a2a45546d543e787be0f0c0a283d687bf092c1288cfc87af05cc1eb83df087241dc89184d087bf343c8aa8da487af33446758be719790f0e2fa85fb1b5105a6831816702d233b468a8e4f04a217441b58e15076307844ea436b8bea1c6c1df861510ce0a320b4c0ab013a05bc0b4823d066a05cc1ac835d00b640da1aec10919c90d667158109876a042219ac7bf028a1f7c2fa893f1c5d05a62eb816902e624140168a0304a232f46878cf900b610e41ec922320ed05a631a87bd0f8a2114423816904a2344c2fa917b0c2a103c3b584cb0553121c33741698f7e1f7c5b28145051a17d41df8ceb03c2384a0b3c18702ce05a41548d151c7a0c8e8bc8f2702e50aa612585fb030e05140b991551a1d05a66d28cfd02e609443df87df02d1059e0c3820719ce05cc3df87df127e3392051c02f00a6028c6768167055236ac1258e310eaa24fc3f087dd0f821e4c42291731e920d7217ed0db004d0aa6831809d03d2081c72785d105fa15e40a484d11a96103c21c802d22f6139c495416780a633b402b802f20c61b0c02581871d2636ac71e81f9049605cc70a87bf077e13f2051c02f20c6014c055863505520234051823d03360f7c19185fb028a2414000816722e5028e831808d0bae02ac051857d0af20524268840f066a0d641258b6510b62f4a1accda9030a0c8a19ac187088a3514668892b05cb17ec12581448147418c0b7808d0156027417280a30646092c5b281ff05fa1602191cda519a210e4156cff320a1028e31a906302de0be404e81730f7a1f143df8eef108a1e643ef825508da1d141568c8b19a2160409a80a31e090b9631a80ab030e0b940b987bd0f8a1efc77788450f321f7c12a846d0e8a0ab466884450623015c17fd0350109023604e827303d2018417e85510afa15e4046885b0eea150c3af860b03510bf609a816f0296237408b42f989ae31b2051c0a3079a035a154c02f00a6418c361818700960be4154823d0337066c2fd814502e624147158001127e1f448b941458c6a1ef43df88450fbe05120cdcda50336368a17cc1870c6a159c2be81491a8a24ac3de87bf1dde21143ef8745055a1bb46d742a9830e02ac831809d02de0b940b982a90f8a1e6412a42e599ce36942c0844500ae092c82888b71ef22c12154c63502e611b43de87bf1dde21143ef8745055a322464582a8855b17ec125818b051a3dec33842a98156418c04e8cd10b02111409a90511fde3c12025c6c3013a09cc0308f131e86078c0254053805e014c14ac0af00850a4e2eb915b1185099e1e68a3884ab175c8cc41e984e60f5a029c02f00a607a46b18de51bce378c2eb88c30e8a1f146f4884722f6103c20f8e9f1bbd07a601780530d860f04084c3cd146902367da81a080a7014c084808c8307103c20d91c51c79042602681091bc2358c6f2802911861f0c40887a1188e377c8e2840f00e1042602680cd1cae39246c2802911861f0c40887a1188e01c471f840f238903364cc824b03050236017805320c602346b18de51b2a00a46f088c30f861d1440887a11bd2311c6ef91c51d3a103c69880cd0af63402066cf1303c60b8c6e9408d805e014c36380cd03d2042472b8d8504aa0232084c0530d8e042412ac1e313a9042601780530d8e08a4084808d238a391c68a8e8f0aad023601481090bae230c8e287c3081e1e842bd808c819b00bc02986c720c603346ad8dab0052175c80582398ef229b2066c09d019908d61e682d4812b25dc16a405380a60254017416987820a4a04ac187012a358c6ef8de51bce00a449585d707a618d43e288610d9a3c8c0bf4095812a395c6c1899900523c9c4954095812a361431a85fb1332092c0b3c7cf1dde21243ee81458ce21dbc146405380a62754029816903d2061c0f181670c0e061c01781091a0205fc2f08049030e377c6638c84821300a40a285dd021202360468d0482d3014c01781691ac6356c0f182299ae207ae1df83c9146905a6029802f005205a46ca8dab0bae0f048054169805e418c04e81e304e63d0c2a183c9005e035e75b8a6c80a700bc029816901ae07a66ca8d5b1b5636b467e81d39186067e7798c8281af061c017906302de181c06b823d033e358c6c18d7d19f60a3c01587e10f3e1d142bd8d87081e46da0cfc23d0052067c49587bf0fbe0a3c0e985e102fd074e11e86071bbe32446f28c8f1bce37740b980650eaa1ef43a288451bd219d4243862f0116447c345870e833f067c0a2810902fe17841e48dd31bce37743aa83b112261a2c5c2419f9a1e340468b8d0d033705cc779893e81af035c6b18d8519f605ee12889c281af00bc8318029033617242f0915f02f61efc3ef80d702fd066e8d58607013a150c017862f098e22ea0bfcde50e8a37a20bdcd150e8a34620b4d0631e2605a2029c02f00a605a66ca8d5b1b56025646187bf0fbe0f0414a4053830e00bc0f18053012a059e6b18d7d1b0a35c467d802b190601243f0879f22e9025604a8145805238f47078ddf0bae023204ac1730f861e842ee8029012a01240378109022a374a084c1730f7e1f7c2ee80291906) (ReplayFast.packedGroup 6 0x10c05780050356014c0848d83017a356c89b81b51b0235c489f8d7d030a066c0a24185a27e35f46c180571d26051636381eb1afd02f60178053021236146c1863518fe320400281ab20c6059c6c085f5039a35c40bf8d7f017a33ec12884890ce621143ee83c1052102f602d8033013a02f40414109805e00140d59063038606fc0d68145030a36a46ce8dab227e3694084819b9d26111402e8089212a047c2648b19094d06160179063000a05140df81c3006606ac02d81670d8639446898c6f1946384c0bf8e450912021c7478a5882ff016c019832a82cf016c01780050356081c8ce86c71f8200cc0419095172e1dd20a2c1ad038600cc0d5809d00ae483404180bd1b5236ac89f84451b4a042636381eb1b4d02f67e281e880a700140298d85038233ba029c0050096023430381ab005e418c78980530d8e02f46c18d7f199233ec25988cf1af902f60d58f13038232f46748251091233943aa83b50cea059c148408d811a33240e78d80811b070c0e08cea80a70014025802f0356014c0468d831992073c6c086070e8a3d1c6c3408d80a600bc00281c106b9014e0178053000a012c0d5906302de1b0c303808d1b0633ec1288d7b0eaa0ed414887dd108a19d424387450116361c2f089770c5e131c33b408d805e1b0c0298005009606ac83181c1008632f4128816f19ca1d541da808d002e006c05e8211033a0afc66e82d919e2099c2f08976817b46ac7e08a06811b181c8d081a51aa6099a029c005009600bc0d59063013a09cc0f48b4300c2069408585b31d02089a025c897038206b46684005800a00bc0298cd70086012c3638de1015e37946f386351ac602346808f451b2a02f46f1913f03ca377c2358b88817b37946f385d70bea09d46ef80bd10ca3d548bd8de9081e3a7a05ecde50f7e24140bf802d1d3a34c2046c5d703d6377c89f82ad1bc6103c8bd874510ca37a43df8e9d120a00b4698404b80a6001466b80331bca379c31a8d63011a012c68080bd0d86378c084805b1b2a098c7328405090e103c26541098bae40dc17f8ddf081e061205ec187040e377c1918d94811b175c232847d0caa3b046ef404b80a6001466b8057005e00cc6f28de71ac6175c81b8ddf02e61f14423817f00960c44207844522f6378a025c00500a6335c017803300ae418c81b8ddf07a6358c6f285d71bce18d4361804b088a17846ca905110c241ac3e54005805e0a5404686c7005e014c0028d831992361431a80bd1ab60fe42fd83e6817b27540f08228800b00bc04686c700a6001405e81091cae392468b89d5149e11ac71f913f1ca22f9c6d681e11c2e1c6c5364109805e014c0468005017a04240a28dab1a2a17ec8aa414587be18d40cd8255227e0f0c0a2890500020a3c3f087dd0f2621148b98673091233f212ac63504aa0b946d28f451a1d066e2eb83df1b4e34442fd8051028a05cc4828e39005a44fc17e4109817a00cc02186c7093e418c04e816f00b6009c0848e471a2a09442448a0313aa296410881e11dc23a1471883c9166504260cd913f021209441278d0c821305bc04e849f00660be42eb8335120a0004001810906d6275414781e10fba31c46824109821238ba17cc5d700b6391468885f504a205141b589051c2200b40f08d471ef2020a0cdc19b05f20d641288d1304ea343a1acc33502e60d6217cce451c7234442fa817304a205120cdc1e513a902f601986c7093e418c04e816f05f2015c05e8e571c92066c6d681eb1c7e44fc72882ad081e10f4202823d0b02034463c9085201a144469042ad80660ab20f5c46b149d066e4ea81e103d6385a05ec03320c6127c36380bd033644fc1fc83b11c9e36ac202840f05590fe61258da72436164c53343b18bae18d489f83c300ae02740b78145120a000401682fd14060ec406784870ce621ec42287930fba45cc49f8da28763032c08b8eb91a5e3524207840485fb39146d38d47201e3a7438a8e4a8337066c71e8dab02e6092c192419b84aa0b946d2824b03350b960b9846b05ca369a05ec6c7093e418c90d80bd049e0ec4831809d03d205bc08b8e0d05c6350a05ec27316ca0f5c5e94005811a014c6748ced19de001465e825109120a3c3f087dd0f821e9c4828001000602f2002c053005e02346748ced19de00146688043093e418c04e81e900c205bc05582fc84eb106422540058bae18d40b285fb049609d40a2846b120a339c0008005005a45cc66187c91d3a210436e8cf087af07841e4408d805e0a54046425584aa21b44388eef0f8205cc4828da5000205a6125917281473b0412a408d805e014c0518d8519de00cc0468d1702d21b0c72883f91b5a3eb42fc87c90f7e0f5a1fcc05b206e38fc0b987bf0fbe0fe4201c24d1c650fe67a78e3282d3061c1038e3f1b5a05cc1248324811b00bc02980a319de418c01980431b0a02346d681690622103c22284391ca238fc09c8f0682d3014c0518cef00ae00bc831809d006605bc36184451d264144310862503f241ac84a83d102d216f47bc8d4d0dde232a0b4c16f00e50236025808c814700bc021802f00a6028c6c18cc90c6a05a467d825107f21b0c6c085cb06d635c41d88d5b21d21de469343f984a2081c2228d5b1cca43a424383bf099235c484a81f9011105a60518d830c6a00bc8318169011a356c2fd824b07cf)) (q (ReplayFast.packedGroup 6 0x335a0f5c3cd02ce00ba0f2c1e5035a06e46c041e59ab6070c6d441bb879a059a002c005005e0f3411c419b8b1e3f320c2cc7902b1056e116913a812b31e40ad4005805e025400241459f7a426a04ac3cd0f72059a002c3cd005e001404a8185028a1a1c0f2857919b2066c36590950af23364044819b005e3f5489181bb0af21a14343820c83cb07bc5e8416783d607920a2cfd505f606ac342868706460514195816703aa0a545e885791f76448c04889fd13f627e43248a0486570efc77843238d0a022c343816b171605d44bb42fb8d4e486c1e081e4830b0f340c242f99d92176214ac29519fe08fc67e42958486400a133ccbd04863352106cf8d18c604d470341bb86ae06fc0b38145077e1c6c5c1419b8c0208320c2c02f078205561918a38812b001401783cd0129051e5a786ec812b025484a815506ae02542bc8fbb224642540aa80890cd6066c365808d097e051c36d818516f62dfc5bc8b8306ca2df20a3d0950af20464167814701b60be20aac0950af2418c04e864b02aa1a1c342913b2396118c39d813b0a063fe20aac095052a02540dd81ab0af23eec84a906303361b2c25f826703fe00cc8288085002e0cac25f8267013a118c0cd81ab212a15e42c4835105ee0bec2b2813b22461a5c11e83c11422394c6d785f902a90cae6508c8918ea173465542fb8af242542b182f9a246381a133c64b0c1243420ddc5791f764254574819b8d4e486a04ad063013a192c4ad82d50b1a1a1c342913b23962f44231873b02762d3c0f7809503761bb40cd41ef83ca0a24133419b8d960b5457190630c961a1c89d91cb0d0a07bc04081ff05f641f40f5819a83df0b547ab8350837705bc3128976812b3d5c343816f212e25da029c03718d5001604a8053005e00140dd81ee85cb1d146f48295904a14c437641ef9bca1d147758de8837737940f787db0376035a0f7cde504aa06ee3a28de90bde0a5491e407380e61de43bd8c5c812b025400286c31abe07bc1e840958d861b1c01780050376131425c808b0bca05ac04a41bb800a1b0c029802f037607bc172909506ad0b962f281ef236200bc16a895b05ca17940f7816b0c3e3e84606834e85cb435417c41bb8d8617943638dd305ca131c84a83350c5e02243038cd71b2a06ec19543358d8606ac0f881d919ae0cae6f38d95007a11546db91710ede0c8e3b58a368623099c5c082670eee2e0a172c6c30bca05ac16a895b12ed01962fd916080a700bc002806505ca014c01e80af1d89014e02987db021105f6067817d1df90bfe286855b0ebd0bf6502877714010be67b382d485cb019400286c30bca02bc76c41e9814207a211cc23914690ab608e83d0851b47fc614419b94222c3c68c4185876a42fa032c18500ca001401786c3033600f422a828c852342548128088851b0a3484a8108851b020c560919f02ca280a0cdc1ed07a21b0c0f68109224627443768e531c321c6c1df8c36830b01945f1800480e7298c618406580ca00140178073030a066c675827f837233420cdc1cf036e36a20c2c02f000a01940c2807282fb017c0674073807a11540cd827f02ca01cc5b2817d0d8501ce01e84550336059413f80730d86280a13acbdb0eee2f82039c03d08aa066c0f7816504fe09d43ed807284eb0f445e8422996ea46545ef419b807a115413a86c30452066c4ea422999aa33b46778ceb19a208a412b85cb0c7217d48f488470ef218520cdc19b0fb609d4361810884ab44ac8d7419b807a09d4361825508aa066c146902522463b5c148428d8d861dd414680ed20e60a420cdc03d013202c40ba82750d86095422a819b20e624ec1fb84e9104a1dd41469001052b4224382875e83371b0c0cd91bf05231bb44e88e531b5e39647208dcb0b9618e420f844083371dd43a9828d199e1bb44e8819a851b424c1a8427584aa00f47be42678ef21dec5c8425584aa1b0c10089d484ab0f44039422999aa33bc668823f051a1f843ee8793038b3b4c6b54073807a0714039817c838b0efc66f8e17019a3672039c03d0bca11540b58a350d8e189c3108a3700e61b8c3b581c5033736bc72e91711b9501ce2d586ed224601ca032c065000a066c01741eb8ef21dec53441e5946e1ddc5194185807a06120e2cced0e8a33c20cdc1ab007a3f4c0cd83cd0389066e1da819a838b00f40c286c3146906fe0df8ceb0396384a0dfc1cf039a337a0c2c1ab02f90196002802f00ca061436189d4833738d43a28e30830b357c032c1d903aa01920b3cd051c2a1e3c6dd4165999a09141218d16828b3714727878f1a25019636183d100a70f0451a4005805e0a5402981451bc21b1c03280331bca379c31a8d630bae05946478c91000a06ac0b38d95226e06bc2fd8de31ba644fc5e5811d1bbe44741e9803108d6195443688710b4e3b244a383e30dbe103c78b8de882cf00bc032803320c602740a2849f00a6323c6488d63000a06ac0b7805b02ce020c04380271d2e378c29d8f791c5a03f40e384690612374a0a2c06500a6358c00281ab028a365489b81af1bc6374c7498057033505160298065191e32446b180050356059c0bf8de3038e374a032c05319ae00bc02990631ac600140d88d950392378c0e28dd303563c4c648860700ca34040ac8ddd079a05441db89ae8213299c3bb8a6c817b3de483a4053805e) (ReplayFast.packedGroup 6 0x7ae34f849e83cb0e6c50d41e38e5a1be4224897083bf294c03f89be834f148c370857109c906961d18ba082f3166428b887682cb15e473c850b0b3105164d0815d137904fe25284a30a0e153c2cc410f948a01b44d040c5932e261a039c9d700cf0b4c4d2402f8ba210c43cd4019805e003e00c8067001e09b410680c500e61a8c0a2820d001e01cc35180c500ce0064136806105460b547e081a90b52183435b86a304da0d9423d90450ccd01ce03980c580ce0834007801904da018406286a30d6e0a9c1528bb718f616a42d9860d0cce1bcc06980d1021604fa062c01900ce003c13680c504f231ec7e08254818b0064033800f04da018410682a104aa1cbc0d48fc101320eda007c01900ce01840078279021e03148c583cd00e60984364410f8032019c0078279021e0b9411a410f879a0064033800f04f210dc106800f02f2006403383cd00c205b442191a10b5216dc046868b0ee5003e062801900ce01840b6810f001e1ebc16a895b0d0a3f0441e81a8801f043c0f780c50032019c030816d041a02641e481e3068e03d43ac81a90d9216d42db848115a2003c01380e909e9003e007803b1acd043e039801900ce018406287af041a0f241a381a90c1a1d6423d82cc81c30d7413e40c5803205b410683cd00e60b544ad868b0cba010a033c019018a019c07081dd1062043c0a2c2e505a9043e0338019018a03840ee918d041a166c02d83d304aa08a445d82a5021e20241878082821f016c0ee918b10620ab419a842d038e4392070c01900ce0314087918f0c1246341068fc101c1043e0b3806707ae0062033c0c500ce006408782e5051903860708228821f019c062801902da08343048c87034a006c08786a3046e0aaa087d135051a043c1fb8167011a17ac737410f887a2aca033c06703ca043c00c806703b6077c0d580c5041a09d412a807305423f047458665043e0bec19a90e50e3607aa087c067041a1a8c0844067818a08347c4806702ca0bf2033c0c5041a3e2400c860902121a74350816705fa099c08783d1068e06a40338911089a365c20f8a410eee2912087c1451bc503160878019018a09bc346816d041a08dc14d829d05aa069c884865b23690a6e039810f80320314137868d02da0a7c14d810f00b6069c12a430f86920f2a087c0c505360a5c14f841b041a19940bc848309021134559835906ba110a062c41b047a006410683a5079a05e4188808d087e112c02d8033202e1ca429d807305aa10740628d530d9211a40bf914d021e158c191418f861e063a225cc6f191d0e960b3801902da042414686871fae1a343b291090aa242bc28483a4887f328c64881c3190110f60bc808c886f3f0416a441b841a10f434e86b30836177c00c828d086e10fa21ec41b041a3d3400c441b82ce00640ef843c855b361467d825d1ac107ae2328483083638fc687825d1b8106ee0dd84b1095a30920a2cd1304863712070cf8902c9006610680e103d604243438685055a006432e865b171500660f580e102121a1434382ad041a1a8400c8ab10cfe18fc0a242ad83d603840848687041a1a8c7c4844a84fb3914674841f1c7107ae12a820d05aa07ac070423f847e091c6df41eb8d460f32070c20d01c207ac745822483d707ac12a42398afe29da0f5c23501c2083432281ea83df1fb410640e1841a1fb407041bb984e12ac61640e1837603840f7823904e90886008802301e50386070829b00e607be07081e5854e059a070c3f701c2012c019822102ce0834156827d03ca012c8c98bc31e96445c227860503de135c63a8c8f1952129464a444f9e9618c4223911c81c30884106823701c23e642d9897e81c3038412940bd815202f2110c1670442012c13e8033055a0a342278fa31129113e110827d08970a5417e4221841a059c35986b7053e0a9412990b30472164c48f82290066127c4bb87650cb6142428a91b51b16021a0f7cde10ca2369a0f2c1e51b2a44dc6f1404b83de012c6ca421f843e0882221cc450eee310a21fc28105c9074663d8c8702cb05947ce41bf837e378c6e981d119ad10b602d842d202d02360468d6319ae07246f1443d83c60f42133c26719ad07660ec8445006e1ca221dc251197910de789868d02da25da216c3492319098e131863500c9109e461804d1925107616a868717a1106e20f8fff1a7d104e46184e7220d103601491a311850fe65e5811d22390a5614a8d9a85ff1c6c17f43f793a61ddc4eb41ef809607bc6b143e79d921ed21f1c1b119e50f7e26f8d4c843f182c596821e87a720c47e0918c878300547ab8696876f3f8c7da8758841b0834084802e876b066c79d41af835e38946ce41af835e06c44668d70835f33240d78cde876301845b4436b967226321b2c0610f5d0d761ae8e3b0842339a1aec419083633aa1acce451afe072467442cb85960b8c69c43359ca2371412e8d1284a7094c277432b9d161ce2110c75f1a8208820d3cfc1107a069a129c253036606f46644323829637c454342ff8ba207248d6879a85f73354677825d1979094e6c08ceb036236a211cc2fb047236b41298dc885f736fc71982571b450b9617f858d1f821d94284901c84c3483425e91d284b71bb42f9423984c2096c6c9420d800a00bc0b382a5008507ae049829f05a900160f58005005e0b946f241ef8362))) (q (q (ReplayFast.packedGroup 6 0x118c57988d3045a3de41d0836d0ab61cf480e885d1e6218c2034cfbd209d003622a817d001a0a5c0498349015e0adc1e6876900d226e2049c4a3001b05f44dc809304323d5c0be800d0afe0d2412a82b795d60bc40d1421981260d24006857f02fa1da40d182b71371068e5758a8100fe2b62049c17d001a3f6415882190346024c1e641a386421da44dc857f0afa068c56683a3092a30145838bfc843300342bf817d083608641e6441b8ed21e0462e89b900fe312a118c8bb083500360be89b908e60444118800d02fa0adc12a44798a5e2e8212ac0af079a0a9412a8068856f05f43b48229815e01a60888c38801b234c09d83050b1a1cec84f870b025a0034671830b056e0c2470380af14ee15343ff8b4f0936488c3928089093201a20d1cbdd0452266a0d0c1a3034216d478e4217842e2174646811d1122020a239c17d04620d245408aeb08fe0bc63b4876b1eae2bb2118c17d02760c140578a77014e2a9c11580ab046208b41e683530ed20bc420dc4b715f50bc606a86ed0246047c17891ab042e31942a242f181aa039c091811f023604ec55388d318d2217417887870e561ae4352802707422d9c8f3921314d226e45098a6b163a07ba1d0c12302363fa473b86d70daa3d4405242f1a13e1e041788e7682fb0e84108836106d234d439e817d1f6a11ca067c21104f6026469a8555004e033c23c85af1dce08ea0bec17d07420a5c1088369095e0c241a4830d056e0c2c91d8321052e084413d8d35027602bc04c866b1b9e15541e68e070ed21e1c067868902be342c20d852b096643f220dcb6108362d445a6835b1dd905f61d08211052e12bc1b4830924760c341a48321052e084413d80990cd60d842ad8dcf0aaa0f343c3868902fa147487e89a309671b8c59444af8742128e1088d3506d20d8439e84739cee29da067c2111c4209ec34480ce87430e8422acfb51fde128a1d0c473074212bc2598455069243f4057856d0a56234c19089bf135222c44d9872d0df21b8c00f87571dda0244335866d095212c426a89b51362162c2008e8f210a0fb4299809916ce041c88744b3895e0e8462889ba895f057c239c3a10692261c1d08349064212bc4d189a108e62632257c3a1069231444cf44a3860a0d4a1d0c093074112163bb84ae812704ec2428093154d12165ca8a76843304ec39d836f0127086404943a189461d4c182832106a6035405783a1151e12cc2428b6e89671db481888a51046275c29487f687430c841d08a17090b1db429486e32142220c7c2903313e60e8c4d543a18eda0c841d08a05090a26f21d0c7010eda15b40488a31160e265424b872307420e7c2358b10895f002456d44a3860a0c841a980d5094627641e6878113a9128e2518a19051a26fc5388a070122200c785809689470f343b48781142a024453686fd1fa2220c3f78a03100626ea24bc6f90e5a1dac37092211fa1125607d83a11f523f22249c52903dd121607d88811f9111ce29481a4842f4634633400d80420054006801d042d0c1618280f51dd203d41828531069a389c46982a1068e480c09d84170df641340578785154e0844536859108e6120e4d5807f141d11ce190846f0b22031429781ef13520e7c5d0446f8b22077a182d0df060a03d4229c57d1d022ddc6bc4305869a43f41a3834d054211bc1908473060a03d41a3834d08de121423989ab0a521fdc4458857209a02bc05388af116226cc2299163244626c44da853300fa432a239c49300fe120c239449382be263c29481ef23651216237878721b90c165408b5d164a440c297872d17421b8c07c87f70eae0e7c441866b162a1fbc710821103020c141b444838a5e29ac0f780af17f111be23789bb069a43f439d8361069a0d1c1909229090603dc297807f213e0ac40578bd917f20e7637e87f7073a3f1a241c34d08ff01fc239c0af15b111be1508ab488c735dc5b8445f85860b3a10bc8d3042d116600b9040865f0cbc7e844558eee44b2229c4b12289113e4e389c5182e275a111c22315e510a664391ab0d85074643581d0853713e414d8bc681c70cf407142758ade10a20f2c27503c905fe0f0817e880b06cc202444d807240da16ec5f52071069e3b581a685970b74165444b8b9645ea224c73f08bd0ec613983b086cb09b41b2405383ae014a221c5c50cf903fe0d580fe887f06f466d443d86ea3dfa21bc1b11c1102fe065808b017d087639f821c801f003c6f544318ed2003a216c4b1145510763448bea88372d1c2578b5087ef05844dd431b8f020c6a1ebc68f01963b821e8c04300ed0f263bc807e82a70e740a943b788ae0ff4255883f104211ba1acc57306b10e960ae89b286b30f8429086e71892138219ac57303c50c8e22b84ab16450c6625f921a862314b40f1430f8ef2051217ec76f0ef22bc217dc6e10ae23f4418c87ea83332c9c0cc42e780660ad2071c52f0ae2038a11bc237149d01664508adf00b20212071c0e320ae1ec400f421f843e2b7216ac4e30121016602c805d1d510aae1558992859b16443fd42ad8a72420a155c33d146d0a9e29c906c853b31e473c419983322cfc5f9427d947207960f289ae8333066413e429ba2b2406a13ec2e7163509d61c78b5e84cf05744df423794da01fc4dd4235931e05744d5421f82ba2d2a106c15d137507be1d083271741) (ReplayFast.packedGroup 6 0x3fa084c28d0127099404980590156114c05382910b1e13540068fa321220f1c28585170a3208cc71383b5222a08c2049c09300b3003402c409384f6284c04981930211024e13d89b904ea09ec0d180f90a5e0cc4049807f213e373c15880af073a2f620d1c0af034509ee13d815f001a25ec4dd427b84ea09ea148c00d15190a3613a90fc84f70e9c057819309090996006826484eb0034057827504cb033c13286ed046608c213ad22d10723e0488a9111029d099600680cf054a2ec409d873b04c908c61678f39023108a603e8a72842f3a840a1802706da0af4572411386763162087c12d04f23f9a07ac8f914d9033e00683c680b345dc1e34041a2160612004c009149d003602c82a5021e00340678217026a2ad42c780f50afa23c40a58fb50602044c1a682290642045c020911504620de46ff8d7b05b238d2118c94b08f22532114c1350afa052c7da811711d223ac4778c1711ed085e08780cf01ea15f409a8059054a2ad42c7800d11e2052c7da83cd022e01040b7823b0d3e37ec10b892312720e6448e421784f622f2067c0cf021d044e3c29202821f01641528229021e044c1a4834700b2064c10b80af0461085e2c89164822701640068321051a03d41a6811304ea0a447df8b5b16ba2cc4592876b042d0a462c882fb226509d63c090f904e9044e089828d01ea0d3402c800d05223efc0494291864244c40af82b682270a3407a90f900b21e042be834d001a0c04049913306f210c40898932851b043c02c800d06a6161c1468afd15f62bd460b8af6851b113c5b58ad3172109d64d6898713560de415987e508623814048857d0601064e1528ab4821f064c02c82a5001a02bc0878ab505221dac4de8769051a29442bc91d5114e448c52d827514890a464df8769051a294c2bc91d5114e448c52e8a4704eb0c8c048410f84ea0c841858349156a06ac062839114d2229c3c2829106f2043c67943918a5e077c37c8ba10a7e0e6c2b989b2861709d40d583530b0e024e0498a6884eb16441c8832104ea0d2455a82fb856e164487e815f157e26fa15bc9a1157e268a13ac32104ea285c4de8ab51bb629c20a7c0ed07da053a13ac5290ada2ad487f853e8327064c02c82a5001a02bc55a8275144e1dac5144275a25e09d4114c7850799064e02c800d045215e48ea88a70b0e1e142a58abb156e064c561912315720ff43098423157908a602c8229001a288c3bb8a26845300341148349226508a6152800d015e09d41148a0884eb307c598807f182508a655a8a27135a124c514411385660de4702405980b2044c7e28a9300b23ed459a857d015604d40a580a70a9a02bc2c78e790082142c28b85191c4e179c604819a822706ac02c80cf9f6a3f141a9405994da044c02c8347056e033c3b4912313a215e43b4859d09524094891809113aa02bc13a40cf856e14bc0898059068e0d240068321019e43e45128229134a27641cd8ba0845326ec2c8807f05f60de411442fb8c26293c2608a42845314bc2c88ffd03be13040448631148e01b467540cf801a0adc51280cf0121044e00682b704520e44089422985f62d6411482fb82be26ea15bc0590692267a067c731056d016602c8a1700b20bec067800d06160e7c00690f922461da451383a10e3a2d821d0c57d001a0c04381439fa2461da487c8ac31506376c578430b80b2033c87e41138eee307202cca1505f615f4067800d06160e7c1d0830101f2448c3b490f90a621bf419089810dc622143f38f75135a0acc1bc8aad1ee63f8470180df022615cc8348cdd00b22d321d0d0f9001a14bc3f881ef14510e7e17d91230ed243e4067800d06420e7c53c821715090e7e17d91230ed243e42c880cf001a01fc3f88ab9158a13040f7852d156d0c2e185800d01250c2e067800d06421bf441a913285f7033c59a4275949e290c309806d04e9033e067922d199e3e040769115222217b405780ab20c2053e8338e96819f003419080cf0b2215e41f590950ed20c04376814f05f60c2c50b43019e720c0217dc2fb0dc60de471a8d9113550bee37e83790fe2085c17d8b56829f289c50489ad00fe024429181ef015e3052067c0cf029d0c2e15986ed06f21c0c52f8e02829f003460e830b180a449c5ad8c5306f204cc1c985710dce10c40a7430b86160e461bc843086170c8450a86fd06f21fc417d8b52819f0c2c0678a6c861b207c048430b801a2892182c78700310bc688a8bf0856f0de429242978862395213dc3950722281a12ac37921cd085e1ca8aad09f62e82067cc171429024e5118d5513710036049821106d234d414b88d3001a0c1409d814b015e0d8406d80ab0ab62a9c7da834906160c3418480cf1c0e09ec0318ea88283148c45f4093801a0c1419080931ed63fbc0a08a0d11a61444740850b0a1e105c862857904aa052c41285af0b6e004c45b80410f0a18ac10b891712322454583839f1429024e0068305015e095404985790c8627644d2859113ae1dac03f89cc84ab15e409d80ab02960f14115836901b62bfa049c00d0af2190c0578093079a1da43c2825514da164419089bb0a5e069603f81a513f509562378a70843301fc550417d8df21dac8774093801a02bc2c8809306920f343b480c4812700342bc8643014e04ec0a580af0b120c141a992050b0e14e4073811b023e)) (q (ReplayFast.packedGroup 6 0x30bc2548595109e3e1407d80250dc602c44ad88d50ada14a424f84a90b2a214c41188511eea2ffc620812f0ad6250c096892c825f25040968928804b2354058895b00260094010801b12ea18cc2b5896881f70e3481940f591ba2384058808b0cd6068c34286e3018302bc46a80b112b617042d786e901160f6473580c11cda157425e91c281830f64058895b0b8216bc3748e6b047a23542b6846b1ce63e240608dd104821d2c47240af815e007a060c0b112b617042d786e901ea03046fc40f58f161ad455840b18162237205bc425130502c60048013004202c404584b90afe127c61a80b70d3e0f32072c0092321038e07183bb077a3852071cde50772375a060c6b70d46127a05fccc5116102de04583d907b63a24351847a812f004c01285c5017e41c2036c3bb1bb1010e1168368803f007c4f880431f6a025c03689dd13be305c4f740978536010e00f806d0086269c0b089e113e227bc294809713be427c15880b713ba0c9c07d89ed073a44e44ed40b7803e01b44d389f102c2278404b89df02761cec1b780f501ca3afc096409780da269c4f7801f13e205844f080f5182e277418d89ec80ef04d420a808b1f5d007e036801f02be01dc048857d0086269c45a81351f1e35e405b89dc803f262c03b80910182278487189dd0182278403b809101aa438c04b91b901f6277c099804313be3fec45287f30e0201dc04880ed245a15f48479121056611c400f8302818301b40b181611316025e4d3807713d2024203bc077012e0304584407781c63dac03b89e109c62772071c9ef01c601dc4f091e311463dd427f40e39766030603b89e100da02a628f856903c5025e03b89e102c201b203bc09700ee01b402180a90692040c864853b0256270406f89ef0df20cec83d40a9815201b40af80c10df202a4036856909ba010c0718a95025e3ecc4ed8d0913820ce424b817d132a3bb423580df04722a5a097c72d0dca147c2b488a3114a18747ba88231cd23d943a640e38df2147c39a8133073625e445188a50ff218744118e691fa23d9485d40c181c602a60ef80778152213c7c289dd00863f2403b80a910a6208c4278f8513ba1c0426e8043237a2c0468489c1065e2c2203bc0771fde02a44278f8513ba010c8de80c115222a6c14f812f153903064ee80a910a6208c0368e9913dd025e04b89e2815301dc03681a502be030405680a9116622d47d289a6818301b402181a502be01dc09d851f134e279486b909122c627b44f3841d0182088a0d2c07713163fbc0d289a680ef27744ef804300ed077e7da89a6825f1be44298823078e0c847e84097812e262c036804313de1be400640f5a03201b2071d11300d9025e4f689ef01c6279c021806d0ad2451c42988230df2025c24689dd025e276a071c0e301ea276c09781a593ba27bc036851f03dd04be14f8b9681eb038c11e83a301ea2774081834913de038c0a6806d0086119c4f284b9025e037c390412f88ba04ac0938507112a128207ac0e309ba01b402189ef061a119c38b89df0aee2792071c043134e04d47c78fef13ba277c03bcffb114a208c04b89ee80db01b44f58579008622cc45a80f500ed01b64f5806d13c2152c4f640cf86f6386a036c06d13dd02de38e89de80db01b40718343025e02dc5da815d027627ac067806d0af2010c5858f6b0296224c5d540b7825e038c4f580cf00da15e40ae84ff1616226c09a883b016e052a097c0e3068627ac06787f507562c1a071c9eb019e15c429181e301c604ec1d3806d13d62a7c29c8e951f160b4c1f780eb1616417483840e393d6033c37083a700da010c09780e30a723a541f781a514a62ed46b2900917fd06960678571029f148c0f140e380da27ac54f8a9507060ddc0a7406d93d601b44f080e307d63cda071c3eb0af20a6c09a901102960cfc06f89ef0086033c05a8c1b1eda2e7c44c84fe80db27ac1f5857921f21e0c3218091025e010c5de86ed04aa2a545d980e3067a01b475a92031381068e799878a829f3154067c091019e15d445988b501eb04d41fd40cf812214c406783ef13d9033e2c883d080f70de41e740418652299a00fc2cb05be0b24692400d8ad2007a004c00d001248e423a80f5001a010400484751f6a01ec4dd40938a5e024a03dc009019e2a4c057807b001a11d40208a8d1f6a48e42c8814f14da14bc1a281a480f700242bc80a70082003454684750b123ed406782a1015e267c758914f020614e41f59205055a28c437680e708c6160488b8cb518ee0c5c5c78f79063a0b1403d805d0e1a1c1c09d84cb10fe0b842e3419382760dba02cc0ab1a6d002602c8009032629b2004c009001a077a004c059015e00341d38fdd0011024e19e8ba0808300340498475142a068c0498a0d001a11d407a8093001a11d40d1826514da15e409a814b01be02ac05780a7001a11d437e833121de08dc04891d90cd2332c0748041099508de50680af001a11d411b852f06621bf413a871d144909d65298e7f1451099604981a3001a11d47e2899e846f15e48f7808b11a6105a0efc7690795068e006809308ea164491c80af01ea08da0a7c1df14e104266ed8a2281ff053c7c0409384ca024c084845300b215f409a814b1e7202ac05382910b1e13540068fa321220f1c28585170a322a4c71383b50b72252c49089370566) (ReplayFast.packedGroup 6 0x4fe51b84971471006e25f8689003604fa065c1eb1e4903264c4815d1349006e00d80cb061a09a413980e5097e48141a881fb03fa189c05590508037032c10a82690d1212fc0b7817904761c1c064827302de12fc3448269042a032c0bc823b015602840b7801b020e0aea0bcc40702f108ee11d810b0c4a1b120bcc6210c1d032e108826904e60324344816f01960c0c18b84bf053609d4072835717ee05e418e4303897e1b140b780ab0af2408c09985991606052c61f8302862f12fc90242258a9e43c2065c0e504220c1c0658199061a09a413980c90d1212fc18b82250d890c5e072834f097e089418b8319081e481480b894f1b3e35cc67080b71c390c66072834f16061bac118431781ca0d3c2f08230861b1a244ab8fd4861702640308026860714247db42fb85560cdc4d042f18f822412091c5e11e55046e08d81231eb1068618481a085c314d43764035806a020a16fc70b063d0b662168a328597050c7cd42c981da40020c2c0f109aa07ac0c2806303350b162b686f91ec60ebc80942bd8db648b452f41bd8b9617e40de8616856f173c20f843e817b0884361404386f602f200fc043003d016602c801e842f085c00f42b397f6007a156c449003d0a967e1801e847708ec00f42a39fbe007a150cec7003d08b6116801e846708cc00f40ab8156007a115c22b003d085610a801e8427084c00f429f8cb2007a14ec2a3003d0a6614c801e82eb05d400f429b8cba007a108c211003d035e07280d701ca299c3c48a3514de29b474a86f9133e0d0c5368a6522462fa41f48090852310c46e640bd8ae21b9c1c7872d106d02b605680bc851b09741b541c59dde071213dc4311cb503fe0a48aee8013002407f40598012016210bc009042d030e00480c284ef00248854069801201a205ec0090179066e004819a830b00240c240958012025213ac009208d09960048c06847700245e042398012105a11bc00918f104f6004813c8447002465b41178012045a110c009243d07ae0049222820f002408341df801220020d2c009204d068e0048f78828700247de413380123a5a097c0091d41042e00485c6804f002401340fb86ba33a202fc0090a26143c02f8143103a009a07ac009053902fe1c587a4816f00a40d884268023039400888c0816315b429481e2802302fc45e801101620bc405b80ed01be1cc47f68090817f039400880b1014e04ec2c885c302d616c40b880b71f021bc43c58e0a816f00440b188aa81631dec008c16f02e2004401180b1017e241c1b980b7128a24bc1b1897c817f0b4c4be40b78e1605b40b8810b063d02c600883eb004603940b58171222a0b3c1a883eb0162057405f40b1a02222ba053c73b06e1004607280111181008e07288c08023029c46880b111c60044072802301ea239c90280b7212903d6049890c80472344053802302ba03d484a88aa81eb1afc07a402382ba008a07ad205017f0b4c47b402391a2039474a88aa8023008c0088be915fe02fc33486bf018303943c440bf804600445f48aff026a15e40728e07240a02de35f8788816303940b7817106d202c44b0894d087a0e0449c8fb5121d02c60b7817106d20394058893d072a0e6c4938fb5120102c60b7817106d20e3c1c4838311fe3ed449140a791a205bc0b580970af2170c2d880a70a7214c4378822117e1029e2df85b10b323fe42408f60812f08ec00f408b814e007a012c361003d00866e7801e803700240b790c0802710c471b4009802600248ec88d48027004c00483d9199e164405f40138012389c285857d0b7a17042298fa30e8243ea004c009012e004c3bc89828027477c045802500424254009801b0af2165c04285af0b6e025c31485c10dd20f647388cf71cd6107c46240978116009425f921b004300940458021012e12fc0f540978042025c2d785bd239d0086012808b13fe02c405b8ae1097600840b2896a816f02c401289ff0b5e022c7338967004a27fc0588009074e1e244b68c23001225241bb85c10b5e1ba41ec8973016e421a058c02513fe00242e085af0dd2022c1ec84bf093e1ab43528e670162477c04888c5118e0f841dd8df48163022c01284bf093e1a948ef85af004a27fc0458e670b821ba41ec8e4b1ca6390420c896508d6396204bd191004a16f42d789ff0182198a004c0970162009400485bd0b5e198c4ff91908163025c01287850161025e04b8cf512bd02c601283190115025e012809711ba02c4060c9ff0cbe007a058c0e512a5025e012808b012e02c418380c101cb002400f40c1911e257a058c95d001211948c840218b5e16f4330802501160f6400983dd00423d7425d8e8d1cce127c138827707aa07c4590409788ca025c072895c812f00940458307097e127c335809701621e144af895912c625445d38f691ac902c604b808b004a12fc23285c10b5e1ba41ec85bd1cd639b42358e730cce002452a4097a046009604583dd0162256c46a80af004a257c4ac89530dc215ac4a88097020a21bc61788b70f1619ac060409781622574012c025116e03d401288b7015e23542b680b112b617042d786e901160f642de86610f1a260c4b980b712da14a41698e6b1ce611ac2ca890b10a60f5c04b8823130a2f9447940f591aa110c6834025815e231c46e88d511c214a42b680b112b6022c1ee80f5093e)))) (q (q (q (ReplayFast.packedGroup 6 0x107c05f407f80f608641f581e480f73a540578397241e0bcc1f586ed00be37cc71a83bb01b1017e74a80af072e483c10c90950ed20fac2c88a1114be010c52986e700fe316a006ca0b01b2230400683eb0af20d4403b80e917d200ec02f8a1b060201ea074c0d907d601dc07c8a370a5e1bf44d787f114363d6c51a8a2b060e02bc7f28a2f161e28b44fb83fd02a6123a006c0f11a7a059c07880771466282c4608a370dfa03a400681df012103c651b8a331416036475786fd182e3bb450d813b1ebe03c2082cfb91cd103660aa81050b22036405787fa820b03640824113815e0022082cd3d015e044a078ca3501d203c206ccfc501b103c6519814b0a9e15fc51684ad05b228bc83381051e2240ea06cc8c101b204d407880910afa045c0a540f181e2036606c8a3481e301dc51b815501e2006c51a40f182aa28e451980e91f6a104450580f11459044e0898591145a28e451b86f902aa230400480910ade03a4370856b145614ec7e289af02ca282c081812b06420ab409f846b1329059629181ee822728cc0b282ea801348b466780091d3d035606a8d3c81b3055400d8d3c80bf017c06c8e8081e31c0419886e102fa265423582ac81d3059c4608113012215f407880e901da0aac3718d3d04fa286c7b5835100be1e2c0c28e2880bf1cec740805f212109f6371827d1465044e06f81670dc202d430e8885022601dc69e8e7d1f6a282a089c0df016a3db444c861d110a28cc7d38a3502ce14a461e87171436282c0578a2d095a0b6451790c9013627240898a3884fb0de460b90131416089451c4185918213ac69e90cf1ed641a404581848107467c0414045806e01120fecd1508d6343a061c0c315cd07960f2918504f9006e10c80af0b2201dc175801b03fa26fa179d2050d7e4252175c1550ff50b1e16382d085d30d3c15dc21f08bd08c62d5834f04610ade2058dec8567058c05842b1886235fc35f8d88855b1be42b487710e450a7e0c9864b0c7e025a14dc37b161d09d61d98de883fb07f4529425582ba01de072899313421de413a89a304aa22ac5e49011131e01dc73c832d0dfa024428c85710dc22ee429b80df13222fa4904425584aa268c13ac0e5132602c44ce8043133d095612a80e51325095612a898d074e0dec17d9011131e0d44134c3851c1909560728bc9132508968088d3c8163089405889a0815302a404842259f8a089211dc057004d08de3768254844b058405889bc843f046406d82ce83f7158c7c086ec83c73a0447682368193206438980c8834f469c6ee414182da0502089c76b0225066614e82b28327450404b402b80560ada0bec571092d05e60b6830a82e30a7c156414f82e21b4c08540c98b060eda062c1b9088101b60fc83f880b30f8441088330e92353a00dc01b21a6006c02c815d003602bc02c871f136626f437c8eca80b31c7c84a80af0b220312021c01b0e3e42540a2876f003615e47dd871f212a02bc2c886f9018a0d0c0ae89b3136247dc869401b829e006c0368219027615e40218769015e16441bd8059071e01fc0a5803b0436034c05c8d0c80b3408c1bd80430ae6053c00d80af014a05bc1d3875300da086409d85790b12064c26a8531241e2d3c39e80c91b1a03c410d88271baa0d446d08059063e1bd40be86db1ec60e340bc8b1682fb0dec10c814502fa0ecc77c419386f615cc052813b0af21d4c2c48a5f0dda32ac2b28e350e7a03241c68fd520ee361c1688e4105d200ec5978c5704362c4a0a7c06d043204ec0218769015e16440cc807f0df2053c8118f8b241e037c19b8ea5168215cc188414f8332010c0c9856f029d064e0cc85910ed2010c03f806d04320cdc396857306f61b8c4b781e311321474297819306d21fa453f873d056236f41794199843205140cc838f00da04ec0218769015e408c7c5920f01be02442b981a68333010c10c8225081e1da4057837b06b22d54907814482f31d4c2c881fb02f102e652d89bd01722812036c21900da0e9c0f2817d808647c40a2406d80861d4c1d380af240a408c35c84bf0d6a1afc907821900da05f40cc86ed041328c41bd8e3482fb0d2c6ea406da42a483c83b83a700da0d3c6ea406d8a7228c4376806d0dda16241bd8e531cb237a47208cab08da0ecc6d08daf03723f3c4eb406d80da3862021c0af04121da410f920520461afc10c86ed20ee024402180df1a65010e0be80431695087e10c80af041202443b4821f14fa1cb4601421f815e0824048838f043e0cdc583420987fe02bc3b48219241e08ec2ba866904d209d435586bf071246946ea8b1f0276082491d423b8ea608ec1c68275843e09a40498a7c84d3087c19b8591071e05746958636847716440bc815d162108968118a44834f1cb41bd908082fb1c840d383a902f908665f48011022d05965f488c1022d0506631830a81930d9c59d40a19d1e1164573401b8282059400d84bf240a15e4050856105d619a470340a1845612fc00d8141014215e40578165112a3f540f490b121e212fc35281ff10ba481406441418282141c25f902c828312fc250854f028216620fdc52f02ba0cd45884141897e12940fd87690a7214c43358ea702ca0c1c0a041fd96da29c20a0c591028a03140ae8343028107ee25f8225094105e653a8aa505fa08620a0c091028226fa0b2c4bf02c9) (ReplayFast.packedGroup 6 0x393a018c1ab006e2b0407e8057010e14ec6528ca7039a06e470a8dab08d2436c0c7840122cd00b66af802b9b0600ac018802d007233b402b81ab194a329c7498e4f0366071c0b48daa807307240e081b101b500b60158039005a36ac01f80ab02f100fe86d8106805b00b401c802b00be379471883b31e0233b40a990db112900e601680971bca017c015823d04e608446d58e3107663c04676815321b637941d980e5051626bc50d87e107261e4c0c5402d809e00b467680310056360c072804104561ef43e28dc7108e07146d5816d00c23cf41b281071c9e17442fa803903b60a7470a82ff1cb600fc30c90e11c2a039467684bb054e045419b8ac6807f0264207841f1c7a11f401f83f50196134201cc2af1d5600e2027cd83005a33b4018802b047a09b46d59187027e1f22016c02b005a01aa01cc4bf04f500b66c1802b0f66352c01680310072103c2228e4f0ba217d43cb403983e64832018c02b1b06391c0188ced00ae01bc02780ad0f6607cc0988d4b1c9e00b42e885f51fe21f144238617081e106404380391c7902b6335802b006233b4037804f1bca04f436289d503d600ac0188ced00de19ac0278de5012e04f436289d51b06393c02f803300ae092c0569051081e1012056c0331b06047c1a58d4b01f20b5c5018e591c0202b410d9120827b07e4072813983ca2722027cd830272379404b81c3035a393c0278daa827306ac6c187b30262393c0d98dab02da09b463d8309027904c63d98d4b194a329c5e5803300da084c72d86bb1e8e03e472c40db9bca393c79e8daa80df00ac0188ced00d738546c191bb05c600446a580db02a500c60158d8300d600c46f281391e7a01bc6d58e15035e04c42e485dd0bb638f472c91bb05c61b4c6a588751cee13b486141399c8e393c2e88e6280df00c46f2802b1b063cf46d5806f0456371a037c1b101ca00a403781111ab901be12b91870f9a1e84026806e80630a1c04b8d83038200ac06682870cd609cc018824f1c6100c67238a0313861b1431380af030627e2015cd831a2a00ac6f28251006233b40e081391c8e122464187e10fba1f0442285a122bd04fe3df804082733454015803119da360c6f281c104a201043df87df051607946f240418f3605cc72781871c7900c60158de51a2a360c0a68041006200cc0158d151bca360c09f8e4f0bea04e40ee80848273070c2e8840f087245ec09c8e3c83bb017c6f28d830386025c04e81a31a9600b47f88ca5194e1ef477790a71b560b8c0b4c17f1c2904fe74986b9040e06ac0fc8e5b1b5638541df90e8808300c401580971bca017c68a8d830cd61b1409f8169015a01020b4cd15005637940a68d82827f027489f813f029b016c16d8daa827f38f401980270266010466781a30122352c71684df1d5a3962020c033010a189c80b40318066345433580311c8e122452c8e8f094a3b7c0208409240a0212018c02b1a2a37941288d83006206ac09f805b015e113471e832502e504fe01881ab005634546d585fb22aa3792018c02b1bca34546c180311b5601440d681690f921efc0b98e3d08722e940444031805637946c182071c9e070c4ea402b9a2a360c6528ca7005633b401980e50456371c79f87d50f821e4c09f8e47029a07740fb8dab040e48fc0bf8e4f087238542e88e3d038e00c473a41dd835607740f741f7a2f206cc88b8e4e829b1afc14e827b098e007c044413f9a2a08ac6e38f3f0fb2212412e863b005633b42448f951c9e053414c8673027e17ec6d5414d805633b41158dc71a2a3cfc3ec88491f2a393c0fb80e50066329465382af029a181c8ce923f086a111c0c78f471ae905363358284805701ac0728ced1a2a0124015814d045602bc6e38c99090e122472386bf099905363b480490b22007c03b822b015e371c047825d1e7e1f5c3d680bb029a05743fd402b9a2a00ac14c827b009208ac0578dc71932121c2448b631c8d00ae13d8579003e00ac157822b1f760a346e3402b84f6007c03b827b2436409489181150a8e385471e81f503b6393c0158daa84271da42cf843083df45e46d541eb83c236aa0f2c3b31c6103360668daa819f0e9c1a880ce83bf03943c641a982c63f1403b418593f228741bf8a2a82fb1de405c401b8ed21dfc00d416f85722cd20b2c29911190556256835b0e45054e0198099047504fe02d8a20825f097479f8489175e19d2095c24d02a20ecc586412993ea003208dc0e50f15045e35c84ce820f018478840f985da0bbc6c140f183d6084c0d440ef844e1a5c600401d85820afc39b86d5002e0074454876681db26ac60b89ac81d7040c26a80ed0afa333c7ed8535149603bc1a5812900ba10ba074c3b103fd02fe0a1876681171d9c8298ff680ff058c533407b820e0b7a00fce9505e6425490286b500be007c1f58dd501b1017e0b5816f012d007e74a80af072e483c90284bf212a1aac17982190dda017c03f813b1f1603ac0738bc500f6034c00f8cf10536330203dc21b24762bca00fc07b240a425474a86b9015e0e5c90786ed00be0fac10c80bf097e41dc08b841f05e637dc1d980d318421ad403f813b1f16039c5e280e90af2162404581a301e21cf407c812f0be6007c0ba82c3061236d40db8af8822f034c68f829b1c8103e608d82b681e3412c2b240e98ab632ec6398cb9004a)) (q (ReplayFast.packedGroup 6 0x18614e802d053e1cec003801700be025c2c680af014a04ec5a780ab013a1a9412d86a50d561cec84f858d02762d3c057867f0cf219ac21891050446085c0a786d90ace0524101832102de419c03c80e1148228f451d8a4514620552029c67900de1a943128068805b005c14e809700a601bc362802d000e027402f81ab0ea6000c05580af0992103c030806b087201b40388d8119f613cc225407180e2344c0e98cea80e3175c31a85f50896218c43288450f7e19c48af843a80db358c6f1802f19ad01ae207800300d6358c6ef8de302e6139c225406b8c6a1d4c036825100d636042fa9015089501b60368cfa80df474c074406d9a1e346437383e480d71d4c128819f02e6390471d86e305b9018620781ab1ca2379c6c2806123a601f421c8d17004e38fc10f817303c21ef46d68eef1e3d01866c281ab03fe33bc0a088c30052345c3e187a10af5014e0168007053a025c02f80170356163400186270442014c05780a5238a01846548e491b0a397471f80ff08d60f7c21540618c4e001c14e80af238a005c04b80a500be088407281ab0b1a000c030806b1c7237bc0dd406b8c4e02bc8e2806b08d6392c64f80ff05de351a035cd7f08d635f2030c63500c2361c63f8d7d0ba603fc8cc8d2907ce21c2030c5d70caa21c43e0890502e6351464e80fe80a710c408b81870992362472f8e4308ca028a01cc2cb044d00b600b829d012e02bc052809d0b1a16ac113873b0276051a00bc29d005a388c856868500be025c04e803900a6026c39d8f9b1d16142428a87090e0a129446d918902161ae42a78b6703fe39dc82f800b002e13c4796907880a71a140294039812e027434280330072014e11391890a2a03ba01cc0e500be1a1404d8171007207e436180610b5a014c73b8f9b14ee14542a788da80a704ec04d90ad00a5018639d8685017d014e027802700f20d42027c017010a068c716403982e21cec04d8685033202fa016c68501320a7402f802d007213e42c040398136013c14e803903fd013e39d9142807305c439d86850c4a02fa016c29d012e02643428d21005a225408391e703fe1ae4195402d853a025c89e8d210c9a1a1482985bb053a017c2c680ab026a09dc5a784db0dde03fc16082d08057092c032400784320fac015814500561dfc0038cb1195a15e466c83eb04320c1c03b8343005a26d44d883fd0072013c0b28d530c221c9c4d5404f935a26a41bf8e3680730fac3bf80379d66033a016c3eb04a900ae003821901ca02bc166400781ca0c1c2bc8cd9000e000c3bf80af145a1d145178a2b09560ff4015882b1d0619ac7e0800c80573db46a790d2800f0fac10c830e8007000c72b80070056086401c802d0efe0c1c3438e5b01a600da016c02b000e00e402183a7005900e601c804d81ca036201cc007005608640018e5701ca0c1c3438038805729b402080e51c621de4015404181ca28d201fc59101ad00ae0158e5a8073034c5878d14806f05f468a403181b2010c016c01f0432099c03b400781ca09ec0038e310057000c72b83b3075e379470a86ad00560abc0d581f503e6076c0f38e4f19da36ac6c185f9009a00a47f885d10f7a1eec7778385031900ae1d98de50006395c11e827104de09ac68a8dab1b8e0544028808f01761eac3d487930fa6217c11785a506fa0642003c27b0006395c6528ca71c62001c7e289af02a2345406c8fc50eb6003408183f10eba034c24e8685124a146a003c0d9044a0032001c02b046637941168dc7048a00c4016866b000633b400386c513aa075c6d581c51dc5001e5f1802a800700ac1198de5045a371c12280311c8e00b4866828f0006001c3f087dd0f3e07140388dab084202cc727403181ca00c46f2802d027200b42548031006e039401f804119da00e46f24041886233b470a80e3022a28cc03b81271816037c048845b146d00fe01b8ced01ca00fc70a8115003e01da01fc0e5005a00fc4e4801f00ee057410c89a4807f00dc67680311bca00b401cc02b03aa033201bc0e5005600dc0188de5005a00e46e38245007e01046d585fb00a607c40f68e4f1c2a013c8288ba51c7a173c0e287dd10c63e4419b8614809f00c4015805303e2393c0208dab1bca00e46e3863b081e10e40274053808236ac01f80570062379401c8dc70c7600ac01b81891d26103c21c8e4f009f38f42e780c4808300ac0b58031007200fc0a98057006e37940168ca5194e075c029872902fe14ec07e84331c2a11a428d83151c620da41af83ad16e500fe01880391b8e00ac01b8de5005a3454047803f1b56075c39481d9081e10e47278e3d0b9e45ec4318ed31f0d00fe68a8dc70c7600b42fd8f08807308b4015402d805a00c6119802a805b06ac0158de5005a33b40e78e4f045a0a92016c02b007a37940168d15035605ac335803100a602246d581b91c9e08b422280831c8e028464a4031805606ac0bb80311c2a04940d5802b007a04746f2802d0cd632946538dc70072393c0dc8dab05022e3a01cc0311c2a047c6a58125035600ac01e811d1fa639640168d15194a329c2f2806d1e7e2f5479587d51c7a103c17c40318056379401681ab0cd607340e581b51c9e33b46d5822d0c0e0a048c7402d805600b4676803104663792018c1ab039e357c727402d805606ac1198de5013205ac0a98031005a) (ReplayFast.packedGroup 6 0x5c0038431005236c48c68f531eae064a014c00900660074005801700a600ac67e80291b2900ae8c68f53025a064a014c9c304a2100a00ec00b0012005c3a98003003a00a4019805100a600bc000802d1546379a000cd171a0218d42fd802b04960002029c0070012039404b809d00be002c00b8685053e1aac09d8095015e014c6808d111a1a0ecc8b74053961e019c05c4051800e00a4004800b002e10c40078aa31a3500a60c0800b000e10c43a980030052014c68d80511caa17e404f891b0521014e014800b0012005c003875300061ab43c090e1007217e40298d170456246c6e44053805a08ac67f8257138500be67d802d1b0900760038431003a00a401786ad000e10c4014802f00161d4c07290e1007206cc01dc2b119f6361409780788073344c7288e45025e08ac6e2402f82ae3622014c00b000e10c43a986bb0d7a1aa472f8d1b1c9a04bc035401d800e00a401786a50052001c01786b90012060400587530006009401c8d631fea379c6f085d7003a1194235913f1bbd00e60d68cfb1b0a32546bf402f886245f40074025800e00240728097013a00cc02f800b002e10c42c680a11fd60224043810100ba462425382270ab2026c35c881b1796048c0124029a26e378c0d68d808017002400b8007001600bc0c0803b0052025c04c8039009500a60038009001600bc01d8017086203940298029030236244db81b30f6639546a882ef1cc23c6c69640538302094c35d83e31b1100ee0c084310d0a00ec35686a91b1206cc14b402f8016002400b8007086200bc34282791b621ab401dd1d3009500be0058009002e00bc04b80990072012c789808c805f002c0048017000e10c402b80e500533aac35d803b00c2094a005c009002e001c218800b0052039402980571d561aec01d80611ab636b46d38da919a21084017406198f62edc1b291490abe414a02bc2e51b61014e014800b000e10c43a9800300a6018425486bf0d7a0ac472f8cf3052e18d446182930f7a1f142328845108e015c10581bc80c3014c014800b000e10c43a9800300de1aec03080690c6a011c032825700e201e61158d6080e318d4032825700e201d61158cd480e318d4032825711860a4c3de884500ae01c41158dc280e312ac05b406f9cbe33cc8b8806b84563732034c0530052002c004875300061ebc115848700c2015c43d88790f261f4c6b58dc31ac237142098cd480c336147248e51082633ba02bc63500ad014e0048017007722547e280c68053002c0048017000e10c400186850d5a1aa435782791b120a5c7268db10826474c679400b8012002c0148685053e3d7c06940298012025c014800b0222026400b8753000600e401d805301a63c44243804700c2103467740618c6a17ec015866f19ae232443d405389f2026404b8009044e014c829801701ca08c202bc5fb0cdd014e39d864c8053002c0888099000e002404b8017000600a401c805700a500e602f826123a64834362882f0c4600e2029c431005236b431a8d5b1b621d4c66888c305261ef43e188450f4210344e98075008e12c40688da7090e1ae41e1866e80531a1413c91d30f5e356c66880470819002e0038009012e005c00180c700a6002c014805798f607a4087864d20a500a66ca8d5b00523342029c017018e001c00480e5012e0814001803b0bae002c0298de719ae10dc17b8355129e0a8a029c02919de092c4e140298bae00a403b900b009f058c4e9400b8012025c02f8685053e034c3d7800b03c500ee6b18d7b048e270a015c6350055009e16883090231002614c80970012158c003801700be407c2b1821101ca027401d804f04e6025439b8d3d03460674013404f80761cdc07282b5187e01ec69e802783f60ba200ec6350bf61954425867080131a1c8298299012e0844072809d00be005c003858d015e02ac02786c500ae0ad469e8009003a029407f8053004e419c5df8b03058d014e34390531a7a002409b8e2d1d5a014a00ec687018604dc073814b0a9e416c842801c80af136428282e8809f1a1c027850d0ecd013e14c80ab00be0ad414c80af0d0e414c04b80e500be005c003858d1a7a0024376804f097a029407f8053869e0462027c68720a6001c07280171a7a0a6405580af012e085402f8ff3004a17cc05f402596060ba200ed20d1691005e00b80250532025c139805f0d0e0854108804f03fe0b9c00e404f8c4a088405f401d8532025c139809d00be1a1c36281ff0066054c02b9167097a021474d8133003a013a000c67100020bc443d40519cbe346c6d8802d80a2098a012c0170532017c3438025017a1d8a012c0170d0e0a641418195032e304404b805f0f0200942a7855f0ac2193c3b381430e0a18943628477014a052c23080f1005900963c080170d0e0a641418195032e304404b809d00be163402987670a1a03fc01280170d0e0a6402f8097013a30441418197032a1e0402980170d0e1d9c28c8299012e027402f80ab004e04cc04580dc80a715442b18737029603c40d1802d8dda0d4415d4017800e163400b829d00be025c04e80e5005a0a7c39d8053015602bc09d80a5169e02540308efb07ea189403486ab1a7a14ec0408229034901a6218806880c30a7402f8097013a00b414f801700a6001c07280ab02760254218806100d3003c71b812b1a35))) (q (q (ReplayFast.packedGroup 6 0x3bb42b6800701da12a43a8813b043a00ac32981431376189414c86870d8900860af8076801f058c0b0807706ea3f1401089ac800f1b8c0078fc5000d00ce0b1802d8472284a003c04300ee003c00388d9047201fa007c043005a011c0038033001e08d44dd83871c1900ce00f800714ce001c1fb8042805b00b47da8007007900b60038305006610c40ef802d03f63982023c341065a2712022c0471359001e0218045000e0a646ea4045800601147da8004808b010c7da80450092000416989ac80933ed40218003009226e416289be80930b4c02140459f6a010c19b8003086201141698047937226fc2948aaa808b0a6424585510e6e0b2437682751c69010e0268041000610c400e856d001a000424580250aa2158c3f58033113603ac41d8105012100fe001803d805200ec1698040804700a4048803b17d2037c05a8f6d113200f411c80a7004613fc45e403d800600fa01dc003137500de05789b2805300dc46f8029047226f2014c037003e01dc0ae802880033d5c000812c8073058c03b403794d200a40d4853c806b0394094401f81ca007a019c0e504490036072800c8063039416c402f81ca059a016c0e507e100ae07292088053039451b402781ca282a012c0e5143500760728a3280370394516401981ca26ba00bc0e5145d005607289f6801f03941aa400b81ca0352000c69f0d5a0002004c0e5219e13e43c686ad06a23752003c0e5069d00160728d3c8007039400f801b003e01dc10c8005000e007c001912300ee08640a283430ef200dc05785791f7608640a280910dc21de41f98591001241fc36886cf0af23cd2004ce611cd60ddc0048b2a80070c1c00386530af23eec00f8077043202bc2c88a2d146e28bc4d787fb145614bc07b8002800f15e47dd801f00ee0864057859100620c1c003800b145a28dc51789af0ff628ac29780f70e8e000e00190d28017448c00540098012287a005c01f00ee086405783a50122134c0188007060e15e47dd801f00ee086405785910ade002c4de89b513621de42c1845707fa12ac02c8377115a26b475984828017007c12a400987920512002c0d90086099a001c4ab08ae0ff4269856f07c20322000c0010d0e056c00286ab0d4a1e0434286870002000c01e80091bc63784007814123a6002c6ca820f19ad003e6db8ddd1a02096450289f717ea27d416990211351002600780050d561a943c0800903561a1c0008003002a075400c878f1a1a34141208016803333fc6df8dbb049a005e1d689f6802b00546e28cff17ce364a00ac295007a06ac00180150f1e33f200ac0151a2635a47714015800618e42e585f9018a0154784840f08ca344415081fc801f000401e80050d561a9400481ab0d0a1a1c0038431000605048e9800f19a2005c66a85cb0bf218e40628055081e3c3c07d400f8d0a1a1c3d78063000a1a94000803d028200248e982010132318c069875d0d561e040238bc7007a06ac343816b02ea441426c819b001e0bdc1a5810d002a14cc00c8da91b4e368c2108184803308fc5e7401580ee024451880f309ed003e15f835105c20992004c0e50d0a1a1c00384310012003c13c91d3002a00640e7827e8033005c0db8db10d4a36a200bccf30d4a33aa00acdeb1b2a335c3528fca801f0024342867f0d0e000400786a50d561d6c00b8d011bc6377400a8d9504be006200ac6870cfe1a1400b8ddd1bc634047cf9183037e005400c81a104b236dc76d8696802f005c0e781b900320a24006801d20422c3a00eccfd1f3e32f200cc16b140a27dc30982d313f226a4022815920e204d404a850b0a2e47f422840179a2638bc12683b313ed003e00486850cfe1a1c00080070862003c68d801700320a5c3538e4d140227f425680af13f500660e781b919e63e7c6d840178d0e09241218db11b9a10a41e0918280131a14343800102d60024069803d013203d2005c1a71b2900264e489d713860b4c4d290712042253c1aa82691389000600387530006005c005801d00321e0401380010d4a023405580528003001c0018753002e002c00e80190f02009c0048029004a340465e81c1000233f44e1802b00e62722015d03f23ca0742012c007002e0024005801d00321e040018753004e00a40158cef1bce01240e080248057000c00380170012002c00e80190f021d4c01380290bae025c31a802b0d8a0234016915f05261ef43df8465108a1f7c641806d1bc6103c2fa82a9099100b60bd8cd680571e043a9802700521ae40158cd719d2094464a89c3094a012c204918a805702740248025009646ac385812d01dd00a66b18cfb1b0a09444e18a0513ee023402582d3235647944d440278dee1ab4870803b0072009c6778cbd19d204bc03a402783921e6c3e28847004e345c68884210895009e02481c9004b103402789c88033001c00c401d8012005c00e805b004e460c015401d805200740058009000e10c43a98db11ab633f43c0802d1b2a070c6d486a50d7200946d68c951b4d00b62188db10d5a43840164029803a002c0048017000e1d4c014802f0d5a1e04870802719fa00b66d68da7025e08ac6c940278b1a46348c7870b0b5216d430687610aa2156c0138b8f031e292c18982cf0e9e1ba2013c05b005a00cc81e8026806714d47b7402f88620f4c6d8402d824200d2014c01d0012) (ReplayFast.packedGroup 4 0x6c0078011803a000c020400f805215cc0048019009a16443bb852900824464006884f10a21c2c4148f751fc20094015812d013600543358491002d002600782f7001a00240d4800f00220e2416a89e900ee024c014401191c608e4535400f826a00440099011009a003c2c881630ef60acc03b8a291f02024408d8236801f4044007804c8027009c45c8013006601da009c027003e284c1598a190012009a008cf6b004e00440b182b300ee3d7c50c40119ed622e4016400f800e00a2004c0050051001e00382d31f6a26e2003c003003e01dc0ae80070182448c0114007a02200ea002c011001e00148088009000d0016008800f0002449401c801102260014376803504110026000816300ee058419b80050022003c1bd8431202203ac4d682bd13521bb461e837f1c3222741a5880706662692000c00100ee058c053800f00020b4c4dc8f6b0011003e11c803e800f0b4c4dc400182763e04048801f005e3d7c51886ed066e0b4c1bd89b91cc2077c00085410dfa0bd4776899508d600da002c5910026003c7da837b000e3a6c00240138efa16440b18161007a004c03b83371f6a0af402240138b22003c08d803d22ae0dec009403d82c601dc0b0813b1fde3e0405489be801f0cdc008877d0a5216440d4854102c2001400786fd057a)) (q (ReplayFast.packedGroup 2 0x2c40b089be800300a4007800d00120b4c0088001135900460028009001a0b4c44489aa801f00a4004801f13720b4c0064007803e00ba002c00d0052001c002800d05a6002415989be8007000c00680090419003605780090032003c00d804d0022164425680410062005c006840110de156447e8020801f) (q (ReplayFast.packedGroup 1 0x4007800700ee000400f8005001a00245098a6b09c6002c048400780ee0004003801f000a002400889b914260424535401180ee00040068009001f) (ReplayFast.packedGroup 0 0x1a00040ae8001001a00240b1800313710006006800900ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29656 : (runProg 6 (evenMask 217) (s29656,get4 s29656 0) p29656).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1595 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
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
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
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
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6561 := (m.poolC false [27, 57] [40] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h26 h56 h62 h70 h72 h78 h90 h94 h95 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s29656 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3606,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1040,(R (R Z4821 u8 8) u72 72),Z1040,Z1040⟩,⟨(R u107 Z1815 107),Z5697,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2602 113),(R Z7701 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z187,Z3854,Z187,Z187⟩,⟨(R Z1198 u95 95),Z4932,(R Z1198 u95 95),(R Z1198 u95 95)⟩,⟨(R u70 Z1985 70),(R Z6316 u94 94),(R u70 Z1985 70),(R u70 Z1985 70)⟩,Z2819⟩,⟨⟨(R u107 Z547 107),Z4214,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1381,(R Z5208 u22 22),Z1381,Z1381⟩,⟨(R u43 Z2225 43),(R Z7109 u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u43 Z3018 43)⟩,⟨⟨Z936,Z4708,Z936,Z936⟩,⟨Z1575,Z5377,Z1575,Z1575⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7456 u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3299⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3671,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1090,(R (R Z4853 u8 8) u72 72),Z1090,Z1090⟩,⟨Z1856,Z5746,Z1856,Z1856⟩,⟨Z2661,(R Z7747 u95 95),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z232 65),Z3881,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1238,Z4971,Z1238,Z1238⟩,⟨Z2044,(R Z6582 u94 94),Z2044,Z2044⟩,Z2869⟩,⟨⟨Z606,(R Z4410 u124 124),Z606,Z606⟩,⟨Z1413,Z5251,Z1413,Z1413⟩,⟨(R u43 Z2244 43),Z7165,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3074⟩,⟨⟨Z983,(R (R (R Z4748 u8 8) u72 72) u124 124),Z983,Z983⟩,⟨Z1591,(R Z5445 u22 22),Z1591,Z1591⟩,⟨(R u49 Z2490 49),Z7530,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3719,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1150,(R (R Z4871 u8 8) u72 72),Z1150,Z1150⟩,⟨Z1880,(R Z5803 u56 56),Z1880,Z1880⟩,⟨(R u113 Z2712 113),(R Z7780 u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z341,(R (R Z4010 u8 8) u72 72),Z341,Z341⟩,⟨(R Z1302 u90 90),(R Z5008 u56 56),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2086,Z6746,Z2086,Z2086⟩,Z2887⟩,⟨⟨(R u109 Z660 109),Z4520,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1431,Z5279,Z1431,Z1431⟩,⟨(R u45 Z2301 45),Z7255,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3153 u126 126)⟩,⟨⟨Z1001,(R (R (R Z4784 u8 8) u22 22) u72 72),Z1001,Z1001⟩,⟨(R u16 Z1645 16),(R (R Z5500 u22 22) u124 124),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R u113 Z2518 113),(R Z7598 u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3774,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1166,(R (R (R Z4890 u8 8) u56 56) u72 72),Z1166,Z1166⟩,⟨(R u109 Z1931 109),(R Z5867 u124 124),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2781 u126 126),(R Z7796 u94 94),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u26 Z469 26),(R (R (R Z4040 u8 8) u72 72) u124 124),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R u26 Z1320 26),Z5042,(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2176,(R Z6840 u95 95),Z2176,Z2176⟩,(R u62 Z2958 62)⟩,⟨⟨(R u16 Z787 16),Z4586,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1477,(R Z5311 u124 124),Z1477,Z1477⟩,⟨(R u109 Z2326 109),(R Z7414 u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3260 u95 95)⟩,⟨⟨Z1023,(R (R (R Z4803 u8 8) u22 22) u72 72),Z1023,Z1023⟩,⟨Z1742,(R (R Z5581 u56 56) u124 124),Z1742,Z1742⟩,⟨(R u113 Z2550 113),(R Z7654 u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3620,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1064 u22 22),(R (R Z4838 u8 8) u72 72),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨(R u107 Z1828 107),(R Z5704 u56 56),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2614 113),Z7718,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z192 u72 72),Z3861,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1206,Z4942,Z1206,Z1206⟩,⟨Z2006,(R Z6366 u94 94),Z2006,Z2006⟩,Z2823⟩,⟨⟨(R u107 Z556 107),Z4236,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1388,(R (R Z5219 u22 22) u124 124),Z1388,Z1388⟩,⟨(R u107 Z2229 107),Z7135,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u107 Z3042 107)⟩,⟨⟨Z957,(R (R Z4735 u8 8) u72 72),Z957,Z957⟩,⟨Z1579,(R Z5393 u56 56),Z1579,Z1579⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7460 u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3680,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1122,(R (R Z4858 u8 8) u72 72),Z1122,Z1122⟩,⟨Z1863,(R Z5758 u124 124),Z1863,Z1863⟩,⟨(R Z2675 u124 124),Z7768,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3886,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨(R Z1248 u72 72),Z4994,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2049,(R Z6590 u94 94),Z2049,Z2049⟩,Z2873⟩,⟨⟨(R Z613 u80 80),Z4480,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1418,Z5258,Z1418,Z1418⟩,⟨(R u43 Z2248 43),(R Z7193 u94 94),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3078⟩,⟨⟨Z988,(R (R Z4770 u8 8) u72 72),Z988,Z988⟩,⟨Z1626,(R (R Z5451 u22 22) u124 124),Z1626,Z1626⟩,⟨(R u113 Z2506 113),(R Z7534 u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3737,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1154,(R (R Z4876 u8 8) u72 72),Z1154,Z1154⟩,⟨Z1884,(R Z5825 u124 124),Z1884,Z1884⟩,⟨(R u113 Z2719 113),(R Z7784 u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z345,(R (R Z4024 u8 8) u72 72),Z345,Z345⟩,⟨(R u26 Z1308 26),Z5013,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R Z2097 u72 72),(R Z6784 u94 94),(R Z2097 u72 72),(R Z2097 u72 72)⟩,Z2891⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R Z4540 u56 56),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1445,Z5286,Z1445,Z1445⟩,⟨(R u45 Z2312 45),(R Z7260 u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u62 Z3176 62)⟩,⟨⟨Z1005,(R (R Z4789 u8 8) u72 72),Z1005,Z1005⟩,⟨(R (R Z1673 u94 94) u95 95),(R (R Z5507 u22 22) u124 124),(R (R Z1673 u94 94) u95 95),(R (R Z1673 u94 94) u95 95)⟩,⟨Z2522,(R Z7602 u94 94),Z2522,Z2522⟩,Z3500⟩⟩,⟨⟨⟨Z139,Z3799,Z139,Z139⟩,⟨Z1177,(R (R (R Z4895 u8 8) u72 72) u124 124),Z1177,Z1177⟩,⟨Z1949,Z5976,Z1949,Z1949⟩,⟨(R Z2786 u126 126),Z7830,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u78 Z492 78),Z4074,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u26 Z1324 26),(R Z5047 u56 56),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2195,(R Z6850 u94 94),Z2195,Z2195⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4620,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1513 u94 94) u95 95),Z5353,(R (R Z1513 u94 94) u95 95),(R (R Z1513 u94 94) u95 95)⟩,⟨(R u45 Z2330 45),Z7434,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3264⟩,⟨⟨Z1027,(R (R (R Z4807 u8 8) u22 22) u72 72),Z1027,Z1027⟩,⟨Z1768,Z5657,Z1768,Z1768⟩,⟨(R u113 Z2554 113),(R Z7658 u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3639,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1070,(R (R Z4843 u8 8) u72 72),Z1070,Z1070⟩,⟨Z1838,Z5716,Z1838,Z1838⟩,⟨Z2628,(R Z7735 u94 94),Z2628,Z2628⟩⟩,⟨⟨(R u1 Z207 1),Z3868,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R (R Z1225 u8 8) u22 22) u56 56),(R Z4952 u22 22),(R (R (R Z1225 u8 8) u22 22) u56 56),(R (R (R Z1225 u8 8) u22 22) u56 56)⟩,⟨Z2020,(R Z6460 u94 94),Z2020,Z2020⟩,Z2834⟩,⟨⟨Z565,Z4252,Z565,Z565⟩,⟨Z1395,Z5227,Z1395,Z1395⟩,⟨(R u107 Z2236 107),(R Z7139 u94 94),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3054⟩,⟨⟨Z962,(R (R Z4740 u8 8) u72 72),Z962,Z962⟩,⟨Z1583,(R Z5409 u124 124),Z1583,Z1583⟩,⟨Z2435,Z7488,Z2435,Z2435⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3691,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u70 Z1131 70),(R (R Z4862 u8 8) u72 72),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1869,(R Z5779 u56 56),Z1869,Z1869⟩,⟨(R Z2679 u124 124),(R (R Z7772 u94 94) u95 95),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),(R (R Z3984 u8 8) u72 72),(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨Z1254,(R Z4998 u56 56),Z1254,Z1254⟩,⟨Z2060,(R Z6599 u94 94),Z2060,Z2060⟩,Z2878⟩,⟨⟨(R Z617 u80 80),Z4496,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1423,Z5263,Z1423,Z1423⟩,⟨(R u107 Z2269 107),(R Z7229 u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u62 (R u45 Z3115 45) 62)⟩,⟨⟨Z992,(R (R Z4775 u8 8) u72 72),Z992,Z992⟩,⟨Z1632,(R (R Z5460 u22 22) u56 56),Z1632,Z1632⟩,⟨(R u113 Z2510 113),(R Z7538 u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3759,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1158,(R (R (R Z4880 u8 8) u72 72) u124 124),Z1158,Z1158⟩,⟨Z1888,(R Z5853 u56 56),Z1888,Z1888⟩,⟨Z2731,(R Z7788 u94 94),Z2731,Z2731⟩⟩,⟨⟨(R Z349 u72 72),(R (R Z4030 u8 8) u72 72),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u26 Z1312 26),Z5023,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R Z2101 u72 72),(R Z6797 u94 94),(R Z2101 u72 72),(R Z2101 u72 72)⟩,(R u113 Z2924 113)⟩,⟨⟨(R u16 Z732 16),Z4556,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R (R Z1462 u90 90) u124 124),Z5297,(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u109 Z2316 109),(R Z7264 u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u62 Z3184 62)⟩,⟨⟨Z1009,(R (R Z4793 u8 8) u72 72),Z1009,Z1009⟩,⟨(R (R Z1677 u80 80) u94 94),Z5546,(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨(R u49 Z2526 49),Z7632,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3517⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3813,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1184,(R (R (R Z4902 u8 8) u72 72) u124 124),Z1184,Z1184⟩,⟨(R Z1965 u6 6),Z6012,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R Z2809 u56 56),Z7848,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u78 Z503 78),Z4104,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u26 Z1329 26),(R Z5055 u124 124),(R u26 Z1329 26),(R u26 Z1329 26)⟩,⟨Z2203,(R Z6854 u94 94),Z2203,Z2203⟩,(R (R Z2997 u90 90) u126 126)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4676,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1517 u94 94),Z5362,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z7444 u94 94),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3270⟩,⟨⟨Z1031,(R (R (R Z4812 u8 8) u22 22) u72 72),Z1031,Z1031⟩,⟨Z1775,(R Z5669 u124 124),Z1775,Z1775⟩,⟨(R u113 Z2558 113),(R Z7663 u95 95),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3653,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1077,(R (R Z4848 u8 8) u72 72),Z1077,Z1077⟩,⟨Z1849,(R Z5739 u56 56),Z1849,Z1849⟩,⟨Z2652,(R Z7739 u94 94),Z2652,Z2652⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3876,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1231,(R Z4961 u22 22),Z1231,Z1231⟩,⟨Z2034,Z6561,Z2034,Z2034⟩,Z2838⟩,⟨⟨Z593,Z4312,Z593,Z593⟩,⟨(R Z1408 u95 95),Z5247,(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨(R u107 Z2240 107),(R Z7143 u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3067⟩,⟨⟨Z970,(R (R Z4744 u8 8) u72 72),Z970,Z970⟩,⟨Z1587,(R Z5422 u22 22),Z1587,Z1587⟩,⟨(R Z2483 u80 80),Z7511,(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3712,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u70 Z1140 70),(R (R Z4867 u8 8) u72 72),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1876,(R Z5785 u56 56),Z1876,Z1876⟩,⟨(R u49 Z2688 49),(R Z7776 u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z320,(R (R Z4002 u8 8) u72 72),Z320,Z320⟩,⟨Z1293,Z5004,Z1293,Z1293⟩,⟨Z2078,Z6646,Z2078,Z2078⟩,Z2883⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4510,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u26 Z1427 26),Z5269,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u107 Z2275 107),(R Z7239 u94 94),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u109 Z3145 109)⟩,⟨⟨Z996,(R (R Z4779 u8 8) u72 72),Z996,Z996⟩,⟨(R u16 Z1637 16),(R Z5494 u22 22),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u113 Z2514 113),Z7584,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3763,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1162,(R (R (R Z4885 u8 8) u56 56) u72 72),Z1162,Z1162⟩,⟨(R u45 Z1899 45),(R Z5859 u56 56),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2764,(R Z7792 u94 94),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4034 u8 8) u56 56) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1316 26),Z5031,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6824,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2942⟩,⟨⟨(R (R Z775 u80 80) u95 95),Z4568,(R (R Z775 u80 80) u95 95),(R (R Z775 u80 80) u95 95)⟩,⟨Z1466,(R Z5303 u56 56),Z1466,Z1466⟩,⟨(R u109 Z2322 109),Z7399,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3234⟩,⟨⟨Z1019,(R (R Z4798 u8 8) u72 72),Z1019,Z1019⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5561,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2530 49),Z7650,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3525⟩⟩,⟨⟨⟨Z175,Z3820,Z175,Z175⟩,⟨Z1193,Z4926,Z1193,Z1193⟩,⟨(R u70 Z1976 70),Z6227,(R u70 Z1976 70),(R u70 Z1976 70)⟩,Z2815⟩,⟨⟨(R u43 Z522 43),(R Z4111 u124 124),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1365,Z5198,Z1365,Z1365⟩,⟨(R u43 Z2213 43),(R Z7044 u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u43 Z3005 43)⟩,⟨⟨(R Z931 u90 90),(R Z4694 u56 56),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u62 (R u26 Z1526 26) 62),Z5373,(R u62 (R u26 Z1526 26) 62),(R u62 (R u26 Z1526 26) 62)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z7452,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,(R u62 Z3277 62)⟩,⟨⟨Z1035,(R (R Z4817 u8 8) u72 72),Z1035,Z1035⟩,⟨Z1782,Z5682,Z1782,Z1782⟩,⟨(R u49 Z2579 49),Z7687,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3613,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1041,(R (R (R Z4822 u8 8) u56 56) u72 72),Z1041,Z1041⟩,⟨(R u107 Z1818 107),(R Z5698 u56 56),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2603 113),(R Z7703 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z188 u72 72),Z3858,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1199 u95 95),(R Z4934 u124 124),(R Z1199 u95 95),(R Z1199 u95 95)⟩,⟨(R u70 Z1988 70),Z6330,(R u70 Z1988 70),(R u70 Z1988 70)⟩,Z2820⟩,⟨⟨(R u107 Z548 107),Z4224,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1383,(R Z5215 u22 22),Z1383,Z1383⟩,⟨(R u107 Z2226 107),(R Z7110 u95 95),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u43 Z3019 43)⟩,⟨⟨Z941,(R (R Z4712 u56 56) u124 124),Z941,Z941⟩,⟨Z1576,(R Z5379 u124 124),Z1576,Z1576⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7457 u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3300⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3672,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1091,(R (R Z4854 u8 8) u72 72),Z1091,Z1091⟩,⟨Z1858,(R Z5749 u56 56),Z1858,Z1858⟩,⟨Z2666,Z7752,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z233 65),Z3882,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1240,(R Z4975 u56 56),Z1240,Z1240⟩,⟨Z2046,(R Z6584 u94 94),Z2046,Z2046⟩,Z2870⟩,⟨⟨Z607,Z4470,Z607,Z607⟩,⟨(R u26 Z1414 26),Z5252,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u43 Z2245 43),Z7172,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3075⟩,⟨⟨Z984,(R (R Z4750 u8 8) u72 72),Z984,Z984⟩,⟨Z1592,(R Z5446 u22 22),Z1592,Z1592⟩,⟨(R u49 Z2491 49),(R (R Z7531 u94 94) u95 95),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3722,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1151,(R (R (R Z4872 u8 8) u56 56) u72 72),Z1151,Z1151⟩,⟨Z1881,(R Z5807 u56 56),Z1881,Z1881⟩,⟨(R u113 Z2713 113),(R Z7781 u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z342,(R (R Z4012 u8 8) u72 72),Z342,Z342⟩,⟨(R Z1304 u90 90),(R Z5009 u124 124),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2087,(R Z6755 u94 94),Z2087,Z2087⟩,Z2888⟩,⟨⟨(R u109 Z663 109),Z4532,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1432,Z5280,Z1432,Z1432⟩,⟨(R u45 Z2308 45),(R (R Z7257 u94 94) u95 95),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u62 Z3163 62)⟩,⟨⟨Z1002,(R (R Z4785 u8 8) u72 72),Z1002,Z1002⟩,⟨Z1647,(R Z5502 u22 22),Z1647,Z1647⟩,⟨(R u113 Z2519 113),(R Z7599 u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3793,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1167,(R (R (R Z4891 u8 8) u72 72) u124 124),Z1167,Z1167⟩,⟨Z1939,(R (R Z5870 u56 56) u124 124),Z1939,Z1939⟩,⟨(R Z2782 u126 126),(R Z7803 u95 95),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u26 Z475 26),(R (R Z4046 u8 8) u72 72),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u26 Z1321 26),(R Z5043 u56 56),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2177,Z6847,Z2177,Z2177⟩,(R u62 (R u26 Z2959 26) 62)⟩,⟨⟨(R u16 Z796 16),Z4588,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1489,Z5328,Z1489,Z1489⟩,⟨(R u109 Z2327 109),(R Z7425 u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R Z3261 u95 95)⟩,⟨⟨Z1024,(R (R (R Z4804 u8 8) u22 22) u72 72),Z1024,Z1024⟩,⟨Z1754,(R Z5585 u124 124),Z1754,Z1754⟩,⟨(R u113 Z2551 113),(R Z7655 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3551⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3632,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1065 u22 22),(R (R Z4839 u8 8) u72 72),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨(R u107 Z1830 107),Z5708,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2616 113),Z7732,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z193 u72 72),Z3863,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R (R Z1222 u8 8) u22 22),Z4947,(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨Z2015,(R Z6368 u94 94),Z2015,Z2015⟩,Z2828⟩,⟨⟨(R u107 Z557 107),(R Z4240 u56 56),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1389,(R Z5221 u22 22),Z1389,Z1389⟩,⟨(R u107 Z2230 107),Z7136,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u107 Z3044 107)⟩,⟨⟨Z958,(R (R (R Z4736 u8 8) u22 22) u72 72),Z958,Z958⟩,⟨Z1580,Z5403,Z1580,Z1580⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7466 u95 95),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3683,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u70 Z1124 70),(R (R Z4859 u8 8) u72 72),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1864,Z5760,Z1864,Z1864⟩,⟨(R Z2676 u124 124),(R (R Z7769 u94 94) u95 95),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(R (R Z3974 u8 8) u72 72),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨(R Z1250 u72 72),Z4995,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2050,(R Z6594 u94 94),Z2050,Z2050⟩,Z2874⟩,⟨⟨(R Z614 u80 80),Z4484,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1419,Z5259,Z1419,Z1419⟩,⟨(R u43 Z2249 43),Z7200,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3105⟩,⟨⟨Z989,(R (R Z4772 u8 8) u72 72),Z989,Z989⟩,⟨(R u16 Z1628 16),(R Z5453 u22 22),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u113 Z2507 113),(R Z7535 u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3739,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1155,(R (R Z4877 u8 8) u72 72),Z1155,Z1155⟩,⟨Z1885,(R Z5828 u56 56),Z1885,Z1885⟩,⟨(R u113 Z2720 113),(R Z7785 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z346,(R (R Z4026 u8 8) u72 72),Z346,Z346⟩,⟨(R u26 Z1309 26),Z5016,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R Z2098 u72 72),Z6788,(R Z2098 u72 72),(R Z2098 u72 72)⟩,Z2892⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),(R Z4542 u124 124),(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1447,(R Z5289 u124 124),Z1447,Z1447⟩,⟨(R u109 Z2313 109),(R Z7261 u94 94),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u62 Z3179 62)⟩,⟨⟨Z1006,(R (R Z4790 u8 8) u72 72),Z1006,Z1006⟩,⟨(R (R (R Z1674 u80 80) u94 94) u95 95),Z5527,(R (R (R Z1674 u80 80) u94 94) u95 95),(R (R (R Z1674 u80 80) u94 94) u95 95)⟩,⟨(R u49 Z2523 49),(R Z7603 u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3501⟩⟩,⟨⟨⟨Z141,Z3800,Z141,Z141⟩,⟨Z1178,(R (R Z4897 u8 8) u72 72),Z1178,Z1178⟩,⟨Z1955,Z5984,Z1955,Z1955⟩,⟨Z2787,Z7832,Z2787,Z2787⟩⟩,⟨⟨(R u78 Z496 78),Z4078,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u26 Z1325 26),(R Z5048 u124 124),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2197,(R Z6851 u94 94),Z2197,Z2197⟩,(R (R (R Z2994 u90 90) u124 124) u126 126)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4628,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1514 u94 94) u95 95),Z5358,(R (R Z1514 u94 94) u95 95),(R (R Z1514 u94 94) u95 95)⟩,⟨(R u45 Z2331 45),(R Z7435 u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u62 Z3265 62)⟩,⟨⟨Z1028,(R (R (R Z4808 u8 8) u22 22) u72 72),Z1028,Z1028⟩,⟨Z1771,Z5658,Z1771,Z1771⟩,⟨(R u113 Z2555 113),(R Z7659 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3641,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1071,(R (R Z4844 u8 8) u72 72),Z1071,Z1071⟩,⟨Z1840,Z5727,Z1840,Z1840⟩,⟨Z2648,(R Z7736 u94 94),Z2648,Z2648⟩⟩,⟨⟨(R u1 Z211 1),Z3873,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z4954 u22 22),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2025,Z6476,Z2025,Z2025⟩,Z2835⟩,⟨⟨(R u16 Z576 16),Z4276,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1400,Z5229,Z1400,Z1400⟩,⟨(R u107 Z2237 107),(R Z7140 u94 94),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3057⟩,⟨⟨Z967,(R (R Z4741 u8 8) u72 72),Z967,Z967⟩,⟨Z1584,Z5411,Z1584,Z1584⟩,⟨(R u16 Z2455 16),(R Z7492 u94 94),(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3322⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3707,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u70 Z1133 70),(R (R Z4863 u8 8) u72 72),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1870,(R Z5780 u124 124),Z1870,Z1870⟩,⟨(R Z2680 u124 124),(R (R Z7773 u94 94) u95 95),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z300,(R (R (R Z3990 u8 8) u22 22) u72 72),Z300,Z300⟩,⟨(R u26 Z1255 26),(R Z4999 u124 124),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R (R Z2072 u8 8) u56 56),(R Z6600 u94 94),(R (R Z2072 u8 8) u56 56),(R (R Z2072 u8 8) u56 56)⟩,Z2879⟩,⟨⟨(R u45 Z634 45),(R Z4498 u56 56),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u26 Z1424 26),(R Z5264 u56 56),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u107 Z2270 107),(R Z7230 u95 95),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u45 Z3117 45)⟩,⟨⟨Z993,(R (R Z4776 u8 8) u72 72),Z993,Z993⟩,⟨(R u16 Z1633 16),(R (R Z5461 u22 22) u124 124),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u113 Z2511 113),(R Z7544 u95 95),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3760,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1159,(R (R Z4882 u8 8) u72 72),Z1159,Z1159⟩,⟨Z1889,(R Z5854 u124 124),Z1889,Z1889⟩,⟨Z2734,(R Z7789 u94 94),Z2734,Z2734⟩⟩,⟨⟨(R Z350 u72 72),(R (R Z4031 u8 8) u72 72),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u26 Z1313 26),(R Z5025 u56 56),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6801,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u113 Z2928 113)⟩,⟨⟨Z750,Z4560,Z750,Z750⟩,⟨(R (R Z1463 u90 90) u124 124),Z5298,(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u109 Z2317 109),(R Z7270 u95 95),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3211⟩,⟨⟨Z1016,(R (R Z4794 u8 8) u72 72),Z1016,Z1016⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5547 u56 56),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2527 49),(R Z7643 u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3519⟩⟩,⟨⟨⟨Z165,Z3816,Z165,Z165⟩,⟨Z1186,(R Z4922 u22 22),Z1186,Z1186⟩,⟨(R Z1967 u6 6),Z6022,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R Z2810 u56 56),Z7851,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R Z509 u90 90),(R Z4108 u56 56),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u26 Z1330 26),Z5194,(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨Z2204,(R Z6855 u94 94),Z2204,Z2204⟩,(R (R (R Z2998 u90 90) u124 124) u126 126)⟩,⟨⟨(R Z906 u22 22),(R Z4680 u56 56),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R Z1518 u95 95),Z5363,(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z7445 u95 95),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3271⟩,⟨⟨Z1032,(R (R Z4814 u8 8) u72 72),Z1032,Z1032⟩,⟨Z1778,Z5671,Z1778,Z1778⟩,⟨Z2574,(R Z7665 u95 95),Z2574,Z2574⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3654,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1082,(R (R Z4849 u8 8) u72 72),Z1082,Z1082⟩,⟨Z1850,Z5742,Z1850,Z1850⟩,⟨(R Z2653 u56 56),(R Z7740 u94 94),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3878,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1232,(R (R Z4962 u22 22) u56 56),Z1232,Z1232⟩,⟨Z2038,Z6563,Z2038,Z2038⟩,Z2839⟩,⟨⟨Z594,(R (R Z4360 u22 22) u124 124),Z594,Z594⟩,⟨(R Z1409 u95 95),Z5248,(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨(R u107 Z2241 107),(R Z7144 u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3070⟩,⟨⟨Z971,(R (R Z4745 u8 8) u72 72),Z971,Z971⟩,⟨Z1588,(R Z5423 u22 22),Z1588,Z1588⟩,⟨(R Z2484 u80 80),(R Z7514 u95 95),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3339⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3713,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z1143 u94 94),(R (R Z4868 u8 8) u72 72),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1877,(R Z5787 u124 124),Z1877,Z1877⟩,⟨(R u49 Z2694 49),(R Z7777 u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4004 u8 8) u72 72),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1296,Z5005,Z1296,Z1296⟩,⟨Z2080,Z6682,Z2080,Z2080⟩,Z2884⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4512,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u26 Z1428 26),Z5271,(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u107 Z2277 107),Z7246,(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u109 Z3147 109)⟩,⟨⟨Z997,(R (R (R Z4780 u8 8) u56 56) u72 72),Z997,Z997⟩,⟨(R u16 Z1639 16),(R (R Z5495 u22 22) u56 56),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u113 Z2515 113),(R Z7588 u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3765,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1163,(R (R (R Z4886 u8 8) u72 72) u124 124),Z1163,Z1163⟩,⟨Z1913,(R Z5861 u124 124),Z1913,Z1913⟩,⟨Z2772,(R Z7793 u94 94),Z2772,Z2772⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4035 u8 8) u56 56) u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1317 26),(R Z5032 u56 56),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6828,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2946⟩,⟨⟨(R Z776 u95 95),Z4572,(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1467,(R Z5304 u124 124),Z1467,Z1467⟩,⟨(R u109 Z2323 109),(R Z7402 u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3239⟩,⟨⟨Z1020,(R (R (R Z4799 u8 8) u22 22) u72 72),Z1020,Z1020⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5577 u56 56),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2531 49),Z7651,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3536⟩⟩,⟨⟨⟨Z176,Z3821,Z176,Z176⟩,⟨(R Z1195 u95 95),Z4928,(R Z1195 u95 95),(R Z1195 u95 95)⟩,⟨(R u70 Z1979 70),Z6296,(R u70 Z1979 70),(R u70 Z1979 70)⟩,Z2816⟩,⟨⟨(R u43 Z531 43),Z4120,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1368,Z5203,Z1368,Z1368⟩,⟨(R u43 Z2214 43),(R Z7073 u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u43 Z3007 43)⟩,⟨⟨Z932,(R Z4696 u56 56),Z932,Z932⟩,⟨(R u62 (R u26 Z1532 26) 62),Z5374,(R u62 (R u26 Z1532 26) 62),(R u62 (R u26 Z1532 26) 62)⟩,⟨(R u109 Z2360 109),(R (R Z7453 u94 94) u95 95),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u62 Z3280 62)⟩,⟨⟨Z1036,(R (R Z4818 u8 8) u72 72),Z1036,Z1036⟩,⟨Z1784,Z5688,Z1784,Z1784⟩,⟨(R u49 Z2588 49),(R Z7688 u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3614,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1042,(R (R (R Z4823 u8 8) u72 72) u124 124),Z1042,Z1042⟩,⟨(R u107 Z1819 107),(R Z5699 u124 124),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2604 113),(R Z7704 u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3859,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1200 u95 95),Z4936,(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨Z1990,Z6332,Z1990,Z1990⟩,Z2821⟩,⟨⟨(R u107 Z551 107),Z4232,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1384,(R Z5216 u22 22),Z1384,Z1384⟩,⟨(R u107 Z2227 107),(R Z7128 u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u107 Z3037 107)⟩,⟨⟨Z944,(R Z4720 u56 56),Z944,Z944⟩,⟨Z1577,Z5381,Z1577,Z1577⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7458 u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3310⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3675,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1093,(R (R (R Z4855 u8 8) u56 56) u72 72),Z1093,Z1093⟩,⟨Z1859,Z5754,Z1859,Z1859⟩,⟨Z2667,Z7761,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z239 65),Z3883,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1242,(R Z4976 u124 124),Z1242,Z1242⟩,⟨Z2047,(R Z6586 u94 94),Z2047,Z2047⟩,Z2871⟩,⟨⟨Z611,Z4472,Z611,Z611⟩,⟨(R u26 Z1416 26),Z5253,(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u43 Z2246 43),Z7191,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3076⟩,⟨⟨Z985,(R (R Z4768 u8 8) u72 72),Z985,Z985⟩,⟨Z1595,(R Z5447 u22 22),Z1595,Z1595⟩,⟨(R u49 Z2495 49),(R Z7532 u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3368⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3733,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1152,(R (R (R Z4873 u8 8) u72 72) u124 124),Z1152,Z1152⟩,⟨Z1882,(R (R Z5811 u56 56) u124 124),Z1882,Z1882⟩,⟨(R u113 Z2714 113),(R Z7782 u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z343,(R (R Z4016 u8 8) u72 72),Z343,Z343⟩,⟨(R Z1305 u90 90),Z5011,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2089,Z6779,Z2089,Z2089⟩,Z2889⟩,⟨⟨(R u109 Z664 109),Z4534,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1433,(R Z5282 u124 124),Z1433,Z1433⟩,⟨(R u45 Z2309 45),(R Z7258 u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u62 Z3169 62)⟩,⟨⟨Z1003,(R (R Z4787 u8 8) u72 72),Z1003,Z1003⟩,⟨Z1669,(R (R (R Z5503 u22 22) u56 56) u124 124),Z1669,Z1669⟩,⟨(R u113 Z2520 113),(R Z7600 u94 94),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3794,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1173,(R (R Z4893 u8 8) u72 72),Z1173,Z1173⟩,⟨Z1943,Z5970,Z1943,Z1943⟩,⟨(R Z2784 u126 126),(R Z7810 u95 95),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u26 Z479 26),(R (R Z4048 u8 8) u72 72),(R u26 Z479 26),(R u26 Z479 26)⟩,⟨(R u26 Z1322 26),(R Z5044 u124 124),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2178,(R (R Z6848 u94 94) u95 95),Z2178,Z2178⟩,(R u26 Z2962 26)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4592,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1490,(R Z5336 u56 56),Z1490,Z1490⟩,⟨(R u109 Z2328 109),Z7429,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3262 u95 95)⟩,⟨⟨Z1025,(R (R (R Z4805 u8 8) u22 22) u72 72),Z1025,Z1025⟩,⟨Z1755,Z5653,Z1755,Z1755⟩,⟨(R u113 Z2552 113),(R Z7656 u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3633,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1067 u22 22),(R (R Z4840 u8 8) u72 72),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1833,Z5711,Z1833,Z1833⟩,⟨(R u113 Z2617 113),(R (R Z7733 u94 94) u95 95),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z194,Z3864,Z194,Z194⟩,⟨(R (R Z1223 u22 22) u56 56),(R Z4948 u56 56),(R (R Z1223 u22 22) u56 56),(R (R Z1223 u22 22) u56 56)⟩,⟨Z2017,Z6384,Z2017,Z2017⟩,Z2831⟩,⟨⟨(R u107 Z558 107),(R Z4242 u124 124),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1390,Z5225,Z1390,Z1390⟩,⟨(R u107 Z2233 107),(R (R Z7137 u94 94) u95 95),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u107 Z3045 107)⟩,⟨⟨Z959,(R (R Z4737 u8 8) u72 72),Z959,Z959⟩,⟨Z1581,(R Z5404 u56 56),Z1581,Z1581⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7478,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3684,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u70 Z1127 70),(R (R Z4860 u8 8) u72 72),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1866,Z5769,Z1866,Z1866⟩,⟨Z2677,(R (R Z7770 u94 94) u95 95),Z2677,Z2677⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(R (R Z3976 u8 8) u72 72),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨(R Z1251 u72 72),Z4996,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2051,(R Z6597 u94 94),Z2051,Z2051⟩,Z2875⟩,⟨⟨Z615,Z4492,Z615,Z615⟩,⟨Z1420,Z5260,Z1420,Z1420⟩,⟨(R u43 Z2250 43),Z7201,(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u62 (R u45 Z3108 45) 62)⟩,⟨⟨Z990,(R (R Z4773 u8 8) u72 72),Z990,Z990⟩,⟨Z1630,(R Z5456 u22 22),Z1630,Z1630⟩,⟨(R u113 Z2508 113),(R Z7536 u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3756,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1156,(R (R Z4878 u8 8) u72 72),Z1156,Z1156⟩,⟨Z1886,(R Z5829 u124 124),Z1886,Z1886⟩,⟨(R u113 Z2725 113),(R Z7786 u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4028 u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u26 Z1310 26),(R Z5018 u124 124),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R Z2099 u72 72),Z6792,(R Z2099 u72 72),(R Z2099 u72 72)⟩,Z2893⟩,⟨⟨Z724,Z4550,Z724,Z724⟩,⟨Z1456,Z5291,Z1456,Z1456⟩,⟨(R u109 Z2314 109),(R Z7262 u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u62 Z3181 62)⟩,⟨⟨Z1007,(R (R Z4791 u8 8) u72 72),Z1007,Z1007⟩,⟨(R (R (R Z1675 u80 80) u94 94) u95 95),Z5537,(R (R (R Z1675 u80 80) u94 94) u95 95),(R (R (R Z1675 u80 80) u94 94) u95 95)⟩,⟨(R u49 Z2524 49),(R Z7604 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3505⟩⟩,⟨⟨⟨Z161,Z3810,Z161,Z161⟩,⟨Z1180,(R (R (R (R Z4898 u8 8) u56 56) u72 72) u124 124),Z1180,Z1180⟩,⟨Z1960,(R Z5994 u94 94),Z1960,Z1960⟩,⟨Z2807,Z7842,Z2807,Z2807⟩⟩,⟨⟨(R u78 Z498 78),Z4080,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u26 Z1326 26),Z5050,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2201,(R Z6852 u94 94),Z2201,Z2201⟩,(R (R (R Z2995 u90 90) u124 124) u126 126)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4636 u56 56),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1515 u94 94) u95 95),(R Z5359 u56 56),(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z7442,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,(R u62 Z3267 62)⟩,⟨⟨Z1029,(R (R (R (R Z4809 u8 8) u22 22) u56 56) u72 72),Z1029,Z1029⟩,⟨Z1772,Z5662,Z1772,Z1772⟩,⟨(R u113 Z2556 113),(R Z7660 u95 95),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3651,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1072,(R (R (R Z4845 u8 8) u56 56) u72 72),Z1072,Z1072⟩,⟨Z1841,Z5731,Z1841,Z1841⟩,⟨(R Z2650 u56 56),(R Z7737 u94 94),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R u1 Z213 1),Z3874,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R (R Z1227 u8 8) u22 22) u56 56),(R Z4955 u22 22),(R (R (R Z1227 u8 8) u22 22) u56 56),(R (R (R Z1227 u8 8) u22 22) u56 56)⟩,⟨Z2029,Z6478,Z2029,Z2029⟩,Z2836⟩,⟨⟨(R u16 Z582 16),Z4292,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1401,Z5230,Z1401,Z1401⟩,⟨(R u107 Z2238 107),(R Z7141 u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3063⟩,⟨⟨Z968,(R (R Z4742 u8 8) u72 72),Z968,Z968⟩,⟨Z1585,(R (R Z5412 u56 56) u124 124),Z1585,Z1585⟩,⟨Z2456,(R Z7503 u94 94),Z2456,Z2456⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3708,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1134,(R (R (R Z4864 u8 8) u56 56) u72 72),Z1134,Z1134⟩,⟨Z1873,Z5782,Z1873,Z1873⟩,⟨(R u49 Z2682 49),(R (R Z7774 u94 94) u95 95),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z315,(R (R (R Z3992 u8 8) u22 22) u72 72),Z315,Z315⟩,⟨(R u26 Z1258 26),Z5001,(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2076,(R Z6622 u95 95),Z2076,Z2076⟩,Z2880⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4500 u56 56),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u26 Z1425 26),Z5267,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u107 Z2272 107),Z7236,(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u45 Z3121 45)⟩,⟨⟨Z994,(R (R Z4777 u8 8) u72 72),Z994,Z994⟩,⟨Z1634,(R Z5463 u22 22),Z1634,Z1634⟩,⟨(R u113 Z2512 113),Z7559,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3761,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1160,(R (R Z4883 u8 8) u72 72),Z1160,Z1160⟩,⟨Z1890,Z5856,Z1890,Z1890⟩,⟨(R (R Z2757 u22 22) u56 56),(R Z7790 u94 94),(R (R Z2757 u22 22) u56 56),(R (R Z2757 u22 22) u56 56)⟩⟩,⟨⟨(R Z351 u72 72),(R (R Z4032 u8 8) u72 72),(R Z351 u72 72),(R Z351 u72 72)⟩,⟨(R u26 Z1314 26),(R Z5026 u124 124),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6809 u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u113 Z2934 113)⟩,⟨⟨(R (R Z773 u80 80) u95 95),Z4562,(R (R Z773 u80 80) u95 95),(R (R Z773 u80 80) u95 95)⟩,⟨(R Z1464 u124 124),(R Z5300 u124 124),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2320 109),Z7282,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3220⟩,⟨⟨Z1017,(R (R (R Z4795 u8 8) u56 56) u72 72),Z1017,Z1017⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5548 u124 124),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2528 49),(R Z7644 u95 95),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3521⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3817,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1187,Z4923,Z1187,Z1187⟩,⟨(R Z1969 u6 6),(R Z6134 u94 94),(R Z1969 u6 6),(R Z1969 u6 6)⟩,(R Z2811 u56 56)⟩,⟨⟨Z512,(R Z4109 u124 124),Z512,Z512⟩,⟨(R u26 Z1333 26),Z5196,(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨Z2206,(R Z6861 u95 95),Z2206,Z2206⟩,Z2999⟩,⟨⟨Z922,Z4690,Z922,Z922⟩,⟨(R u26 Z1520 26),Z5368,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u109 Z2356 109),Z7449,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3274⟩,⟨⟨Z1033,(R (R Z4815 u8 8) u72 72),Z1033,Z1033⟩,⟨Z1779,Z5675,Z1779,Z1779⟩,⟨(R u49 Z2576 49),Z7671,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3656,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1083,(R (R Z4850 u8 8) u72 72),Z1083,Z1083⟩,⟨Z1851,(R Z5743 u56 56),Z1851,Z1851⟩,⟨(R Z2654 u56 56),(R Z7744 u95 95),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3879,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1234,(R (R Z4963 u22 22) u124 124),Z1234,Z1234⟩,⟨Z2041,(R Z6574 u94 94),Z2041,Z2041⟩,Z2867⟩,⟨⟨Z599,Z4374,Z599,Z599⟩,⟨(R Z1411 u95 95),Z5249,(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨Z2242,(R Z7150 u95 95),Z2242,Z2242⟩,Z3071⟩,⟨⟨Z979,(R (R Z4746 u8 8) u72 72),Z979,Z979⟩,⟨Z1589,(R Z5425 u22 22),Z1589,Z1589⟩,⟨(R Z2485 u80 80),(R Z7522 u94 94),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3351⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3715,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1148,(R (R Z4869 u8 8) u72 72),Z1148,Z1148⟩,⟨Z1878,(R Z5792 u56 56),Z1878,Z1878⟩,⟨(R u49 Z2700 49),(R Z7778 u94 94),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z4006 u8 8) u72 72),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1299,Z5006,Z1299,Z1299⟩,⟨Z2081,(R Z6739 u94 94),Z2081,Z2081⟩,Z2885⟩,⟨⟨(R u109 Z657 109),Z4514,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u26 Z1429 26),(R Z5273 u56 56),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R u45 Z2297 45),Z7247,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u109 Z3150 109)⟩,⟨⟨Z999,(R (R (R Z4781 u8 8) u72 72) u124 124),Z999,Z999⟩,⟨(R u16 Z1642 16),(R (R Z5496 u22 22) u124 124),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u113 Z2516 113),Z7596,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3767,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1164,(R (R Z4888 u8 8) u72 72),Z1164,Z1164⟩,⟨(R u109 Z1918 109),(R (R Z5863 u56 56) u124 124),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2773,(R Z7794 u94 94),Z2773,Z2773⟩⟩,⟨⟨Z455,(R (R (R Z4036 u8 8) u56 56) u72 72),Z455,Z455⟩,⟨(R u26 Z1318 26),(R Z5033 u124 124),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2155,(R Z6830 u94 94),Z2155,Z2155⟩,(R u62 (R u26 Z2953 26) 62)⟩,⟨⟨(R u16 Z783 16),(R Z4576 u56 56),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1468,Z5306,Z1468,Z1468⟩,⟨(R u109 Z2324 109),Z7406,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3242⟩,⟨⟨Z1021,(R (R (R Z4801 u8 8) u22 22) u72 72),Z1021,Z1021⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5578 u124 124),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2532 49),(R (R Z7652 u94 94) u95 95),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3545⟩⟩,⟨⟨⟨Z177,Z3825,Z177,Z177⟩,⟨(R Z1196 u95 95),Z4929,(R Z1196 u95 95),(R Z1196 u95 95)⟩,⟨(R u70 Z1982 70),Z6304,(R u70 Z1982 70),(R u70 Z1982 70)⟩,Z2817⟩,⟨⟨(R u107 Z542 107),(R Z4196 u22 22),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1369,(R Z5205 u124 124),Z1369,Z1369⟩,⟨(R u43 Z2222 43),(R Z7086 u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u43 Z3009 43)⟩,⟨⟨(R Z933 u90 90),(R Z4698 u124 124),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1573,Z5375,Z1573,Z1573⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z7454 u94 94),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3283⟩,⟨⟨Z1037,(R (R Z4819 u8 8) u72 72),Z1037,Z1037⟩,⟨(R u43 Z1789 43),Z5693,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2590 49),Z7695,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3619,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1063 u22 22),(R (R Z4825 u8 8) u72 72),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨(R u107 Z1827 107),Z5701,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2605 113),(R Z7708 u95 95),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3860,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1201,Z4940,Z1201,Z1201⟩,⟨Z1996,Z6356,Z1996,Z1996⟩,Z2822⟩,⟨⟨(R u107 Z554 107),Z4234,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1385,(R (R Z5218 u22 22) u56 56),Z1385,Z1385⟩,⟨(R u107 Z2228 107),Z7130,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u107 Z3041 107)⟩,⟨⟨Z945,(R (R Z4734 u8 8) u72 72),Z945,Z945⟩,⟨Z1578,Z5392,Z1578,Z1578⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7459 u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3677,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1094,(R (R (R Z4856 u8 8) u72 72) u124 124),Z1094,Z1094⟩,⟨Z1862,Z5756,Z1862,Z1862⟩,⟨Z2673,Z7764,Z2673,Z2673⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3884,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1245,Z4991,Z1245,Z1245⟩,⟨Z2048,(R Z6588 u94 94),Z2048,Z2048⟩,Z2872⟩,⟨⟨(R Z612 u80 80),Z4474,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u26 Z1417 26),Z5257,(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u43 Z2247 43),Z7192,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3077⟩,⟨⟨Z986,(R (R (R Z4769 u8 8) u22 22) u72 72),Z986,Z986⟩,⟨Z1625,(R Z5448 u22 22),Z1625,Z1625⟩,⟨(R u49 Z2505 49),(R Z7533 u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3382⟩⟩,⟨⟨⟨Z88,Z3735,Z88,Z88⟩,⟨Z1153,(R (R Z4875 u8 8) u72 72),Z1153,Z1153⟩,⟨Z1883,(R Z5813 u56 56),Z1883,Z1883⟩,⟨(R u113 Z2718 113),(R Z7783 u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z344,(R (R Z4020 u8 8) u72 72),Z344,Z344⟩,⟨Z1306,Z5012,Z1306,Z1306⟩,⟨Z2092,Z6781,Z2092,Z2092⟩,Z2890⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z4536,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1444,Z5284,Z1444,Z1444⟩,⟨(R u45 Z2311 45),(R Z7259 u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u62 Z3173 62)⟩,⟨⟨Z1004,(R (R Z4788 u8 8) u72 72),Z1004,Z1004⟩,⟨(R (R (R Z1672 u80 80) u94 94) u95 95),(R (R Z5505 u22 22) u56 56),(R (R (R Z1672 u80 80) u94 94) u95 95),(R (R (R Z1672 u80 80) u94 94) u95 95)⟩,⟨(R u113 Z2521 113),(R Z7601 u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3795,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1175,(R (R (R Z4894 u8 8) u56 56) u72 72),Z1175,Z1175⟩,⟨Z1944,Z5972,Z1944,Z1944⟩,⟨(R Z2785 u126 126),(R Z7817 u95 95),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u78 Z486 78),Z4054,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u26 Z1323 26),Z5046,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2179,(R Z6849 u94 94),Z2179,Z2179⟩,(R u62 (R u26 Z2965 26) 62)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4608 u56 56),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1510,Z5339,Z1510,Z1510⟩,⟨Z2329,Z7433,Z2329,Z2329⟩,(R Z3263 u95 95)⟩,⟨⟨Z1026,(R (R (R Z4806 u8 8) u22 22) u72 72),Z1026,Z1026⟩,⟨Z1756,Z5654,Z1756,Z1756⟩,⟨(R u113 Z2553 113),(R Z7657 u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3635,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1068,(R (R Z4841 u8 8) u72 72),Z1068,Z1068⟩,⟨Z1837,(R Z5713 u56 56),Z1837,Z1837⟩,⟨Z2626,(R Z7734 u94 94),Z2626,Z2626⟩⟩,⟨⟨(R u1 Z206 1),Z3866,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R (R Z1224 u8 8) u22 22) u56 56),(R Z4949 u124 124),(R (R (R Z1224 u8 8) u22 22) u56 56),(R (R (R Z1224 u8 8) u22 22) u56 56)⟩,⟨Z2018,(R Z6458 u94 94),Z2018,Z2018⟩,Z2833⟩,⟨⟨Z559,Z4250,Z559,Z559⟩,⟨Z1394,Z5226,Z1394,Z1394⟩,⟨(R u107 Z2234 107),(R Z7138 u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R Z3047 u124 124)⟩,⟨⟨Z960,(R (R Z4739 u8 8) u72 72),Z960,Z960⟩,⟨Z1582,(R Z5408 u56 56),Z1582,Z1582⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7484,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3688,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1128,(R (R Z4861 u8 8) u72 72),Z1128,Z1128⟩,⟨Z1867,(R Z5776 u124 124),Z1867,Z1867⟩,⟨(R Z2678 u124 124),(R (R Z7771 u94 94) u95 95),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),(R (R Z3982 u8 8) u72 72),(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨(R Z1252 u72 72),Z4997,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2054,(R Z6598 u94 94),Z2054,Z2054⟩,Z2876⟩,⟨⟨(R Z616 u80 80),Z4494,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1422,Z5262,Z1422,Z1422⟩,⟨(R u43 Z2252 43),(R Z7206 u94 94),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u62 (R u45 Z3113 45) 62)⟩,⟨⟨Z991,(R (R Z4774 u8 8) u72 72),Z991,Z991⟩,⟨(R u16 Z1631 16),(R Z5459 u22 22),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u113 Z2509 113),(R Z7537 u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3758,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1157,(R (R (R Z4879 u8 8) u56 56) u72 72),Z1157,Z1157⟩,⟨Z1887,Z5831,Z1887,Z1887⟩,⟨(R u113 Z2726 113),(R Z7787 u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z348 u72 72),(R (R Z4029 u8 8) u72 72),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u26 Z1311 26),Z5021,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R Z2100 u72 72),Z6794,(R Z2100 u72 72),(R Z2100 u72 72)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u16 Z727 16),Z4554,(R u16 Z727 16),(R u16 Z727 16)⟩,⟨(R (R Z1461 u90 90) u124 124),Z5293,(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u109 Z2315 109),(R Z7263 u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u62 Z3183 62)⟩,⟨⟨Z1008,(R (R Z4792 u8 8) u72 72),Z1008,Z1008⟩,⟨(R (R Z1676 u80 80) u95 95),Z5542,(R (R Z1676 u80 80) u95 95),(R (R Z1676 u80 80) u95 95)⟩,⟨(R u49 Z2525 49),(R Z7608 u95 95),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3506⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3811,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1181,(R (R (R Z4900 u8 8) u56 56) u72 72),Z1181,Z1181⟩,⟨Z1964,Z6010,Z1964,Z1964⟩,⟨(R Z2808 u56 56),Z7845,(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨Z500,Z4102,Z500,Z500⟩,⟨(R u26 Z1327 26),(R Z5053 u56 56),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2202,(R Z6853 u94 94),Z2202,Z2202⟩,(R (R Z2996 u90 90) u124 124)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4648,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1516 u94 94) u95 95),(R Z5360 u124 124),(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,⟨(R u45 Z2334 45),Z7443,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u62 Z3268 62)⟩,⟨⟨Z1030,(R (R (R (R Z4810 u8 8) u22 22) u72 72) u124 124),Z1030,Z1030⟩,⟨Z1774,Z5667,Z1774,Z1774⟩,⟨(R u113 Z2557 113),(R Z7661 u95 95),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3652,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1076,(R (R (R Z4846 u8 8) u72 72) u124 124),Z1076,Z1076⟩,⟨Z1847,Z5738,Z1847,Z1847⟩,⟨(R Z2651 u56 56),(R Z7738 u94 94),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R Z218 u6 6),Z3875,(R Z218 u6 6),(R Z218 u6 6)⟩,⟨Z1229,(R Z4958 u22 22),Z1229,Z1229⟩,⟨Z2032,Z6486,Z2032,Z2032⟩,Z2837⟩,⟨⟨Z589,(R Z4304 u124 124),Z589,Z589⟩,⟨(R Z1407 u95 95),(R Z5232 u124 124),(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨(R u107 Z2239 107),(R Z7142 u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3065⟩,⟨⟨Z969,(R (R Z4743 u8 8) u72 72),Z969,Z969⟩,⟨Z1586,(R Z5414 u56 56),Z1586,Z1586⟩,⟨Z2482,Z7507,Z2482,Z2482⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3710,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u70 Z1137 70),(R (R (R Z4865 u8 8) u72 72) u124 124),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1875,(R (R Z5783 u56 56) u124 124),Z1875,Z1875⟩,⟨(R u49 Z2687 49),(R (R Z7775 u94 94) u95 95),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z318,(R (R Z3996 u8 8) u72 72),Z318,Z318⟩,⟨Z1292,Z5003,Z1292,Z1292⟩,⟨Z2077,(R Z6624 u95 95),Z2077,Z2077⟩,Z2882⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4502 u124 124),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u26 Z1426 26),Z5268,(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u107 Z2273 107),Z7238,(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u109 Z3143 109)⟩,⟨⟨Z995,(R (R Z4778 u8 8) u72 72),Z995,Z995⟩,⟨(R u16 Z1635 16),(R (R Z5477 u22 22) u56 56),(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨(R u113 Z2513 113),(R Z7569 u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3762,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1161,(R (R Z4884 u8 8) u72 72),Z1161,Z1161⟩,⟨(R u45 Z1892 45),(R (R Z5857 u56 56) u124 124),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2763,(R Z7791 u94 94),Z2763,Z2763⟩⟩,⟨⟨Z406,(R (R (R Z4033 u8 8) u56 56) u72 72),Z406,Z406⟩,⟨(R u26 Z1315 26),Z5030,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6820 u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u113 Z2937 113)⟩,⟨⟨(R (R Z774 u80 80) u95 95),Z4564,(R (R Z774 u80 80) u95 95),(R (R Z774 u80 80) u95 95)⟩,⟨(R (R Z1465 u90 90) u124 124),Z5302,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u109 Z2321 109),Z7292,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3232⟩,⟨⟨Z1018,(R (R (R Z4796 u8 8) u72 72) u124 124),Z1018,Z1018⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5558,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2529 49),Z7648,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3524⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3818,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1190,Z4925,Z1190,Z1190⟩,⟨(R u70 Z1973 70),Z6162,(R u70 Z1973 70),(R u70 Z1973 70)⟩,(R Z2812 u56 56)⟩,⟨⟨(R u43 Z519 43),(R Z4110 u124 124),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1360,Z5197,Z1360,Z1360⟩,⟨(R u43 Z2211 43),Z6883,(R u43 Z2211 43),(R u43 Z2211 43)⟩,(R u43 Z3002 43)⟩,⟨⟨(R Z930 u90 90),Z4692,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u62 Z1523 62),(R Z5369 u56 56),(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u109 Z2357 109),Z7451,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u62 Z3276 62)⟩,⟨⟨Z1034,(R (R Z4816 u8 8) u72 72),Z1034,Z1034⟩,⟨Z1780,(R Z5676 u56 56),Z1780,Z1780⟩,⟨(R u49 Z2577 49),Z7680,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3668,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1089,(R (R Z4851 u8 8) u72 72),Z1089,Z1089⟩,⟨Z1853,(R Z5744 u124 124),Z1853,Z1853⟩,⟨Z2660,(R Z7746 u95 95),Z2660,Z2660⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3880,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1236,(R Z4965 u22 22),Z1236,Z1236⟩,⟨Z2043,(R Z6578 u94 94),Z2043,Z2043⟩,Z2868⟩,⟨⟨Z605,Z4402,Z605,Z605⟩,⟨(R Z1412 u95 95),Z5250,(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u43 Z2243 43),Z7156,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3073⟩,⟨⟨Z980,(R (R (R Z4747 u8 8) u56 56) u72 72),Z980,Z980⟩,⟨Z1590,(R Z5443 u22 22),Z1590,Z1590⟩,⟨(R Z2486 u80 80),(R Z7523 u95 95),(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3353⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3716,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1149,(R (R Z4870 u8 8) u72 72),Z1149,Z1149⟩,⟨Z1879,Z5802,Z1879,Z1879⟩,⟨(R u113 Z2708 113),(R Z7779 u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z340,(R (R Z4008 u8 8) u72 72),Z340,Z340⟩,⟨(R Z1301 u90 90),Z5007,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2083,(R Z6740 u95 95),Z2083,Z2083⟩,Z2886⟩,⟨⟨(R u109 Z659 109),Z4516,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1430,Z5276,Z1430,Z1430⟩,⟨(R u45 Z2300 45),(R Z7248 u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u109 Z3151 109)⟩,⟨⟨Z1000,(R (R Z4783 u8 8) u72 72),Z1000,Z1000⟩,⟨Z1643,(R (R Z5499 u22 22) u56 56),Z1643,Z1643⟩,⟨(R u113 Z2517 113),(R (R Z7597 u94 94) u95 95),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3773,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1165,(R (R Z4889 u8 8) u72 72),Z1165,Z1165⟩,⟨(R u109 Z1930 109),(R Z5865 u56 56),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2776,(R Z7795 u94 94),Z2776,Z2776⟩⟩,⟨⟨Z459,(R (R (R Z4038 u8 8) u72 72) u124 124),Z459,Z459⟩,⟨(R u26 Z1319 26),Z5036,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2175,(R Z6839 u94 94),Z2175,Z2175⟩,(R u26 Z2956 26)⟩,⟨⟨(R u16 Z784 16),(R Z4580 u124 124),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1471,(R Z5309 u56 56),Z1471,Z1471⟩,⟨(R u109 Z2325 109),Z7410,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3258⟩,⟨⟨Z1022,(R (R (R Z4802 u8 8) u22 22) u72 72),Z1022,Z1022⟩,⟨Z1731,Z5580,Z1731,Z1731⟩,⟨(R u113 Z2549 113),(R Z7653 u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3546⟩⟩,⟨⟨⟨Z182,Z3830,Z182,Z182⟩,⟨Z1197,Z4931,Z1197,Z1197⟩,⟨(R u70 Z1984 70),(R Z6314 u94 94),(R u70 Z1984 70),(R u70 Z1984 70)⟩,Z2818⟩,⟨⟨(R u107 Z545 107),Z4210,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1377,Z5207,Z1377,Z1377⟩,⟨(R u43 Z2224 43),(R Z7098 u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u43 Z3015 43)⟩,⟨⟨(R Z934 u90 90),(R Z4700 u124 124),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1574,Z5376,Z1574,Z1574⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z7455 u94 94),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3298⟩,⟨⟨Z1038,(R (R Z4820 u8 8) u72 72),Z1038,Z1038⟩,⟨Z1807,(R Z5694 u56 56),Z1807,Z1807⟩,⟨(R u49 Z2591 49),(R (R Z7697 u94 94) u95 95),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3596⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29656 ok29656)
