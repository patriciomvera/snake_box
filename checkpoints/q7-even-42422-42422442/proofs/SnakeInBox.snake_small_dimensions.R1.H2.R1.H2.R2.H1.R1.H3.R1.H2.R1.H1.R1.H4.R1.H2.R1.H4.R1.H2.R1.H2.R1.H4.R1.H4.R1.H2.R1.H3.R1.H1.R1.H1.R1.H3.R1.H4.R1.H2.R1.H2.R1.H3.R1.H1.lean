import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
private def s29396 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 33538124849165) (lf 9371954888128416448552) (lf 33538124849165) (lf 33538124849165)) (node (lf 7315529741) (lf 16376291444) (lf 7315529741) (lf 7315529741)) (node (lf 8523735147) (lf 7010555472807673069606) (lf 8523735147) (lf 8523735147))) (node (node (lf 10403045515) (lf 864785697394393132) (lf 10403045515) (lf 10403045515)) (node (lf 16308936883) (lf 9150539929242110165056) (lf 16308936883) (lf 16308936883)) (node (lf 1777875) (lf 738667308729532428) (lf 1777875) (lf 1777875)) (node (lf 136905641320661) (lf 1098979471933276216) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 4093861909) (lf 136350046027806) (lf 4093861909) (lf 4093861909)) (node (lf 8120705081) (lf 1044951121422778380) (lf 8120705081) (lf 8120705081)) (node (lf 2089183) (lf 1062937482922655764) (lf 2089183) (lf 2089183)) (lf 1711436586065756268)) (node (node (lf 22542605918217) (lf 139654083887216) (lf 22542605918217) (lf 22542605918217)) (node (lf 565315) (lf 1044957720505810986) (lf 565315) (lf 565315)) (node (lf 66528037642281) (lf 1062950677867495480) (lf 66528037642281) (lf 66528037642281)) (lf 3359031))) (node (node (node (lf 1089541) (lf 13087522846) (lf 1089541) (lf 1089541)) (node (lf 1062946280693907596) (lf 8265006130714777223212) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 131405532684431) (lf 738665109706276872) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129856946281) (lf 8707908129171172032550) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5301854223) (lf 1116991674574110772) (lf 5301854223) (lf 5301854223)) (node (lf 64325524332597) (lf 9372081009808703979598) (lf 64325524332597) (lf 64325524332597)) (node (lf 8120901717) (lf 792710504258076684) (lf 8120901717) (lf 8120901717)) (node (lf 9150688575524852891828) (lf 15570108476) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 105014166282383) (lf 109962706092076) (lf 105014166282383) (lf 105014166282383)) (node (lf 12013887643) (lf 950367283044712462) (lf 12013887643) (lf 12013887643)) (node (lf 1925349) (lf 8707655917696434176020) (lf 1925349) (lf 1925349)) (lf 14093884494345342271550)) (node (node (lf 57727649128457) (lf 8264916051025648255006) (lf 57727649128457) (lf 57727649128457)) (node (lf 1026937276495052932) (lf 14161412144) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 132506789388457) (lf 15839002732) (lf 132506789388457) (lf 132506789388457)) (lf 3293511))) (node (node (node (lf 13221666949) (lf 16107044899) (lf 13221666949) (lf 13221666949)) (node (lf 4228210703) (lf 9150593961442522431532) (lf 4228210703) (lf 4228210703)) (node (lf 123709085573321) (lf 8560090965708674318344) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507192074417) (lf 129753781469226) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 172051) (lf 1135017070347386952) (lf 172051) (lf 172051)) (node (lf 134702591025301) (lf 950336496316022792) (lf 134702591025301) (lf 134702591025301)) (node (lf 680011) (lf 8560145011103226118156) (lf 680011) (lf 680011)) (node (lf 13872496543863466033208) (lf 129756331606096) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1368227) (lf 109964048269376) (lf 1368227) (lf 1368227)) (node (lf 1564735) (lf 122606956314666) (lf 1564735) (lf 1564735)) (node (lf 7315693605) (lf 107762072190996) (lf 7315693605) (lf 7315693605)) (lf 3326217)) (node (node (lf 128104447385737) (lf 8265096195010743402526) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535120437257) (lf 122608297689148) (lf 44535120437257) (lf 44535120437257)) (node (lf 16846266603) (lf 6789194542823244169252) (lf 16846266603) (lf 16846266603)) (lf 3490135))) (node (node (node (lf 7305658333200028598407) (lf 1008893184392323102) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 35737416605737) (lf 8855392017465150701620) (lf 35737416605737) (lf 35737416605737)) (node (lf 12544308436063486623812) (lf 666609714691473420) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16846315699) (lf 104465416306736) (lf 16846315699) (lf 16846315699))) (node (node (lf 86871553228934) (lf 1117024662070427760) (lf 86871553228934) (lf 86871553228934)) (node (lf 1396180759832051750) (lf 14161084424) (lf 1396180759832051750) (lf 1396180759832051750)) (node (lf 2056403) (lf 747675607495917582) (lf 2056403) (lf 2056403)) (lf 8389615723)) (node (node (lf 8412526040113757855906) (lf 123159127523406) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1581121) (lf 1071979317867429924) (lf 1581121) (lf 1581121)) (node (lf 7047274567) (lf 91270203015206) (lf 7047274567) (lf 7047274567)) (lf 3522847)) (node (node (lf 26941055131685) (lf 8264952085320225423400) (lf 26941055131685) (lf 26941055131685)) (node (lf 8560262142083443769540) (lf 1062972120760156228) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132507057873069) (lf 8707691955289546227748) (lf 132507057873069) (lf 132507057873069)) (lf 3342697)))) (node (node (node (node (lf 1335429) (lf 3416479) (lf 1335429) (lf 1335429)) (node (lf 97318390292645) (lf 7084360466799689891884) (lf 97318390292645) (lf 97318390292645)) (node (lf 1495254455284219916) (lf 6051162634893771505672) (lf 1495254455284219916) (lf 1495254455284219916)) (node (lf 140203907735783) (lf 8560090982201348735014) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 13624500363) (lf 1135014320024813612) (lf 13624500363) (lf 13624500363)) (node (lf 33538930286643) (lf 9371954901322555981888) (lf 33538930286643) (lf 33538930286643)) (node (lf 1777815) (lf 9002749775282748817420) (lf 1777815) (lf 1777815)) (node (lf 139104933028069) (lf 129754720993336) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 156134677889044) (lf 98967321215016) (lf 156134677889044) (lf 156134677889044)) (node (lf 136901614280873) (lf 1098994316951322636) (lf 136901614280873) (lf 136901614280873)) (node (lf 1585320401457315920) (lf 738671706776043540) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 139104664527069)) (node (node (lf 57727649128487) (lf 7084306415907579953182) (lf 57727649128487) (lf 57727649128487)) (node (lf 1630403) (lf 950360688256548912) (lf 1630403) (lf 1630403)) (node (lf 108807456308923179341512744) (lf 127554087092284) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3244349))) (node (node (node (lf 2483134469) (lf 12080021539) (lf 2483134469) (lf 2483134469)) (node (lf 4228259883) (lf 8265042159511796252716) (lf 4228259883) (lf 4228259883)) (node (lf 8781650092566125265038) (lf 90169080578056) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129856913457) (lf 6789194546121779052586) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 927828394254614662) (lf 954870336271843392) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 33538661720085) (lf 9371954912317672259668) (lf 33538661720085) (lf 33538661720085)) (node (lf 794713) (lf 8707655913298387664908) (lf 794713) (lf 794713)) (node (lf 8523817079) (lf 15972810812) (lf 8523817079) (lf 8523817079))) (node (node (lf 8191210140627843072142) (lf 131952938975276) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 137451705614490) (lf 1098994317085540366) (lf 137451705614490) (lf 137451705614490)) (node (lf 1990887) (lf 97866467393556) (lf 1990887) (lf 1990887)) (lf 1148555359906676926)) (node (node (lf 92919941079177) (lf 9371720695450234617886) (lf 92919941079177) (lf 92919941079177)) (node (lf 4899528711) (lf 14161428530) (lf 4899528711) (lf 4899528711)) (node (lf 136905372803273) (lf 6789149506826970382372) (lf 136905372803273) (lf 136905372803273)) (lf 3457357))) (node (node (node (lf 1006706695) (lf 16912769148) (lf 1006706695) (lf 1006706695)) (node (lf 7449600039) (lf 9298239971626505338924) (lf 7449600039) (lf 7449600039)) (node (lf 123159329751240) (lf 101164197019656) (lf 123159329751240) (lf 123159329751240)) (node (lf 132507057660081) (lf 828759092486406192) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5704687637) (lf 1117009268907638868) (lf 5704687637) (lf 5704687637)) (node (lf 1098979476296319124) (lf 1004393985495842824) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 614427) (lf 8707800028486463782924) (lf 614427) (lf 614427)) (node (lf 136905775456441) (lf 130857453863016) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 88253503491431971867082756) (lf 131954281152576) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362592287) (lf 129756533358700) (lf 4362592287) (lf 4362592287)) (node (lf 15906709733) (lf 130851816718356) (lf 15906709733) (lf 15906709733)) (lf 3473689)) (node (node (lf 128105521160329) (lf 9371900839435329765406) (lf 128105521160329) (lf 128105521160329)) (node (lf 99135754527527676485877828) (lf 130856849883196) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040943819) (lf 8560081973902582349860) (lf 16040943819) (lf 16040943819)) (lf 3318163))) (node (node (node (lf 110512261111943) (lf 1116999920575774750) (lf 110512261111943) (lf 110512261111943)) (node (lf 106114751766697) (lf 8855446060660679245876) (lf 106114751766697) (lf 106114751766697)) (node (lf 134704470204565) (lf 738678309214519308) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727329415221) (lf 127555160834096) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 153937533927444) (lf 1144046259834699888) (lf 153937533927444) (lf 153937533927444)) (node (lf 8120639541) (lf 950340894631034892) (lf 8120639541) (lf 8120639541)) (node (lf 2056347) (lf 101164599672846) (lf 2056347) (lf 2056347)) (lf 16980599027)) (node (node (lf 1368103) (lf 139651802185806) (lf 1368103) (lf 1368103)) (node (lf 1441187619047702576) (lf 1004399485067329574) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16577798375) (lf 882798996190953514) (lf 16577798375) (lf 16577798375)) (lf 3309861)) (node (node (lf 33538124898341) (lf 7822284270745919422504) (lf 33538124898341) (lf 33538124898341)) (node (lf 8560262142083443769480) (lf 1062965524495695952) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 139104396091565) (lf 1062939679261163556) (lf 139104396091565) (lf 139104396091565)) (lf 3482023)))) (node (node (node (node (lf 1335431) (lf 3383707) (lf 1335431) (lf 1335431)) (node (lf 130303739125925) (lf 8264952087519248678956) (lf 130303739125925) (lf 130303739125925)) (node (lf 100949364644900102929465414) (lf 792721504474628104) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 140203773452495) (lf 8560118003799113007142) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 368653) (lf 878307492533633076) (lf 368653) (lf 368653)) (node (lf 33538661834789) (lf 9298276011418640646208) (lf 33538661834789) (lf 33538661834789)) (node (lf 1827015) (lf 91268860657676) (lf 1827015) (lf 1827015)) (node (lf 136905641205941) (lf 1062957271447273532) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1288081172555055118) (lf 116559507521576) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 136352328261812) (lf 122606285078542) (lf 136352328261812) (lf 136352328261812)) (node (lf 1013431976714764496) (lf 7231871355800711905300) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 139105000063196)) (node (node (lf 31339370061861) (lf 8855193846986918133790) (lf 31339370061861) (lf 31339370061861)) (node (lf 97926681115941660810297348) (lf 950367285326413872) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 136905372803303) (lf 12751994942) (lf 136905372803303) (lf 136905372803303)) (lf 3408193))) (node (node (node (lf 9463472261) (lf 13087801408) (lf 9463472261) (lf 9463472261)) (node (lf 3288653839) (lf 9371846803936382615596) (lf 3288653839) (lf 3288653839)) (node (lf 6510223439) (lf 747672308961034248) (lf 6510223439) (lf 6510223439)) (node (lf 62129454063665) (lf 8707691958588081111082) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 927828394254614662) (lf 1080971125838446656) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 101716973740197) (lf 9372026976508780085344) (lf 101716973740197) (lf 101716973740197)) (node (lf 15101272277) (lf 8707691942095406694412) (lf 15101272277) (lf 15101272277)) (node (lf 17114800375) (lf 127556100358206) (lf 17114800375) (lf 17114800375))) (node (node (lf 15033704606) (lf 105565196386356) (lf 15033704606) (lf 15033704606)) (node (lf 4362575925) (lf 950357387842568212) (lf 4362575925) (lf 4362575925)) (node (lf 1925283) (lf 101165002326036) (lf 1925283) (lf 1925283)) (lf 3285391)) (node (node (lf 128104984289447) (lf 9150395795362336374814) (lf 128104984289447) (lf 128104984289447)) (node (lf 13490512007) (lf 1044957721445335096) (lf 13490512007) (lf 13490512007)) (node (lf 9150666052579048063176) (lf 8707610890496253411364) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3375445))) (node (node (node (lf 10134560903) (lf 756691601501478942) (lf 10134560903) (lf 10134560903)) (node (lf 11142328850567661961254) (lf 7822284277342989189172) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 131956429430984) (lf 129751499767816) (lf 131956429430984) (lf 131956429430984)) (node (lf 1085498367919390896) (lf 8707691961886615994416) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 98966046916740) (lf 1080987063388209219) (lf 98966046916740) (lf 98966046916740)) (node (lf 3825623079) (lf 116007604027400) (lf 3825623079) (lf 3825623079)) (node (lf 1810643) (lf 129751768203276) (lf 1810643) (lf 1810643)) (lf 1121531563521933528)) (node (node (lf 99517413531813) (lf 113263120072776) (lf 99517413531813) (lf 99517413531813)) (node (lf 1040447) (lf 1826976) (lf 1040447) (lf 1040447)) (node (lf 16443613413) (lf 90170691387428) (lf 16443613413) (lf 16443613413)) (lf 3391773)) (node (node (lf 8560118005452542083208) (lf 9371954882630858309662) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 114912455614601) (lf 778300) (lf 114912455614601) (lf 114912455614601)) (node (lf 9224444023324234301610) (lf 6789203550022498926628) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3473761))) (node (node (node (lf 900812293645844612) (lf 1135014319085289502) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 105564995944616) (lf 9298239976024551850036) (lf 105564995944616) (lf 105564995944616)) (node (lf 9002984002601856041108) (lf 882793497290637324) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 66528306045013) (lf 134152230699056) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 253979) (lf 94568603549726) (lf 253979) (lf 253979)) (node (lf 466985) (lf 950356287794053132) (lf 466985) (lf 466985)) (node (lf 16980353237) (lf 130851414065166) (lf 16980353237) (lf 16980353237)) (lf 17114816747)) (node (node (lf 92370185240710) (lf 138552693194836) (lf 92370185240710) (lf 92370185240710)) (node (lf 106115691389089) (lf 1044957720237375526) (lf 106115691389089) (lf 106115691389089)) (node (lf 16040911047) (lf 1044931881311469616) (lf 16040911047) (lf 16040911047)) (lf 3244337)) (node (node (lf 59927477723179) (lf 9298023796645367906344) (lf 59927477723179) (lf 59927477723179)) (node (lf 5302214667) (lf 15570985064) (lf 5302214667) (lf 5302214667)) (node (lf 1080994218402152620) (lf 8781695104366632828964) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3342709)))) (node (node (node (node (lf 1597579) (lf 3506559) (lf 1597579) (lf 1597579)) (node (lf 130304007577741) (lf 9371756731943835041836) (lf 130304007577741) (lf 130304007577741)) (node (lf 131405666967755) (lf 1062937482117349384) (lf 131405666967755) (lf 131405666967755)) (node (lf 1144046262788374734) (lf 11140562982) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 11543879818) (lf 1008905279020490804) (lf 11543879818) (lf 11543879818)) (node (lf 64324987412517) (lf 8855365006862502707272) (lf 64324987412517) (lf 64324987412517)) (node (lf 9076798002143725928598) (lf 7674611223571009454092) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 139104664330421) (lf 1071971067906097212) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 88521357615247) (lf 138549740404776) (lf 88521357615247) (lf 88521357615247)) (node (lf 12819259563) (lf 1004399483456716814) (lf 12819259563) (lf 12819259563)) (node (lf 1013431976446263456) (lf 6567833605142233874452) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 69827243663423)) (node (node (lf 57728185999397) (lf 6641602572536254922782) (lf 57728185999397) (lf 57728185999397)) (node (lf 1026937276696404162) (lf 1071972721602969648) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 136904835915945) (lf 1062963872007028816) (lf 136904835915945) (lf 136904835915945)) (lf 3547567))) (node (node (node (lf 10000375941) (lf 14228414548) (lf 10000375941) (lf 10000375941)) (node (lf 7449485327) (lf 9150539918246993887276) (lf 7449485327) (lf 7449485327)) (node (lf 6510223433) (lf 93467615510536) (lf 6510223433) (lf 6510223433)) (node (lf 132507192107241) (lf 11408998442) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10403094675) (lf 1135014321366990912) (lf 10403094675) (lf 10403094675)) (node (lf 134702322573477) (lf 9298276037806919712880) (lf 134702322573477) (lf 134702322573477)) (node (lf 16711950553) (lf 1044912086343712780) (lf 16711950553) (lf 16711950553)) (node (lf 1144050661371822310) (lf 114362363281476) (lf 1144050661371822310) (lf 1144050661371822310))) (node (node (lf 303139) (lf 131953475846196) (lf 303139) (lf 303139)) (node (lf 4094074925) (lf 1062972117538930708) (lf 4094074925) (lf 4094074925)) (node (lf 7315726437) (lf 9932603412) (lf 7315726437) (lf 7315726437)) (lf 3178761)) (node (node (lf 97318121808009) (lf 9371810767442782191646) (lf 97318121808009) (lf 97318121808009)) (node (lf 1646665) (lf 1098994319904112696) (lf 1646665) (lf 1646665)) (node (lf 9150666052579047833768) (lf 6789167521225479897124) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3490133))) (node (node (node (lf 11208351879) (lf 774708756708950046) (lf 11208351879) (lf 11208351879)) (node (lf 7583703085) (lf 9298023803242437673012) (lf 7583703085) (lf 7583703085)) (node (lf 1990867) (lf 6051198665889813790732) (lf 1990867) (lf 1990867)) (node (lf 16577896691) (lf 1044931877553012784) (lf 16577896691) (lf 16577896691))) (node (node (lf 954862087049461892) (lf 1135030259721961507) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11437512784544570687526) (lf 1062965519663857672) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 1827019) (lf 747685508603494414) (lf 1827019) (lf 1827019)) (lf 1121531562716496056)) (node (node (lf 125906229469349) (lf 136352864600136) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114341567) (lf 1004403882979688484) (lf 17114341567) (lf 17114341567)) (node (lf 16443547813) (lf 1098968479770247204) (lf 16443547813) (lf 16443547813)) (lf 3408159)) (node (node (lf 11611234443) (lf 9372062969021915398174) (lf 11611234443) (lf 11611234443)) (node (lf 128106595131529) (lf 14966833214) (lf 128106595131529) (lf 128106595131529)) (node (lf 68727060930605) (lf 97867541135396) (lf 68727060930605) (lf 68727060930605)) (lf 3162467))) (node (node (node (lf 9597722763) (lf 1080956280485314600) (lf 9597722763) (lf 9597722763)) (node (lf 131954281685160) (lf 9150485886046581620800) (lf 131954281685160) (lf 131954281685160)) (node (lf 680007) (lf 6125057699778824273932) (lf 680007) (lf 680007)) (node (lf 112434676557187077582389300) (lf 1098976173398392882) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10671579275) (lf 113260301500446) (lf 10671579275) (lf 10671579275)) (node (lf 66524816023605) (lf 116007872462860) (lf 66524816023605) (lf 66524816023605)) (node (lf 1040479) (lf 765699907515662356) (lf 1040479) (lf 1040479)) (lf 2072701)) (node (node (lf 126455045701766) (lf 138553498501216) (lf 126455045701766) (lf 126455045701766)) (node (lf 106115624272048) (lf 14966636582) (lf 106115624272048) (lf 106115624272048)) (node (lf 9076870068535266164902) (lf 11946688562) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3162419)) (node (node (lf 59926672416805) (lf 9150539916047970631720) (lf 59926672416805) (lf 59926672416805)) (node (lf 7315480645) (lf 1099008066416705644) (lf 7315480645) (lf 7315480645)) (node (lf 1957999) (lf 8560054953404329705510) (lf 1957999) (lf 1957999)) (lf 3424633))))) (node (node (node (node (node (lf 1106053) (lf 3219847) (lf 1106053) (lf 1106053)) (node (lf 59927477723173) (lf 9298239969427482083368) (lf 59927477723173) (lf 59927477723173)) (node (lf 7315431437) (lf 16376389748) (lf 7315431437) (lf 7315431437)) (node (lf 8523735143) (lf 7674638259462424887334) (lf 8523735143) (lf 8523735143))) (node (node (lf 11476787339) (lf 900814494413422636) (lf 11476787339) (lf 11476787339)) (node (lf 16308920467) (lf 9298113881832055013440) (lf 16308920467) (lf 16308920467)) (node (lf 1827033) (lf 7231862344203410636812) (lf 1827033) (lf 1827033)) (node (lf 136905641320629) (lf 12348522552) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 4093861901) (lf 138549069316126) (lf 4093861901) (lf 4093861901)) (node (lf 8120639529) (lf 1044957718492545036) (lf 8120639529) (lf 8120639529)) (node (lf 1826975) (lf 1098966279941685268) (lf 1826975) (lf 1826975)) (lf 1711436586065756220)) (node (node (lf 57727112241189) (lf 138555109113976) (lf 57727112241189) (lf 57727112241189)) (node (lf 581699) (lf 1071979318270083114) (lf 581699) (lf 581699)) (node (lf 62129453998121) (lf 12349341752) (lf 62129453998121) (lf 62129453998121)) (lf 3424567))) (node (node (node (lf 872488965) (lf 13087604776) (lf 872488965) (lf 872488965)) (node (lf 1062944631225090188) (lf 8855301941074556616748) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8781650092566125297862) (lf 8560027915313891016712) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129856946257) (lf 8781695105466144456742) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 113810124955787) (lf 1135006070465789987) (lf 113810124955787) (lf 113810124955787)) (node (lf 31339638464533) (lf 8855446078252865290324) (lf 31339638464533) (lf 31339638464533)) (node (lf 729173) (lf 7010555458514021908492) (lf 729173) (lf 729173)) (node (lf 9298262528114529304756) (lf 1071986461069115452) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 105014031999119) (lf 113261241024556) (lf 105014031999119) (lf 105014031999119)) (node (lf 16845791403) (lf 1044957718626762766) (lf 16845791403) (lf 16845791403)) (node (lf 1990885) (lf 96766955749396) (lf 1990885) (lf 1990885)) (lf 115457101795695841518534718)) (node (node (lf 57728185999369) (lf 8855211861385427648542) (lf 57728185999369) (lf 57728185999369)) (node (lf 1630279) (lf 14966718512) (lf 1630279) (lf 1630279)) (node (lf 136904835899593) (lf 15973220462) (lf 136904835899593) (lf 136904835899593)) (lf 3457353))) (node (node (node (lf 13221798021) (lf 16107462768) (lf 13221798021) (lf 13221798021)) (node (lf 7449600043) (lf 9298167914032467279916) (lf 7449600043) (lf 7449600043)) (node (lf 132505178595529) (lf 828737102253850632) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507191877809) (lf 134151828045866) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 172037) (lf 1008922875703066708) (lf 172037) (lf 172037)) (node (lf 134702322458773) (lf 1004379691844468744) (lf 134702322458773) (lf 134702322458773)) (node (lf 1007699) (lf 104463000387596) (lf 1007699) (lf 1007699)) (node (lf 13872496543862660726840) (lf 130855843250256) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1400995) (lf 113262583201856) (lf 1400995) (lf 1400995)) (node (lf 532543) (lf 122607358967856) (lf 532543) (lf 532543)) (node (lf 7852564549) (lf 114359142055956) (lf 7852564549) (lf 7852564549)) (lf 3375385)) (node (node (lf 101716705222793) (lf 8855392005370522796062) (lf 101716705222793) (lf 101716705222793)) (node (lf 57729259970569) (lf 116011630624828) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726091) (lf 792723698397610020) (lf 15906726091) (lf 15906726091)) (lf 3359067))) (node (node (node (lf 1122313) (lf 1008895937332641822) (lf 1122313) (lf 1122313)) (node (lf 62125695672361) (lf 9150539922645040398388) (lf 62125695672361) (lf 62125695672361)) (node (lf 12544182333624451366932) (lf 7231790286609372577804) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 9224480056519836713138) (lf 8707746005082144538672) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3825377289) (lf 1135039055815114787) (lf 3825377289) (lf 3825377289)) (node (lf 1515577) (lf 14966390792) (lf 1515577) (lf 1515577)) (node (lf 1728667) (lf 765690006005432334) (lf 1728667) (lf 1728667)) (lf 8523833459)) (node (node (lf 8412490009117514285188) (lf 131955220676686) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 35738222010417) (lf 14966620196) (lf 35738222010417) (lf 35738222010417)) (node (lf 7047274535) (lf 1062940782262845478) (lf 7047274535) (lf 7047274535)) (lf 3195173)) (node (node (lf 33538393350187) (lf 9297969753449839362088) (lf 33538393350187) (lf 33538393350187)) (node (lf 7969930299079227113608) (lf 1098994320709419076) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 139104127639725) (lf 9002839860469435924516) (lf 139104127639725) (lf 139104127639725)) (lf 3285391)))) (node (node (node (node (lf 1597573) (lf 3441021) (lf 1597573) (lf 1597573)) (node (lf 97318390292621) (lf 7379508371979579588652) (lf 97318390292621) (lf 97318390292621)) (node (lf 1495254454881517580) (lf 630578718649188360) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 132507192058063) (lf 828753594928267302) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1155085) (lf 864790088797028387) (lf 1155085) (lf 1155085)) (node (lf 31339638579237) (lf 9150666030031676768320) (lf 31339638579237) (lf 31339638579237)) (node (lf 1728711) (lf 90169349013516) (lf 1728711) (lf 1728711)) (node (lf 139104933028053) (lf 134152767569976) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 156134677889036) (lf 105564391079976) (lf 156134677889036) (lf 156134677889036)) (node (lf 136902151184553) (lf 14161117196) (lf 136902151184553) (lf 136902151184553)) (node (lf 193520556818520) (lf 7010501419716539875348) (lf 193520556818520) (lf 193520556818520)) (lf 1139548161054703836)) (node (node (lf 31338833174537) (lf 7379454321087469649950) (lf 31338833174537) (lf 31338833174537)) (node (lf 1663171) (lf 1004403883784994864) (lf 1663171) (lf 1663171)) (node (lf 108807751456828358694338600) (lf 134151156957244) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3277117))) (node (node (node (lf 2483200005) (lf 12080930868) (lf 2483200005) (lf 2483200005)) (node (lf 3288686607) (lf 8855337969871575646252) (lf 3288686607) (lf 3288686607)) (node (lf 8781650092016033906830) (lf 6494001586253917896712) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129722695761) (lf 792726996932493354) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 113259295359110) (lf 1008913531800387648) (lf 113259295359110) (lf 113259295359110)) (node (lf 64325524299813) (lf 9372062998708729348180) (lf 64325524299813) (lf 64325524299813)) (node (lf 8120901705) (lf 9002803818478277361676) (lf 8120901705) (lf 8120901705)) (node (lf 991351) (lf 16375513148) (lf 991351) (lf 991351))) (node (node (lf 8191210140077751713934) (lf 136350985551916) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 137451705548954) (lf 14966439950) (lf 137451705548954) (lf 137451705548954)) (node (lf 1892547) (lf 828743699323617300) (lf 1892547) (lf 1892547)) (lf 1148553160883421374)) (node (node (lf 128104447402149) (lf 7379508364282998194206) (lf 128104447402149) (lf 128104447402149)) (node (lf 98531217785703672605851654) (lf 116010825252920) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136905372803241) (lf 747687702123823140) (lf 136905372803241) (lf 136905372803241)) (lf 3490125))) (node (node (node (lf 2617319431) (lf 16913031292) (lf 2617319431) (lf 2617319431)) (node (lf 7449403407) (lf 9372026947921477763116) (lf 7449403407) (lf 7449403407)) (node (lf 131955422773448) (lf 9127297032) (lf 131955422773448) (lf 131955422773448)) (node (lf 132506789224625) (lf 7010591507102250238000) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5704687637) (lf 1135023667417153620) (lf 5704687637) (lf 5704687637)) (node (lf 9002839869819446395028) (lf 1004396184519131144) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1007643) (lf 114358605185036) (lf 1007643) (lf 1007643)) (node (lf 136905641238713) (lf 130857722298476) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 88255274414894044227608610) (lf 136352327729216) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8523358271) (lf 130856850292846) (lf 8523358271) (lf 8523358271)) (node (lf 16443580645) (lf 134150351650836) (lf 16443580645) (lf 16443580645)) (lf 3490073)) (node (node (lf 6789194545579406164104) (lf 8855446048566051340318) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 99135164195684672269221896) (lf 134154579509308) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040943787) (lf 8707655926492527198244) (lf 16040943787) (lf 16040943787)) (lf 3375457))) (node (node (node (lf 110512261111941) (lf 1134993975837745182) (lf 110512261111941) (lf 110512261111941)) (node (lf 132503030833321) (lf 9150593965840568942644) (lf 132503030833321) (lf 132503030833321)) (node (lf 9003002018649834406084) (lf 747685508469276684) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 68727597867109) (lf 9003074054247129382960) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1261056277933621256) (lf 1144050657881211000) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 4362543145) (lf 116009215295500) (lf 4362543145) (lf 4362543145)) (node (lf 9224371956932425629850) (lf 9529950222) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 16980599019)) (node (node (lf 335911) (lf 123159530176596) (lf 335911) (lf 335911)) (node (lf 1441187619047669808) (lf 1004403883113906214) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15638257863) (lf 1098971778305130538) (lf 15638257863) (lf 15638257863)) (lf 3326245)) (node (node (lf 24741897609229) (lf 8265006128515753967656) (lf 24741897609229) (lf 24741897609229)) (node (lf 8560262142083443753096) (lf 1071979320820219984) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 139104127590573) (lf 1098968476816998436) (lf 139104127590573) (lf 139104127590573)) (lf 3178869)))) (node (node (node (node (lf 1597575) (lf 3408255) (lf 1597575) (lf 1597575)) (node (lf 130303739125901) (lf 8855247897879028072492) (lf 130303739125901) (lf 130303739125901)) (node (lf 100948774286038799349235726) (lf 828750301493657608) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9372026984762366017742) (lf 8707691956389057855526) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 94567463469188) (lf 954862087988478004) (lf 94567463469188) (lf 94567463469188)) (node (lf 33538661834773) (lf 9372062987713613070400) (lf 33538661834773) (lf 33538661834773)) (node (lf 2023647) (lf 6494019602851450667020) (lf 2023647) (lf 2023647)) (node (lf 136905641074869) (lf 13153894460) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1288081174635470874) (lf 123156577386536) (lf 1288081174635470874) (lf 1288081174635470874)) (node (lf 136351858458792) (lf 1004392886386851854) (lf 136351858458792) (lf 136351858458792)) (node (lf 8302034753247350751392) (lf 8707610881700160389140) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 1139548161054703836)) (node (node (lf 26940786647049) (lf 9150341752166807830558) (lf 26940786647049) (lf 26940786647049)) (node (lf 125908377215173) (lf 1044957720908464176) (lf 125908377215173) (lf 125908377215173)) (node (lf 132506789404873) (lf 936856485370658884) (lf 132506789404873) (lf 132506789404873)) (lf 3440961))) (node (node (node (lf 10000343173) (lf 13423370312) (lf 10000343173) (lf 10000343173)) (node (lf 7449485351) (lf 9150512896649229615148) (lf 7449485351) (lf 7449485351)) (node (lf 7583965263) (lf 8560036922513145774088) (lf 7583965263) (lf 7583965263)) (node (lf 13577312605488510992432) (lf 101166478721066) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3422724115) (lf 1116999922857476160) (lf 3422724115) (lf 3422724115)) (node (lf 101716973740181) (lf 9298276029010826690656) (lf 101716973740181) (lf 101716973740181)) (node (lf 14564368585) (lf 101164465455116) (lf 14564368585) (lf 14564368585)) (node (lf 16712130791) (lf 129755123646526) (lf 16712130791) (lf 16712130791))) (node (node (lf 123158188531870) (lf 109963242962996) (lf 123158188531870) (lf 123158188531870)) (node (lf 68723839311925) (lf 950360686377500692) (lf 68723839311925) (lf 68723839311925)) (node (lf 1990851) (lf 855765297222090772) (lf 1990851) (lf 1990851)) (lf 3293443)) (node (node (lf 128105521160359) (lf 9297969747952281223198) (lf 128105521160359) (lf 128105521160359)) (node (lf 15503843527) (lf 1062965522885083192) (lf 15503843527) (lf 15503843527)) (node (lf 9150666052579048063144) (lf 8781397866791225835556) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3391829))) (node (node (node (lf 11208302727) (lf 756694358199435294) (lf 11208302727) (lf 11208302727)) (node (lf 1450033) (lf 8265006135112823734324) (lf 1450033) (lf 1450033)) (node (lf 696403) (lf 130851011411976) (lf 696403) (lf 696403)) (node (lf 1085498367650955440) (lf 101166881374256) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 116558232961156) (lf 1080987068958376032) (lf 116558232961156) (lf 116558232961156)) (node (lf 4228325415) (lf 950367282642059272) (lf 4228325415) (lf 4228325415)) (node (lf 1810635) (lf 130851279847436) (lf 1810635) (lf 1810635)) (lf 1121531563521933496)) (node (node (lf 95119098552453) (lf 116561655005256) (lf 95119098552453) (lf 95119098552453)) (node (lf 8523341855) (lf 1004393987374891044) (lf 8523341855) (lf 8523341855)) (node (lf 15906676933) (lf 855774099891798052) (lf 15906676933) (lf 15906676933)) (lf 3440925)) (node (node (lf 8560118009301034123400) (lf 9150666011339979096094) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128107132035269) (lf 1826876) (lf 128107132035269) (lf 128107132035269)) (node (lf 1941613) (lf 801730897652367396) (lf 1941613) (lf 1941613)) (lf 3490145))) (node (node (node (lf 900812293645844612) (lf 878307491728326696) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1080969475564863656) (lf 9372062981116543303732) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 9003002017000365523092) (lf 936836692819181580) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 66528305913909) (lf 828760191998033970) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 221203) (lf 98966650126366) (lf 221203) (lf 221203)) (node (lf 8120639529) (lf 950357387305697292) (lf 8120639529) (lf 8120639529)) (node (lf 138553499295956) (lf 134149948997646) (lf 138553499295956) (lf 138553499295956)) (lf 2089211)) (node (node (lf 126455112851618) (lf 139652204838996) (lf 126455112851618) (lf 126455112851618)) (node (lf 106115691323553) (lf 1062965521677123622) (lf 106115691323553) (lf 106115691323553)) (node (lf 16040911015) (lf 1071953479075741744) (lf 16040911015) (lf 16040911015)) (lf 3260721)) (node (node (lf 59926403964941) (lf 9371810772940340330536) (lf 59926403964941) (lf 59926403964941)) (node (lf 15772278987) (lf 15571083368) (lf 15772278987) (lf 15772278987)) (node (lf 1135039063399415980) (lf 129753378816036) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3252619)))) (node (node (node (node (lf 1335443) (lf 3539327) (lf 1335443) (lf 1335443)) (node (lf 130303739076749) (lf 7379562415175108132908) (lf 130303739076749) (lf 130303739076749)) (node (lf 131405666967751) (lf 10738532360) (lf 131405666967751) (lf 131405666967751)) (node (lf 1144046262788341966) (lf 8781505954281794551846) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 94567463469188) (lf 1008913530995081268) (lf 94567463469188) (lf 94567463469188)) (node (lf 64324987412501) (lf 8855446071655795523656) (lf 64324987412501) (lf 64324987412501)) (node (lf 1777753) (lf 8707628891700623392780) (lf 1777753) (lf 1777753)) (node (lf 9298276040563618513108) (lf 13959299132) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 105014166282395) (lf 139649252048936) (lf 105014166282395) (lf 105014166282395)) (node (lf 12819259547) (lf 1004400582968360974) (lf 12819259547) (lf 12819259547)) (node (lf 843877) (lf 6789194534027151147028) (lf 843877) (lf 843877)) (lf 14093884496544902529118)) (node (node (lf 57727112224777) (lf 7084324430306089467934) (lf 57727112224777) (lf 57727112224777)) (node (lf 954873085387358340) (lf 1071979318672736304) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 128108608430249) (lf 13959954512) (lf 128108608430249) (lf 128108608430249)) (lf 3178821))) (node (node (node (lf 11074117765) (lf 14227767363) (lf 11074117765) (lf 11074117765)) (node (lf 4228210727) (lf 9298113870836938735660) (lf 4228210727) (lf 4228210727)) (node (lf 7583965257) (lf 6789194527430081380360) (lf 7583965257) (lf 7583965257)) (node (lf 132507192107217) (lf 104465013653546) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12013707411) (lf 1144021520621748288) (lf 12013707411) (lf 12013707411)) (node (lf 134702322573461) (lf 9372063014101892137072) (lf 134702322573461) (lf 134702322573461)) (node (lf 16711885001) (lf 1062926485121630220) (lf 16711885001) (lf 16711885001)) (node (lf 2039929) (lf 129755526299716) (lf 2039929) (lf 2039929))) (node (node (lf 319523) (lf 136351522422836) (lf 319523) (lf 319523)) (node (lf 8389107765) (lf 1098994317488193556) (lf 8389107765) (lf 8389107765)) (node (lf 7852597349) (lf 8560145015501272629268) (lf 7852597349) (lf 7852597349)) (lf 3211529)) (node (node (lf 128104984289445) (lf 8265042151815214858270) (lf 128104984289445) (lf 128104984289445)) (node (lf 44535120453701) (lf 12348710968) (lf 44535120453701) (lf 44535120453701)) (node (lf 9150666052578913616040) (lf 765702100633337892) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3539285))) (node (node (node (lf 13355835527) (lf 774706001822973982) (lf 13355835527) (lf 13355835527)) (node (lf 4362477609) (lf 9371810779537410097204) (lf 4362477609) (lf 4362477609)) (node (lf 1728659) (lf 6124985642184786214924) (lf 1728659) (lf 1728659)) (node (lf 16443662515) (lf 1062946276330930224) (lf 16443662515) (lf 16443662515))) (node (node (lf 116560313360516) (lf 1135030259721961539) (lf 116560313360516) (lf 116560313360516)) (node (lf 1396180759832100914) (lf 1062972116733624328) (lf 1396180759832100914) (lf 1396180759832100914)) (node (lf 2056415) (lf 792721504877281294) (lf 2056415) (lf 2056415)) (lf 1121530463204868280)) (node (node (lf 99517413499013) (lf 138551887888456) (lf 99517413499013) (lf 99517413499013)) (node (lf 140200686117023) (lf 116009483075620) (lf 140200686117023) (lf 140200686117023)) (node (lf 15369543845) (lf 11007164452) (lf 15369543845) (lf 15369543845)) (lf 3440927)) (node (node (lf 15772000427) (lf 9372080983420424912926) (lf 15772000427) (lf 15772000427)) (node (lf 128107668971721) (lf 950373883738456132) (lf 128107668971721) (lf 128107668971721)) (node (lf 7584194605) (lf 828752495416639524) (lf 7584194605) (lf 7584194605)) (lf 3260771))) (node (node (node (lf 10403029131) (lf 1080971124227833896) (lf 10403029131) (lf 10403029131)) (node (lf 1466419) (lf 9371846814931498893376) (lf 1466419) (lf 1466419)) (node (lf 974931) (lf 6272631652368769122316) (lf 974931) (lf 974931)) (node (lf 112434528969722038816768052) (lf 11945869362) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1302683) (lf 116558836432926) (lf 1302683) (lf 1302683)) (node (lf 8120639541) (lf 1004407179904008204) (lf 8120639541) (lf 8120639541)) (node (lf 778271) (lf 792721505279934484) (lf 778271) (lf 778271)) (lf 68727732084845)) (node (node (lf 1384489) (lf 139653010145376) (lf 1384489) (lf 1384489)) (node (lf 106115624272032) (lf 1004399485335765034) (lf 106115624272032) (lf 106115624272032)) (node (lf 1908841) (lf 101165807665208) (lf 1908841) (lf 1908841)) (lf 3277107)) (node (node (lf 33538393350157) (lf 8855446054063609479208) (lf 33538393350157) (lf 33538393350157)) (node (lf 7315480589) (lf 15839420524) (lf 7315480589) (lf 7315480589)) (node (lf 69826572574799) (lf 93469628776486) (lf 69826572574799) (lf 69826572574799)) (lf 3449251))))) (node (node (node (node (node (lf 1138821) (lf 3375485) (lf 1138821) (lf 1138821)) (node (lf 59926403915789) (lf 9372062974519473537064) (lf 59926403915789) (lf 59926403915789)) (node (lf 1495254455284219972) (lf 5239505895649074839560) (lf 1495254455284219972) (lf 1495254455284219972)) (node (lf 8523735119) (lf 8560081975002093977638) (lf 8523735119) (lf 8523735119))) (node (node (lf 13624270987) (lf 900827139401121836) (lf 13624270987) (lf 13624270987)) (node (lf 1089970077883973778) (lf 9371900858127027437632) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1777863) (lf 8560027917512914272268) (lf 1777863) (lf 1777863)) (node (lf 139104664576213) (lf 104465953177656) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 4093812749) (lf 139648580960286) (lf 4093812749) (lf 4093812749)) (node (lf 106115288703145) (lf 1062965519932293132) (lf 106115288703145) (lf 106115288703145)) (node (lf 1843297) (lf 10738630676) (lf 1843297) (lf 1843297)) (lf 1711436586065690684)) (node (node (lf 31339370061863) (lf 139654620758136) (lf 31339370061863) (lf 31339370061863)) (node (lf 614467) (lf 14161362986) (lf 614467) (lf 614467)) (node (lf 66527500509225) (lf 104464342564924) (lf 66527500509225) (lf 66527500509225)) (lf 3506487))) (node (node (node (lf 1409359877) (lf 11544059948) (lf 1409359877) (lf 1409359877)) (node (lf 1062946280693858444) (lf 9150449846254446313516) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8191291231262545068174) (lf 8707601867903835865096) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129856946225) (lf 129753513033766) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 113810124955783) (lf 1135006070465912884) (lf 113810124955783) (lf 113810124955783)) (node (lf 64325255864357) (lf 9150593983432754987092) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510288969) (lf 7231916387398939181068) (lf 6510288969) (lf 6510288969)) (node (lf 9298276040562678857908) (lf 1099008059235991612) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 8191210140627843104918) (lf 116559775957036) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 104465551409306) (lf 1062972117136277518) (lf 104465551409306) (lf 104465551409306)) (node (lf 1876163) (lf 6789203541226405904404) (lf 1876163) (lf 1876163)) (lf 1148555360443678942)) (node (node (lf 97318121824421) (lf 9150359766565317345310) (lf 97318121824421) (lf 97318121824421)) (node (lf 5302198343) (lf 116010422599730) (lf 5302198343) (lf 5302198343)) (node (lf 136904835899561) (lf 16375873652) (lf 136904835899561) (lf 136904835899561)) (lf 3375437))) (node (node (node (lf 7231862348606289805445) (lf 16107724912) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7449436175) (lf 9371954890327439704108) (lf 7449436175) (lf 7449436175)) (node (lf 132506252353743) (lf 8560117987306438590472) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507057856721) (lf 6789203556619568693296) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 434197) (lf 1008922877850550356) (lf 434197) (lf 434197)) (node (lf 828761849185206420) (lf 1004380791356112904) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 679963) (lf 8707745985290935238668) (lf 679963) (lf 679963)) (node (lf 13872496542763149099064) (lf 134154378182736) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1466531) (lf 116561118134336) (lf 1466531) (lf 1466531)) (node (lf 4362592287) (lf 122608298491966) (lf 4362592287) (lf 4362592287)) (node (lf 7852564517) (lf 127553281785876) (lf 7852564517) (lf 7852564517)) (lf 3408153)) (node (node (lf 128105521225897) (lf 9150539910550412492830) (lf 128105521225897) (lf 128105521225897)) (node (lf 57729796874249) (lf 129756532932668) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726059) (lf 7010555471708161441828) (lf 15906726059) (lf 15906726059)) (lf 3391835))) (node (node (node (lf 4899282953) (lf 1008893184392585246) (lf 4899282953) (lf 4899282953)) (node (lf 62126769446953) (lf 9298113875234985246772) (lf 62126769446953) (lf 62126769446953)) (node (lf 12544308436063486623764) (lf 8707529812508821061644) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2007157) (lf 107763951239216) (lf 2007157) (lf 2007157))) (node (node (lf 153935386148872) (lf 1135039055815114819) (lf 153935386148872) (lf 153935386148872)) (node (lf 4362543157) (lf 950337596096102412) (lf 4362543157) (lf 4362543157)) (node (lf 2056395) (lf 792711603769704462) (lf 2056395) (lf 2056395)) (lf 8523833451)) (node (node (lf 8412526037914533249156) (lf 136353267253326) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11806208975238779568176) (lf 1004396186532397094) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6912794663) (lf 1071947981517602854) (lf 6912794663) (lf 6912794663)) (lf 3227941)) (node (node (lf 26941055131661) (lf 9371756729744811786280) (lf 26941055131661) (lf 26941055131661)) (node (lf 8560226109437932765320) (lf 14161576004) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 139104396091621) (lf 101166076067876) (lf 139104396091621) (lf 139104396091621)) (lf 3375473)))) (node (node (node (node (lf 1138823) (lf 3506557) (lf 1138823) (lf 1138823)) (node (lf 130304007577771) (lf 7600869300864496861228) (lf 130304007577771) (lf 130304007577771)) (node (lf 1495254455284170764) (lf 8707493781512778776584) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 140203907735759) (lf 7010591501604692099110) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 3020005387) (lf 864790095440904244) (lf 3020005387) (lf 3020005387)) (node (lf 31339638579221) (lf 9298239982621621616704) (lf 31339638579221) (lf 31339638579221)) (node (lf 2023635) (lf 747674507984289804) (lf 2023635) (lf 2023635)) (node (lf 139104933028021) (lf 1044939574134423612) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 156134677839884) (lf 109962437656616) (lf 156134677839884) (lf 156134677839884)) (node (lf 105565532881064) (lf 14966423564) (lf 105565532881064) (lf 105565532881064)) (node (lf 123709890896033) (lf 9002749779680795328532) (lf 123709890896033) (lf 123709890896033)) (lf 139105000128748)) (node (node (lf 57728185999399) (lf 7822176178857304195102) (lf 57728185999399) (lf 57728185999399)) (node (lf 1613893) (lf 116010288382000) (lf 1613893) (lf 1613893)) (node (lf 108807751488355205487591464) (lf 1310780) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3350935))) (node (node (node (lf 4630683653) (lf 13087703092) (lf 4630683653) (lf 4630683653)) (node (lf 7449485355) (lf 9150485875051465343020) (lf 7449485355) (lf 7449485355)) (node (lf 1712209) (lf 6567788562548890320904) (lf 1712209) (lf 1712209)) (node (lf 62129722695729) (lf 8707655929791062081578) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 113260302033034) (lf 1080969471201902627) (lf 113260302033034) (lf 113260302033034)) (node (lf 64325524299797) (lf 9150666047623862812768) (lf 64325524299797) (lf 64325524299797)) (node (lf 729161) (lf 96766418878476) (lf 729161) (lf 729161)) (node (lf 1040503) (lf 107764890763326) (lf 1040503) (lf 1040503))) (node (node (lf 123708011454623) (lf 138550008840236) (lf 123708011454623) (lf 123708011454623)) (node (lf 137450900242586) (lf 950349691261059092) (lf 137450900242586) (lf 137450900242586)) (node (lf 1990891) (lf 8707691946493453205524) (lf 1990891) (lf 1990891)) (lf 9408965512754617893054)) (node (node (lf 101716705222823) (lf 7822230222052832739358) (lf 101716705222823) (lf 101716705222823)) (node (lf 13893181639) (lf 950367285863284792) (lf 13893181639) (lf 13893181639)) (node (lf 132506789159081) (lf 7674593222366639472676) (lf 132506789159081) (lf 132506789159081)) (lf 3359055))) (node (node (node (lf 4764803079) (lf 17046986878) (lf 4764803079) (lf 4764803079)) (node (lf 7449600015) (lf 9298276000423524368428) (lf 7449600015) (lf 7449600015)) (node (lf 131956429430990) (lf 104462731952136) (lf 131956429430990) (lf 131956429430990)) (node (lf 1085498367919587536) (lf 7674674293757002055728) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 117110136283283) (lf 1144030866671910996) (lf 117110136283283) (lf 117110136283283)) (node (lf 1098977826827436180) (lf 950356287525617672) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 12765696389844098957338) (lf 127552744914956) (lf 12765696389844098957338) (lf 12765696389844098957338)) (node (lf 136905641107641) (lf 134156257230956) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 88255274378863047984037892) (lf 138551351017536) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 69823350956063) (lf 1310803) (lf 69823350956063) (lf 69823350956063)) (node (lf 15638241477) (lf 792723705108496420) (lf 15638241477) (lf 15638241477)) (lf 3522841)) (node (node (lf 8560118009301034123428) (lf 9150593953745941037086) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128106595147973) (lf 679996) (lf 128106595147973) (lf 128106595147973)) (node (lf 16846250155) (lf 9002803831672416895012) (lf 16846250155) (lf 16846250155)) (lf 3408225))) (node (node (node (lf 92368171745412) (lf 1134996726899245086) (lf 92368171745412) (lf 92368171745412)) (node (lf 132504104607917) (lf 9298167918430513791028) (lf 132504104607917) (lf 132504104607917)) (node (lf 8117540287063797563540) (lf 792721504743063564) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 68727597867093) (lf 129754184122416) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 153937533927432) (lf 1144052856904466556) (lf 153937533927432) (lf 153937533927432)) (node (lf 532537) (lf 950350790235832332) (lf 532537) (lf 532537)) (node (lf 15101305045) (lf 104463134605326) (lf 15101305045) (lf 15101305045)) (lf 2072827)) (node (node (lf 319495) (lf 131955623329876) (lf 319495) (lf 319495)) (node (lf 1441187618913452080) (lf 1004407181648838694) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 15638257831) (lf 11409817642) (lf 15638257831) (lf 15638257831)) (lf 3440943)) (node (node (lf 59926403964965) (lf 8855301938875533361192) (lf 59926403964965) (lf 59926403964965)) (node (lf 647243) (lf 1062977070374420584) (lf 647243) (lf 647243)) (node (lf 1135039063399416036) (lf 11006345252) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3195253)))) (node (node (node (node (lf 1204363) (lf 3441023) (lf 1204363) (lf 1204363)) (node (lf 97318390243469) (lf 9150395803058917769260) (lf 97318390243469) (lf 97318390243469)) (node (lf 100949364644900102929465358) (lf 87970057519112) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1144046262788374758) (lf 101166210285606) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 9463480452) (lf 954870335466537012) (lf 9463480452) (lf 9463480452)) (node (lf 64325524299827) (lf 9372081002112122585152) (lf 64325524299827) (lf 64325524299827)) (node (lf 2023623) (lf 6789167508031340363788) (lf 2023623) (lf 2023623)) (node (lf 139104664461525) (lf 1044949469739221052) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1288081174635470862) (lf 131952670539816) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 136352328261800) (lf 1004393985898496014) (lf 136352328261800) (lf 136352328261800)) (node (lf 1013431976714764448) (lf 91269397528596) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 139104597410012)) (node (node (lf 57727649128485) (lf 9297915704756752678942) (lf 57727649128485) (lf 57727649128485)) (node (lf 117111478853765) (lf 1062965522348212272) (lf 117111478853765) (lf 117111478853765)) (node (lf 132506789404841) (lf 1098986071956291652) (lf 132506789404841) (lf 132506789404841)) (lf 3506497))) (node (node (node (lf 11074084997) (lf 13826023502) (lf 11074084997) (lf 11074084997)) (node (lf 4228259855) (lf 9371873825534146887724) (lf 4228259855) (lf 4228259855)) (node (lf 53331750412361) (lf 8707610875103090622472) (lf 53331750412361) (lf 53331750412361)) (node (lf 13577312605488510795824) (lf 936842186350624810) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3422773267) (lf 1135012667535654947) (lf 3422773267) (lf 3422773267)) (node (lf 134702591025331) (lf 9372063005305799114848) (lf 134702591025331) (lf 134702591025331)) (node (lf 16711885013) (lf 882782497342455820) (lf 16711885013) (lf 16711885013)) (node (lf 17114783987) (lf 130854635290686) (lf 17114783987) (lf 17114783987))) (node (node (lf 123158188531870) (lf 116560312827956) (lf 123158188531870) (lf 123158188531870)) (node (lf 4362575917) (lf 116008409333780) (lf 4362575917) (lf 4362575917)) (node (lf 1990819) (lf 1062930883168141332) (lf 1990819) (lf 1990819)) (lf 3350935)) (node (node (lf 128104447402121) (lf 9371756724247253647390) (lf 128104447402121) (lf 128104447402121)) (node (lf 13893165191) (lf 1062972119954849848) (lf 13893165191) (lf 13893165191)) (node (lf 8855486620552901755048) (lf 91270471270436) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3424597))) (node (node (node (lf 13355786375) (lf 756691603313459230) (lf 13355786375) (lf 13355786375)) (node (lf 3288703017) (lf 8855301945472603127860) (lf 3288703017) (lf 3288703017)) (node (lf 1745107) (lf 78074720927756) (lf 1745107) (lf 1745107)) (node (lf 1085497268139327664) (lf 855780690384879664) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 116560313360530) (lf 1117015863829921888) (lf 116560313360530) (lf 116560313360530)) (node (lf 4228276263) (lf 1004417075240370184) (lf 4228276263) (lf 4228276263)) (node (lf 2056413) (lf 134149814779916) (lf 2056413) (lf 2056413)) (lf 1121531563521802424)) (node (node (lf 125905692598437) (lf 123158724870216) (lf 125905692598437) (lf 125905692598437)) (node (lf 8523341855) (lf 1004399484933111844) (lf 8523341855) (lf 8523341855)) (node (lf 15906676901) (lf 882795697656070180) (lf 15906676901) (lf 15906676901)) (lf 3490077)) (node (node (lf 8560118009301034107016) (lf 9298239963929923944478) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 114912455598217) (lf 1071979319612260414) (lf 114912455598217) (lf 114912455598217)) (node (lf 8389501035) (lf 8560090981101837107236) (lf 8389501035) (lf 8389501035)) (lf 3514795))) (node (node (node (lf 109962438189190) (lf 954870334661230632) (lf 109962438189190) (lf 109962438189190)) (node (lf 131953275011240) (lf 9372080995515052818484) (lf 131953275011240) (lf 131953275011240)) (node (lf 729159) (lf 1098966279404814348) (lf 729159) (lf 729159)) (node (lf 68727329300533) (lf 9002839868166017318962) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 221195) (lf 105563719991326) (lf 221195) (lf 221195)) (node (lf 991289) (lf 950360685840629772) (lf 991289) (lf 991289)) (node (lf 794719) (lf 738678309751390228) (lf 794719) (lf 794719)) (lf 2056435)) (node (node (lf 1035920284480454790) (lf 131956428636256) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 106115288670369) (lf 1071979318001647654) (lf 106115288670369) (lf 106115288670369)) (node (lf 16577781927) (lf 11812470832) (lf 16577781927) (lf 16577781927)) (lf 3309873)) (node (node (lf 33538393350181) (lf 9371873823335123632168) (lf 33538393350181) (lf 33538393350181)) (node (lf 13893197963) (lf 1071986468652433516) (lf 13893197963) (lf 13893197963)) (node (lf 1135037413930598572) (lf 134151425392676) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3375481)))) (node (node (node (node (lf 1597587) (lf 10603487262) (lf 1597587) (lf 1597587)) (node (lf 792728653582860428) (lf 7600923344060025405484) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 131405666967695) (lf 6125057697579801018376) (lf 131405666967695) (lf 131405666967695)) (node (lf 1144045712696983758) (lf 104464745218086) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 11543879812) (lf 1080962874132037667) (lf 11543879812) (lf 11543879812)) (node (lf 33538930286629) (lf 8265096221399022469198) (lf 33538930286629) (lf 33538930286629)) (node (lf 6510288981) (lf 93467883945996) (lf 6510288981) (lf 6510288981)) (node (lf 9298276040563618513076) (lf 1062977062656868412) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 88521357582479) (lf 98967589650476) (lf 88521357582479) (lf 88521357582479)) (node (lf 12819194011) (lf 1004403881503293454) (lf 12819194011) (lf 12819194011)) (node (lf 106994141370981130044981282) (lf 792714902304587796) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 14093884496544902398014)) (node (node (lf 31339370061833) (lf 7379472335485979164702) (lf 31339370061833) (lf 31339370061833)) (node (lf 1026930679425286276) (lf 1098994319367241776) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136905372803301) (lf 1062977066146562152) (lf 136905372803301) (lf 136905372803301)) (lf 3260741))) (node (node (node (lf 13221601413) (lf 14228676692) (lf 13221601413) (lf 13221601413)) (node (lf 2886000655) (lf 9371900847131911159852) (lf 2886000655) (lf 2886000655)) (node (lf 7584096337) (lf 8560081958509419560968) (lf 7584096337) (lf 7584096337)) (node (lf 132507192107185) (lf 107763548586026) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12013723795) (lf 927851487487967304) (lf 12013723795) (lf 12013723795)) (node (lf 101716973625493) (lf 9372081028500401651824) (lf 101716973625493) (lf 101716973625493)) (node (lf 1117015867454554312) (lf 1098955282677465100) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 66528306077753) (lf 130855037943876) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 417827) (lf 138550545711156) (lf 417827) (lf 417827)) (node (lf 8389107757) (lf 14161182740) (lf 8389107757) (lf 8389107757)) (node (lf 7047258181) (lf 104463537258516) (lf 7047258181) (lf 7047258181)) (lf 3227913)) (node (node (lf 101716168319113) (lf 9298059819944828796958) (lf 101716168319113) (lf 101716168319113)) (node (lf 40136939708425) (lf 14161477688) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449960523) (lf 8707628904894762926116) (lf 7449960523) (lf 7449960523)) (lf 3359063))) (node (node (node (lf 11208417415) (lf 878296495940796446) (lf 11208417415) (lf 11208417415)) (node (lf 7583703081) (lf 7822320306140008218676) (lf 7583703081) (lf 7583703081)) (node (lf 1744981) (lf 6493920523659648335884) (lf 1744981) (lf 1744981)) (node (lf 16846348531) (lf 1098975073886765104) (lf 16846348531) (lf 16846348531))) (node (node (lf 10671546515) (lf 1135030264486920288) (lf 10671546515) (lf 10671546515)) (node (lf 1396180759429398566) (lf 1071979315988381704) (lf 1396180759429398566) (lf 1396180759429398566)) (node (lf 1826971) (lf 1071944681774759950) (lf 1826971) (lf 1826971)) (lf 2056315)) (node (node (lf 125906229502117) (lf 139651399532616) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325151) (lf 1004407181514620964) (lf 17114325151) (lf 17114325151)) (node (lf 1892455) (lf 792724804620124198) (lf 1892455) (lf 1892455)) (lf 3473695)) (node (node (lf 1053936882281627786) (lf 9150359772062875484200) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 128107132035209) (lf 1044951125180874820) (lf 128107132035209) (lf 128107132035209)) (node (lf 8389500973) (lf 7674674287159932289060) (lf 8389500973) (lf 8389500973)) (lf 3309923))) (node (node (node (lf 11476770955) (lf 1116999921246863400) (lf 11476770955) (lf 11476770955)) (node (lf 11289920812058490978322) (lf 9298086860234290741312) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 974919) (lf 6493992581253686394892) (lf 974919) (lf 974919)) (node (lf 112434676543674628493180980) (lf 134152364916786) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1269907) (lf 123155906297886) (lf 1269907) (lf 1269907)) (node (lf 4362543145) (lf 950367282910494732) (lf 4362543145) (lf 4362543145)) (node (lf 1843423) (lf 801728704534691860) (lf 1843423) (lf 1843423)) (lf 68727732084797)) (node (node (lf 26940786663461) (lf 136355548954736) (lf 26940786663461) (lf 26940786663461)) (node (lf 106115624206496) (lf 1004403883382341674) (lf 106115624206496) (lf 106115624206496)) (node (lf 66528037642343) (lf 855785095008075832) (lf 66528037642343) (lf 66528037642343)) (lf 3309875)) (node (node (lf 59927477755949) (lf 9150593959243499175976) (lf 59927477755949) (lf 59927477755949)) (node (lf 7315529797) (lf 15839518828) (lf 7315529797) (lf 7315529797)) (node (lf 8523751535) (lf 6789194543922755797030) (lf 8523751535) (lf 8523751535)) (lf 3506553))))) (node (node (node (node (node (lf 1204357) (lf 3391869) (lf 1204357) (lf 1204357)) (node (lf 59927477723149) (lf 9372080988917983051816) (lf 59927477723149) (lf 59927477723149)) (node (lf 1495239061718728716) (lf 720652915320127496) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 140203907735787) (lf 96768163708966) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 11476885643) (lf 1080971124496269356) (lf 11476885643) (lf 11476885643)) (node (lf 1482805) (lf 8855446067257749012544) (lf 1482805) (lf 1482805)) (node (lf 2023641) (lf 8707601870102859120652) (lf 2023641) (lf 2023641)) (node (lf 139104664576181) (lf 107764488110136) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 156132396138508) (lf 94569274638376) (lf 156132396138508) (lf 156132396138508)) (node (lf 136902151184565) (lf 1071979316256817164) (lf 136902151184565) (lf 136902151184565)) (node (lf 1585320401457315920) (lf 6789140490831622602772) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 139105067245805)) (node (node (lf 26940786663433) (lf 139654889193596) (lf 26940786663433) (lf 26940786663433)) (node (lf 1614019) (lf 14966669354) (lf 1614019) (lf 1614019)) (node (lf 108807751488355205487820840) (lf 107762877497404) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3522871))) (node (node (node (lf 2483101701) (lf 13087637548) (lf 2483101701) (lf 2483101701)) (node (lf 3288686631) (lf 9371810775139363586092) (lf 3288686631) (lf 3288686631)) (node (lf 8781650092566125297806) (lf 8781388844198808289288) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129856913489) (lf 134151559610406) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 86871016292486) (lf 900827140743299136) (lf 86871016292486) (lf 86871016292486)) (node (lf 64325255864341) (lf 9298167936022699835476) (lf 64325255864341) (lf 64325255864341)) (node (lf 8120967257) (lf 8560081960708442816524) (lf 8120967257) (lf 8120967257)) (node (lf 2023543) (lf 15838576700) (lf 2023543) (lf 2023543))) (node (node (lf 8191210140627843104910) (lf 123156845821996) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 137451705614506) (lf 1071979316391034894) (lf 137451705614506) (lf 137451705614506)) (node (lf 1925351) (lf 7010564470111323176980) (lf 1925351) (lf 1925351)) (lf 1148555360443547838)) (node (node (lf 101716168335525) (lf 9297933719155262193694) (lf 101716168335525) (lf 101716168335525)) (node (lf 6912811079) (lf 1062965522482430002) (lf 6912811079) (lf 6912811079)) (node (lf 128108474212521) (lf 6494001601647080685604) (lf 128108474212521) (lf 128108474212521)) (lf 3391821))) (node (node (node (lf 1105927) (lf 16644595832) (lf 1105927) (lf 1105927)) (node (lf 4228177935) (lf 9150666019036560490540) (lf 4228177935) (lf 4228177935)) (node (lf 132506252353737) (lf 8707691939896383438856) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057856689) (lf 801737494722134064) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 696341) (lf 1080980471888609364) (lf 696341) (lf 696341)) (node (lf 1098979476296319140) (lf 1004392885984198664) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1007691) (lf 107761535320076) (lf 1007691) (lf 1007691)) (node (lf 136905775554745) (lf 129757942218856) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1351717) (lf 123158187999296) (lf 1351717) (lf 1351717)) (node (lf 8523358271) (lf 116011631378500) (lf 8523358271) (lf 8523358271)) (node (lf 6778560549) (lf 129752305074196) (lf 6778560549) (lf 6778560549)) (lf 3424537)) (node (node (lf 128104984289417) (lf 9298113863140357341214) (lf 128104984289417) (lf 128104984289417)) (node (lf 57730333745161) (lf 129757338239036) (lf 57730333745161) (lf 57730333745161)) (node (lf 16846282987) (lf 7674638258362913259556) (lf 16846282987) (lf 16846282987)) (lf 3440987))) (node (node (node (lf 9740205152082650513412) (lf 1008913529518686238) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11216124835161333661736) (lf 9371900851529957670964) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 134704738771093) (lf 81373255860236) (lf 134704738771093) (lf 134704738771093)) (node (lf 68727597867123) (lf 114361021104176) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 153937533632520) (lf 1135039060579942512) (lf 153937533632520) (lf 153937533632520)) (node (lf 466997) (lf 1004380791624548364) (lf 466997) (lf 466997)) (node (lf 1663131) (lf 97866064740366) (lf 1663131) (lf 1663131)) (lf 17114833147)) (node (node (lf 8412526040113556504708) (lf 138552290541646) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1441187619047702584) (lf 950356289538883622) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16040927463) (lf 11141382182) (lf 16040927463) (lf 16040927463)) (lf 3260709)) (node (node (lf 59926672416811) (lf 7379562412976084877352) (lf 59926672416811) (lf 59926672416811)) (node (lf 8560262138234951729288) (lf 1044957723055947856) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132507057823917) (lf 1044925280483246116) (lf 132507057823917) (lf 132507057823917)) (lf 3457393)))) (node (node (node (node (lf 1204359) (lf 3359103) (lf 1204359) (lf 1204359)) (node (lf 95119232770189) (lf 7822230229749414133804) (lf 95119232770189) (lf 95119232770189)) (node (lf 61028331806735) (lf 76974940848136) (lf 61028331806735) (lf 61028331806735)) (node (lf 140203773485263) (lf 7674674288259443916838) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 106501) (lf 864790088998453300) (lf 106501) (lf 106501)) (node (lf 64325255864371) (lf 9372026958916594040896) (lf 64325255864371) (lf 64325255864371)) (node (lf 1728663) (lf 8560036924712169029644) (lf 1728663) (lf 1728663)) (node (lf 136905641205973) (lf 12751192124) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1302559) (lf 113260972589096) (lf 1302559) (lf 1302559)) (node (lf 1116998273120764072) (lf 950340894765252622) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 123709622460577) (lf 90169885884436) (lf 123709622460577) (lf 123709622460577)) (lf 139105000128732)) (node (node (lf 57727112241161) (lf 8264898036627138740254) (lf 57727112241161) (lf 57727112241161)) (node (lf 5704851525) (lf 122607358148656) (lf 5704851525) (lf 5704851525)) (node (lf 108807751488355205353373736) (lf 1098982773421408318) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3375425))) (node (node (node (lf 4630814725) (lf 12886237248) (lf 4630814725) (lf 4630814725)) (node (lf 4228259879) (lf 9298059827641410191404) (lf 4228259879) (lf 4228259879)) (node (lf 5436465225) (lf 6789149491433807593480) (lf 5436465225) (lf 5436465225)) (node (lf 62129722499121) (lf 96768432144426) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 113260302033030) (lf 1080969471201927232) (lf 113260302033030) (lf 113260302033030)) (node (lf 64324987297813) (lf 9298240000213807661152) (lf 64324987297813) (lf 64324987297813)) (node (lf 991321) (lf 828739301277106188) (lf 991321) (lf 991321)) (node (lf 16712130803) (lf 114361960628286) (lf 16712130803) (lf 16712130803))) (node (node (lf 12886220958) (lf 139649520484396) (lf 12886220958) (lf 12886220958)) (node (lf 1126004372394033306) (lf 950356288330924052) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1925315) (lf 9002839851673342902292) (lf 1925315) (lf 1925315)) (lf 3162371)) (node (node (lf 97318121824393) (lf 8264952079822667284510) (lf 97318121824393) (lf 97318121824393)) (node (lf 15503794375) (lf 1004417078461595704) (lf 15503794375) (lf 15503794375)) (node (lf 136904835670185) (lf 8560036937906308562980) (lf 136904835670185) (lf 136904835670185)) (lf 3457359))) (node (node (node (lf 9597689991) (lf 17047249022) (lf 9597689991) (lf 9597689991)) (node (lf 11142112670088564097038) (lf 9372062976718496792620) (lf 11142112670088564097038) (lf 11142112670088564097038)) (node (lf 1080987069898670280) (lf 8781695088973470040072) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1085498367919587504) (lf 8560118009296671146032) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 117110136283269) (lf 1080987063388209187) (lf 117110136283269) (lf 117110136283269)) (node (lf 1098979476296204436) (lf 1004403881100640264) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1827037) (lf 9003074034455920082956) (lf 1827037) (lf 1827037)) (node (lf 136904835801273) (lf 134156391448686) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 88255274414894044026257412) (lf 139650862661696) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 516127) (lf 1310815) (lf 516127) (lf 516127)) (node (lf 15638241445) (lf 801730904363253796) (lf 15638241445) (lf 15638241445)) (lf 3375389)) (node (node (lf 8560081976655523119240) (lf 9298167906335885885470) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128107132035271) (lf 1728572) (lf 128107132035271) (lf 128107132035271)) (node (lf 15772246187) (lf 96768029491236) (lf 15772246187) (lf 15772246187)) (lf 3440993))) (node (node (node (lf 109960357789828) (lf 1134993975838007326) (lf 109960357789828) (lf 109960357789828)) (node (lf 132504104607913) (lf 9371954894725486215220) (lf 132504104607913) (lf 132504104607913)) (node (lf 9003002018649834406036) (lf 828750301762093068) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 68727597867061) (lf 130853695766576) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1269787) (lf 92369580261406) (lf 1269787) (lf 1269787)) (node (lf 8120705081) (lf 1004393985764278284) (lf 8120705081) (lf 8120705081)) (node (lf 16980386013) (lf 127552879132686) (lf 16980386013) (lf 16980386013)) (lf 17114816755)) (node (node (lf 843815) (lf 136353669906516) (lf 843815) (lf 843815)) (node (lf 106115691389105) (lf 950367284655325222) (lf 106115691389105) (lf 106115691389105)) (node (lf 16577847527) (lf 96767761154096) (lf 16577847527) (lf 16577847527)) (lf 3211569)) (node (node (lf 33538124898317) (lf 9150449844055423057960) (lf 33538124898317) (lf 33538124898317)) (node (lf 876619) (lf 1071984269629177960) (lf 876619) (lf 876619)) (node (lf 9298240007368016167084) (lf 104464611000356) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3277173)))) (node (node (node (node (lf 1335435) (lf 3473791) (lf 1335435) (lf 1335435)) (node (lf 130304007577765) (lf 9297969755648862617644) (lf 130304007577765) (lf 130304007577765)) (node (lf 100949364644900102929432590) (lf 1044923083607834632) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1080995317913796814) (lf 1044926379994873894) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 94567463469188) (lf 1008905279020367907) (lf 94567463469188) (lf 94567463469188)) (node (lf 29140480991253) (lf 8265069196502723313736) (lf 29140480991253) (lf 29140480991253)) (node (lf 2023575) (lf 765688906493804556) (lf 2023575) (lf 2023575)) (node (lf 139104664461493) (lf 1062963868517138492) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10551960982613777399822) (lf 136350717116456) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1116998273120764072) (lf 1004396184921784334) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 1013431976714698912) (lf 93468420816916) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 2089087)) (node (node (lf 31338833158153) (lf 9371702681051725103134) (lf 31338833158153) (lf 31338833158153)) (node (lf 125908377182341) (lf 1062972119417978928) (lf 125908377182341) (lf 125908377182341)) (node (lf 136904835915977) (lf 13154648132) (lf 136904835915977) (lf 136904835915977)) (lf 3522881))) (node (node (node (lf 13221568645) (lf 14227767331) (lf 13221568645) (lf 13221568645)) (node (lf 7449600049) (lf 8265096202707324796972) (lf 7449600049) (lf 7449600049)) (node (lf 62128917192783) (lf 8781397851398063046664) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577312604388730732592) (lf 1062942977796046890) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10134659219) (lf 1135012667535679552) (lf 10134659219) (lf 10134659219)) (node (lf 99517816152213) (lf 9372081019704308629600) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101272265) (lf 936825693676208140) (lf 15101272265) (lf 15101272265)) (node (lf 17114783975) (lf 134153170223166) (lf 17114783975) (lf 17114783975))) (node (node (lf 15033958561) (lf 123157382692916) (lf 15033958561) (lf 15033958561)) (node (lf 8389140541) (lf 1062965520469164052) (lf 8389140541) (lf 8389140541)) (node (lf 8929278100447367282850) (lf 1098959680723976212) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3547567)) (node (node (lf 101716705222821) (lf 9298023791147809767454) (lf 101716705222821) (lf 101716705222821)) (node (lf 8486430125394151096454) (lf 1071979319209607224) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9150634525732254580904) (lf 6494019616045590200356) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3473749))) (node (node (node (lf 10134610055) (lf 774706000279396382) (lf 10134610055) (lf 10134610055)) (node (lf 4362477613) (lf 9150449850652492824628) (lf 4362477613) (lf 4362477613)) (node (lf 1728707) (lf 720657313635139596) (lf 1728707) (lf 1728707)) (node (lf 7852679219) (lf 882802288551755824) (lf 7852679219) (lf 7852679219))) (node (node (lf 954862087049461892) (lf 1117015865977405536) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1396149973103820838) (lf 1044957718224109576) (lf 1396149973103820838) (lf 1396149973103820838)) (node (lf 1810587) (lf 81373390077966) (lf 1810587) (lf 1810587)) (lf 9187586568371679461560)) (node (node (lf 99517145063557) (lf 131954818023496) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953575583) (lf 950357388916310052) (lf 12953575583) (lf 12953575583)) (node (lf 16443547845) (lf 936838893184614436) (lf 16443547845) (lf 16443547845)) (lf 3359007)) (node (node (lf 1400875) (lf 9298275992726942973982) (lf 1400875) (lf 1400875)) (node (lf 128107668906181) (lf 14161526846) (lf 128107668906181) (lf 128107668906181)) (node (lf 8389533805) (lf 9002812838871671652388) (lf 8389533805) (lf 8389533805)) (lf 3539297))) (node (node (node (lf 109962438189188) (lf 1008913530189774888) (lf 109962438189188) (lf 109962438189188)) (node (lf 131954281685164) (lf 8855337980866691924032) (lf 131954281685164) (lf 131954281685164)) (node (lf 974937) (lf 10738565132) (lf 974937) (lf 974937)) (node (lf 68727329169461) (lf 101167015591986) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10671579283) (lf 109961766567966) (lf 10671579283) (lf 10671579283)) (node (lf 4362543157) (lf 1004403881369075724) (lf 4362543157) (lf 4362543157)) (node (lf 778319) (lf 747685509006147604) (lf 778319) (lf 778319)) (lf 2056427)) (node (node (lf 1035920284480454790) (lf 136354475212896) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 869299194036617376) (lf 14161330214) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15503777959) (lf 97867272781874) (lf 15503777959) (lf 15503777959)) (lf 3326257)) (node (node (lf 26941055082509) (lf 8265096200508301541416) (lf 26941055082509) (lf 26941055082509)) (node (lf 1053955576127045770) (lf 1099008065611399276) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1135039063399366828) (lf 765703200144965670) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3408249)))) (node (node (node (node (lf 7158066364012550996100) (lf 10603749406) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1062946280693907620) (lf 7822284272944942678060) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 131405532717199) (lf 6493992579054663139336) (lf 131405532717199) (lf 131405532717199)) (node (lf 1974385) (lf 8560172046994641551398) (lf 1974385) (lf 1974385))) (node (node (lf 1171471) (lf 1080962874132160564) (lf 1171471) (lf 1171471)) (node (lf 33538930286613) (lf 8855446074954330406990) (lf 33538930286613) (lf 33538930286613)) (node (lf 5973385289) (lf 6789194529629104635916) (lf 5973385289) (lf 5973385289)) (node (lf 9298276040563618382004) (lf 1071984262045827132) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 105014166282391) (lf 105564659515436) (lf 105014166282391) (lf 105014166282391)) (node (lf 16845889707) (lf 1004407180038225934) (lf 16845889707) (lf 16845889707)) (node (lf 1892581) (lf 7010555462912068419604) (lf 1892581) (lf 1892581)) (lf 14093884496544365527102)) (node (node (lf 57728186064937) (lf 7822194193255813709854) (lf 57728186064937) (lf 57728186064937)) (node (lf 8412670170696942895236) (lf 1099000916437008432) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 132506789388489) (lf 15570567272) (lf 132506789388489) (lf 132506789388489)) (lf 3162439))) (node (node (node (lf 11074183301) (lf 15033983072) (lf 11074183301) (lf 11074183301)) (node (lf 7449436199) (lf 8855446056262632734764) (lf 7449436199) (lf 7449436199)) (node (lf 62128917192777) (lf 96766150443016) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192074449) (lf 8707800044979138199594) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1220629) (lf 954873085252239432) (lf 1220629) (lf 1220629)) (node (lf 134702591025317) (lf 9372081032898448162936) (lf 134702591025317) (lf 134702591025317)) (node (lf 778315) (lf 9395732492) (lf 778315) (lf 778315)) (node (lf 13872496543863466164312) (lf 134153572876356) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1351843) (lf 139650057355316) (lf 1351843) (lf 1351843)) (node (lf 11658900736126696718380) (lf 14966489108) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 7047258149) (lf 9002893894868871446548) (lf 7047258149) (lf 7047258149)) (lf 3293449)) (node (node (lf 128105521160357) (lf 9298086841542593069086) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729259986953) (lf 14966784056) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040960235) (lf 93469494558756) (lf 16040960235) (lf 16040960235)) (lf 3424599))) (node (node (node (lf 13356032135) (lf 878307491057238046) (lf 13356032135) (lf 13356032135)) (node (lf 7583834161) (lf 8265096207105371308084) (lf 7583834161) (lf 7583834161)) (node (lf 64327135043605) (lf 6789068428839538032652) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880243) (lf 11811651632) (lf 16577880243) (lf 16577880243))) (node (node (lf 10671546503) (lf 1144037463741677664) (lf 10671546503) (lf 10671546503)) (node (lf 1396180759832100902) (lf 1098994316682887176) (lf 1396180759832100902) (lf 1396180759832100902)) (node (lf 1728715) (lf 10738581518) (lf 1728715) (lf 1728715)) (lf 8523849851)) (node (node (lf 6641602578041397330052) (lf 116562057658446) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 139650863194270) (lf 1044957720103157796) (lf 139650863194270) (lf 139650863194270)) (node (lf 7449944167) (lf 828753601639153702) (lf 7449944167) (lf 7449944167)) (lf 3490079)) (node (node (lf 1417261) (lf 7084360464600666636328) (lf 1417261) (lf 1417261)) (node (lf 128107668906121) (lf 1062965523690389572) (lf 128107668906121) (lf 128107668906121)) (node (lf 139104396091627) (lf 8560118002699601379364) (lf 139104396091627) (lf 139104396091627)) (lf 3309929))) (node (node (node (lf 13624254603) (lf 1144006675268616232) (lf 13624254603) (lf 13624254603)) (node (lf 12148170899) (lf 8855392024062220468288) (lf 12148170899) (lf 12148170899)) (node (lf 12618104422856315781190) (lf 6789140486433576091660) (lf 12618104422856315781190) (lf 12618104422856315781190)) (node (lf 139104933028083) (lf 1062950674377441336) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1269899) (lf 131951999451166) (lf 1269899) (lf 1269899)) (node (lf 66524816023593) (lf 950373879980359692) (lf 66524816023593) (lf 66524816023593)) (node (lf 1827023) (lf 87970862825492) (lf 1827023) (lf 1827023)) (lf 68727329366077)) (node (node (lf 31338833174565) (lf 138554572243056) (lf 31338833174565) (lf 31338833174565)) (node (lf 106115221553312) (lf 1004407181917274154) (lf 106115221553312) (lf 106115221553312)) (node (lf 66528037642313) (lf 1044936279357980728) (lf 66528037642313) (lf 66528037642313)) (lf 3326259)) (node (node (lf 59926672416781) (lf 9298167911833444024360) (lf 59926672416781) (lf 59926672416781)) (node (lf 5436383245) (lf 15973736558) (lf 5436383245) (lf 5436383245)) (node (lf 7584211023) (lf 792724797909237798) (lf 7584211023) (lf 7584211023)) (lf 3539321))))))
set_option maxRecDepth 524288 in
private def p29396 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c9a81fc699207b13c4387503b86860d9a81cc27b05b540ce07884fb206540de06380e89ff713ec1a98ffaa06b129c819c50b0f9620443ab9031869e044a817c4a70a153ef638e8fbd0a1540b6408880f201d40ae18a8d82a0533fbc1b550278a060d7477050258956408e2bf86c28e3f13e41aa871e8a0f129421f8506a04311642754b4b8c322d2a80fc0c506760422807c4f90d5a403a80ec4892029406e2ef86eb0e1540662a78160a02b140c80a4ffb8dbe3fec08950178926125c80ac3571dc13db622a8f6c88df13c423750139022203c7da4fc79f8e1e3a7a8c4551ea13f267e48fae8ec31e643b0501185da360a807c3510e394036274870ea0170aac6ec50098eb60b6c803c7fb0f0540162548faf01d2400e3e790018ff61d1a7ffc5d71d993ff635986af0a6d3fee7758fb29eef3ddc0894ff989de3fde376870e9feb0cc47eec34b1fb93fce3ca87d50fa6142a7f8c29510221e0416d4fa9868e3ea47da4f739ee6203a7eec4f91fb93fbe11982de9fdb18342114feb8a020d6c09284e90e4d3f367e687568ddf1bc437785369fd3116437786629fcf1d7c7e083689fcb1404379835d0e593f8e22a846e9fc311542354fdf8faa1f4a7eec4a91f8a142a3a8c75110121d140744fdb9f021d127cbc0f11f2d3bbe77780e89fb3037c03bc3b1093101d603a800300ed3f5e277870e9f0f16747c341778ace15240bb4fd58d061a4429b4fd384be0daa7e8c6b10a0219fc34486e71fa13e2e2298f8a9fa31c947e7c6070c1214da7e5c4f91f953f3640887ca9f97142c7e4c7cb1f8f20443ab81129f5b13f47d64f9b8946114c7cd47878f321e1a7e2c3671f871f4c7e0c7d50f293efe25d85a90db13e767ce87b29f7b1f2c7ddc811101d3ee62d486549f6f20444078fb29f6b13e435683470e393ece27c86ad06a61c727d8c35502253ebe254850a9f5b12d427685149f571c747d4c80f10221e3c1b3471f8bfa1c7a7cfc6ad1f3d3e9e27e8f8c9f4b0eb41f4480b9012201a3dac80b0f6a11927d1c7b90faa203438147b58ff61ed27d0c453093a11942c78edc9f3f13e436f8f6f0e3a201c7cec80910253e6e23280e91f331ecc40487449f2f04243a888090eb2044a7cac75710221f2c2854f938de61ac47c8c50106b21c9a7c7c7b310121d627c6c4b91efd3e2e23287b50ff61d4c0844f898ace1c927c3c6b10a02164429b86f10c0e1c927c2c67f0d1214da7c1c7d50ebd3e0640487509eff13bc28a4f7d892e1b527bdc7d30faa1ff27bcc3451dca3dde1b38f758eae3dce408878e9ee3140435887269edf1b7c381451389fa144a7b6c4f1096a11ba7b5c4b50da90536017814c9ed30c0425780ec87eb0fd477c4f6780fa17da2bbc5770aea12627b2c5cb0c293d8e7a6865b003a14da02fc1410aee017a7b0c7fd1ebf1f543a54f5d80fa024a7adc5490b653d662a585b29e6f3cdc3b14f458ada3d1204ec5510e1d026604c800501393c9e2b985cb1e4e05e27abc56d03623ce27aac0a700ae12623d1c485090e1e8a3f1c767067e1e2e3f1878a9ea7159c30a4f5189da11ba7a7c08303b93d360a282b50cb60a127a5c36f04f13d261c0845f0721151609c85450556052a3f8c4b309311cd62a585b4879b0f342da41778c7216d202fc05f02ed1b6e39a87f08da71b4c24386da9e8f03fc07e801e9e8b01640bc4f438a5a1852397c72f00013d0602c81dd0a4e05e279fc0fd06511de62aa85ee8247048c053474d896611ba39bc8010ef11c5639b874c8e1b1c3426a871487430e1c1d04f3d80be126279dc5670b691fbe2b385b28f3b1e743f187ee9e7301640ba4f3790061dba79ac13f0086156c0b24f338bda3cc62e085c309d53ca60d2813f1e62058c28f85211e513cc6001800502ea149c0ee477b8b8a0772398c7310ef53cbe1c380430ab60e72796c3870086156c1cf4f2b8b8a17c2794c1751e4f00340ee4f25827e010c2ad81628ecb1fcc3b245f78b960772289c4ed0962144a2f9c5f30a4217da791c8110ead3c862a9870a815f11fc3ad87fb0f7d02b6056800d015d3c7e32d82b90d4125464a8843b085e258a4a8c9570866254278ec93b12de19dc4c149dd93ba160c5164f1b811213aa78cc65b0a961a6a78bc5bf071614dc30883f69e2b15cc789c5bf0c393c4635486c31e1f0dac786c7f90ff61e4a3d1c4fd0a1e1c9427284228b771fa43d145b98b76147c2dc4f0b89fa115425884989e1306240be8c229e0f13f425c85149e0b13fc77d43cd87ae0f3424c4f038b96185a2e6c5cd03b9197624c84eb0cba14dc37886b887d71bdc37a853681f303e400f43e587d612141f245c78b92171c275458f8f9a163640487b28a37163c28d858c9e031d4440487cc9dff0cc417c8364880f0fb42034efd896e13f42208ef909a6144277dc3ad08513be61d684fd0882109277bc6f30e513bd627684ef138d3bce37687128c3730ac61d818d1879186630d85270c313bc627d84af060204540768eef8eae20443a14eed8e3a3bae3af87d510310c9e2e784ea864b0c9c27483249dd3037407b812a9dcf152c2d84ee589f603c474e4ee38bc617ac29b4ee181f6049276fc4af05ea1b0274ec3450225188e31386231d393b7627a849d0a153b6e17682e714ad3b6625485069daf01ec03f84ea9dab02ec1424ed382720532768c0390129) (ReplayFast.packedGroup 6 0x12dc13985b9120e0bf43ab8a2b0b0a0c54727488384b6241a17fc90705ae0bf412782d909de13f408786ed0f32287c24384b105fe096c505870f0e22199434386971efa421c39283150c7218f47278585110a220c7e74a0b86921bb481b8eff1432282c39280650c1a3bc40508a0c9dff03c427d8fc71dfd421e8348a3ca07b03143398f9a85ff0b64127810f09de287c258890705ae0bf437682ff20f63df281bca1506623dd27bed06914713dd627d80c51f2d289e27d8f74944b3e043c847838eb61fec3c19084944316fc82847578b0239a23a5c5810b0a28aa16bc2d909fa093c08786ed120e0b5c61b8a2485af03c427d810f095e0b5c3a1874b10221f543ab87fd02260d0418184af09de13f450f84870e4e3df45134a1f89fa04bc28a42d9849e1bb448382d9143e288417e8ee50eae20443a19037094628dc345903ca06f40dc0748a37017e11be25a846e944312a4510506f868a3f22175c2eb04ca0daa510c24f1442287a7cac13f058d3e2e0658f8a944303c45104f69a1261b4274ec6b10da9288627d8f951d39287e16c824f01e213ec3768a211f5e1f2c408875709f63ec40898a2706823dc2399c2c721220b2216cc24f120e0b643998a41069203c43558a1e85ff0d3435482ff09f612bc843906e943f0bfc27d8e9d0eae1d6c40887fb0f1e1d0c3c1836b05be061c7b44733849e0b644838a1f212e291c13283492135000600087c90e65426e07884fb1f8e4266175836aa12f287c12782d901e213ec3768907212e293c28082eb1d3a0d143ab875b10221fec3e5878302d60b7c35384770e4a142430684311465425e12782d9212b0d347e4c0f109f63f222fbc1430bed287e12782d9120e0bfc1a48a1ea12718e43864fb189f63ec2848c03f02c50b5e18182d6a1131aac17986c2a06b03c427d9034a0971f2c818c8110eae3fb627d90309f1b0eb47f64c37825e3e323a4c5bb0e91093e61b824e8f731f543dc4c37920e247c17e904a984f313c6138183186d1eb640887aca0974224277908f061a412c48f508f8dda1a343875089923e241c1759088a11b00cc036504ba096241a844c907123e0c54825c25b04e2394a3bdc1430ef540ae1a890849efb1aa4277904a8fcb3eec3f24f6d8996042277dc0e920021e4a237c45508dd3b6623b82de946b114c25080cb0ce61192518c79706d9287e12d87808fcf1fa43f34a1b89123df24cdc6b30b221b42407c4990da216a41db474d89ea0314802424f849e1d344d08133120e266c17e86ed101e3dc48154a098b021b0a407c99b120e0bf442e88590a021bb41a0825b02d61e044d286b10e4a203c1398d74901f3f44304870d02e618f46ae478189ea3bea3b6c39308d51d363a686ed06ba3dc407d8329028a0cac18a890705d614041a1816b1c1a3c9c77b474d8dda0d747b882d99442289427a8907094e0bcc16b87470ff61f3c7d742d781d203b405f80c5018e01945048a1f1436094622a84f10d321d32127c2d91352289c4838a4501f61bb44078329065609ec0eb84a905fa13d412d834302d60b5c3c0878310221fec3a187cb0eda03b476c824f04a20194216809f0bf2103c5188f051469203e513880f120d28760628f9a901f0bf427a8faf1f86287216cc80f05b111be345846e901f241c1758347101d288e2519036901f1ab43e9c25b02d60dac3c788110f020b7a16cc2d9144a1f4c17889068c3738140d1861a8fa7241c51086ad06a205ac25482df0f0220443a180e9017e03140638a09143e1a347b642d98dda241c4078a27148a26a417f84f5205e03ec3e987d50f2a287419484a709ea40bc3e588110f021f4c3ea87950ffa0d0c13d82ff06d61aac16c4a1d86822872407c907101e288c844834b09f2268481787d30faa1e54845c2ff1439422637680fb065209ec1a5890705fe1aa425782db0f02421e408878f0fea1d0c1b586c3034203b216cc6c303120b62511c341120e0bfc3548a2310221e04842c16b05bd413e2218f049df7413c8174a2385fe1e3c50ec25b06d5203e510880f1335220616e818f01d9203e07d84a709f21bb428587cb10221e04407832904f61aa4179816b06a20b62407c7d30faa1ff43e58811101e1e0407d850311021aa427c83410e4217e430285fd05e605ac50e8a230d860b642c2827b14360cb42218efb075a020c21183f303b9420e0eb832c9eef13ec7bb50818d521b7c1a58faaa0d71b048358806a03f202c3c84751818a1d4480f4eed89f23bb2836c4af20d941fe2578453018e19b4232907da0ba1b027d5c4f91f5541ee332870ea0c7114c0639062a0f3033c066801ea0ef13c438950758cca1c32839c6850a6d41c619883669f7b13d436f8fbca0df1d5c407811309961c72836c0e91ec21b02835c8090fed1d563aa87d51019417e36f86a908a61284336905ea0d3031c7cd4eed9dda044a820c5012081419e26a84d70651419622990638cda11927bac1131eea0daa830c41d0159417e23287b30f7220243ea87f71026203435f871b0c421c0282ec58d0fed416e229838f08c141660188096a0af20443c050559f761fd2829c3a50f7b20443de847ea0a31ad435b8536a09f3f0c1b5504d89963eca825c70f0cca1b023ccc4fd088e12dc28847978f321e5a824c8170f5f1fa43d75047818e41163368f9aa08719947fb50418dce)) (q (ReplayFast.packedGroup 6 0x3e040835003a00642c28a0c5ab0da544fe2b38616a0fb41f4232513d8cca119289dc03d0739412620890490e3544e603c8096a26f125c09251358b560c2436951338dce1c3a883d1071445448636f86a9224144c61ae9128a25f01bc896c00f01a144ae34983090da944a63798726a24f1ebc3ae407780ae01da892c6ed09d5448e17d80e8a24317ec38d511f89de144288ec0390125446e3d68fbb0822131c38d51199e463eec826d04d1f61445e17d91158ce60324836410185ea04023e1c4af05f61f0a889c6df0d521c6a888c32309d541567d990551dbd443e019806ea21b0d4438e510b818e0bd48225109802a0342883c71510354416294869aa207020c2fb4f619ec23b7a880c6a90e3943fe3028720945b1994516441f8b8e107c1fb42d985ea0b6287ec99b141a1c3a87dc2f501d943e61d28412a1ef00dc1cd50f58aa217ba879c4b90a2143c61aa8fc8a1df03c408850ed81f604aa875cfbd01e21f2c7918110a1d316343e68fbc8f531ea43db50e782d2073a872c2d70b1a1f3428450e389521f3c80090e185ea03a286fc0dd003d437635490db8dbe1c72381cf6d0e0543667918f7e9fb312ec2d78fd907cd435e2ab839c8d4b13bc28b469f8d4a148c34f50d58972146279bced31e6e099a869c57302f1434637387289e83031c511838f1e81433e00087c0a19b044c7c18819219717f439050c98f421f02863d0c3218b0bd451150c381e240c43a150c1877e1ef285fc54d07391afe3e782f52002288a1e4c3c90d7d42f627684b10a2142ee35488118dbe204285cc6651dbd42de3368edea16b010c2ad8166a1673dec28443c988fa0f2284bcf230f961422817c60d20571b9c3925005a12e1c927f9c3ed08213f6624a86d69f2f12d43698fe11fc616947c6c04107393d8e2fe83510e413d067cc82d68e3f1b7c38f4f278a9a0e6278bc4ed0a293c262a9839c910300cc01b846c9013015424c48038d5a1c6a400c2f111010bfe22a82fe8ff713d480247f989ea3fca27dc4fb1f2d01fe03f8f168fe71ab481547ed828a3d8a157c2ad055d1fa62218f8c829b151c0a647e189ea40ba3eec5031fb11f6e0a18f408fb3050c79347d5830e3c2213ec13d04f90e461c08390829704e40a5414f8272053a209c4f708251196229846488c3114c230471d89f21c7208bc4fb022d044627d8110822b13ec08a471b89f21c6a391c4f90e45105e27b8416882313dc208441589ee10520a4c13902911e7e3ea879e8e7b1fcc39e47c990061fb23b1c8030ec51ea63f487a888ff1fec23f47c78ff61fe23dfc8090f7d1e9e40487a68f1b1e343f047a18f921e8239fc7c90e7d1f1640087c4875720041d5472f90021cba28ec7db0a391f163ec851c8f831f7428e44cd8f8e13323dfc7c5099911fe3df847e8f3f1f0423f43ab8f3e0eaa3d0c7a10755141e27a8506a16312a4284c4f50a1142be15a865b017b02f4142472189f21c8276fc6ab1dbd1db6278876c9f1314047c44f4582823d127a7c1431e9d3ce60a08f389ecf050c7b34f1f8ab23c7a2e6c1430b993bde2808ef682cf04fc0b34165827e05921ccc38707310e7e1c3839e8cc711643314161827e05820b1c13f02c5057e09f815e82f305040bc451789fa145a28ac4fd0a29144627e851082eb05040ba4173828205ca0b8c14102e111ce22a847288db1154236447188aa11c21fbc38b07ed0e6e1c3839a873b0e1c1ce442589fe109228cc4fd0a310ede1c483b683bb050c0ee442789fe109a211c4ff084510a627f8428885713fc215472d8a021cb2392c5010e491ca62808728850b05141424ed5828a3b52094c50302513b862818ee0824b140c09241278a06049a393c5010e4d1cae280872aa15b1b9c7b84fe98d6a3fa27abc1411ead3ca61048f289dd3140c774412b8a0604aa855c341022542a61d78498a14f17cc2eb8da0a14b12ec851c5a90da1428682a86c0a13f00c4036509d8a961a6c84dc5290b651db622a86950ed93e2635b8f88a12f1a543428fcea127177c828509189fe0eb424c42af854e0abc6ed5087818e0bc47cd506b88be2e723dac6770f69418e27e84bb088e146282ec0c720b713d417890049f1719dc7c5480d901a1eae3ea87aa8f6b114c19d87b48f731ee4406450b893e142a3d9c54f0b69142e27a850b0f9a20243d9905a8f6b1c0c06587b4a06f05ac70c4faf89ea3eba362c4af0cda3f1c82e86c4a03316048444fcb8bae3a9a7e3c4af20c53f0681887f49f170cec7c54fbd89ea142a7bfc0f11fd93df635586c090230d547764585895e0c0c032858501da3d84361480781e23fea3e1c6a90dbe0cec337906b0e05040635486df09f2114c250866d0d821fd43fb881110121f0c3d9880708ca1184381870102020fe42664eff86a23ef2089c4fb02253bee09f90189de31a3436a43d187a201d261bcf7306d528b605f8fe2941b1bac3748536941705ac6fe48858a6e3e1435786d09107179444147478e8e1fec3c983668ebf1d7c7e083649107177c29b475789de1e622c1c4fd1efd11ae7bd86c288c73f2c23b8eec85b31aac36142d788a6118a127c24f021e0b6427e8c3705ad0bfe23583930be10bf677d836c85af0bfc48382d705fa093c16c84ef021e220c50f84b70b721d5c5168a470b060c541398e4e8eaf0bfc16c824f021e13bc16b8883143e) (ReplayFast.packedGroup 6 0x34c206ac0db000e0352412c927123e2094504882705e2241c1378a2b86ae0de2504c2e3104d209648f88252099209e06387fa904b209c06388250cca1a347cd82e71239209636985ab120e0bc44128a228f6b0eec1d18e651412247c51f80c70f6a291c509c2f50ff51ed606387b5104e45fc4d191e50cca1a347cd82e71425209e171830b1446241c412c74320ae1fca3dac0c70eb21d6c791858d20021f2c16b84651446039c284866505c60bc41e086d3120e16bc51543bb8746282448f8929077604c40638825104e24bc8f48f9b06b6410433290930e190eee48f83a30262477c49743a39412247c5258e6514921ed452184f90d5a293406383a314460b8c178890704de16ac369866521560de41ab89a68747114c3a1874520021ef42c687cf07460b5c284838d085a0eec517914b897616a41f047b59cca47e473291fb0f6942de33b91d28f6b1b7c3da91d714222684183835706f209bc1a8890705e23a12524ca3f149242dc36f87b514260c1c0638edd0f9a1634232866505ae1f3c80087cb09f2114c356905b0ff61ef4073914b120d292e7328a091496247a8f0cf870da5476e2b68178a15703c406384650f623c8c85583789497292c8ed4a4da3ee293285bd0b7148d292e52591e123f7031c76e87cd0b1a1194332905b0ff6241c171914094973e4c52550bb81e242ea85bca3f216e29228fcd1f923ef0bd48fb51f9948246bc526514b877a452c51551f7818e41143fd8a429413282449251f58d5243361aa90cca3671b9c1ac91991fed42e685c8ff6a33700140374a09923e28247d8919aa27b45fc7c1881906a61ab48654fb18946031c277812d23663ec4356913d134a0bd48fa513d818e13bc8478ff7133219948e94fb18946031c27780f11f621d642c6913d1fed47d6821907ca36746cc37684ef0946031c17a86ab20f641f27c7c1131f1e11928d9c4ef104a209c495892f097246ca8cdc0c7233647c635d892d23d241128cdc12d145228f647880f11ff624b2514c92b1f2624ba504c91f147a28a45044f2b818a0bec3fd4a099cca28dc8cd8a391f7a1f3c3e3861f05ea3b7c35582d90ff619942c080bf018a241c5078a09059e05647958130a33728dc732861f1f7a1f2c7918fbb1f26466c8f88a0f23e7031417387faa3e31a3418391e5a3ca1b4a8f5c03b012528a65148a3d1cca47ac09851ef8106007a8f6c069003d47ae37c891f018e47ac52090c50d56445c17a8f5f14223e6c3fe82d90b02241c1828d311d060cfc37680fb06ae0ca43c482b70eca15146f251eb9dba1f3c80091ea8fb7020c3ed51eba18a24aa8f4c2f51255282617183051411413676e80c70ff61f2c7dd8f2305ea41344d251e78d1a1b4a8f2cf2b23bb15243864a29923e28f47328a29124e3b743e6858d23ba478e0638464a3bb19948ef8edd0f9a163406391dd05ad477e1ad90ac9e571bb407d835706563cac3864a29a3be268406380f123c61d643ad858d20020b5c07480e705e2241c89e82e322960e3c51451e39f6247867c98a44a3bf3b743e687cf0b1a40048ef80c720b611943fd80e7120e1994171914b21ca26728efcedd0f9a1634063913d01e23b743e887e70f963c8c0638fc90ff604441a082e30da60de4386857b04a6174c1268632947b28f449291dba3b6290c8858a40a3b73b743e7900123b63b743e6858d1f8e24aa51ec91f23be28dc51d8e651f2646bc51e51df9cca249c48f8f9323bd1e6e3e2879aa3bf031c7d787cd0b1a0b5c232866523bb1f3c80087cb09ea114c82d87fb01ce241c171914b125e248435683bd0f791de62e28778a3b7431452651d981e23fb479187cb1f5d475e0788ffb06a63f2452151d58c9214428e9c2e71f3547462698510a39f1a341bc91cda37e1c328e5c16903a5472617380e8a38f1f1c76f51c580fa07728e1d1190f95470682b8742a37f191c36951bd806e0e828ddc38b09d546e62ac869aa36f0c140e951b584de0de2775ceeb0e4146ce37386b1215a1c941b88e9d0db21c44344867f0ace464a8d8c5a50da546be3568efea35b159c377500f8dbe403a8d5c497025528265048906a353173c04481dca16f3b743e787c7216d415676f90550fea132c7918fb0a34f1e148038f83234b205482651a386a20b6a8d0c03b02cd467e35486c0a33b14840ee459b8b36169c29b519b947a41344cf51998e2215448208a210e51465e2a886a0a32b15448c9c5bf0a6d46467bd8edea31f1bcc194518d8b5e1b628c5c10f0261452e03180e322963f628c4c7cf20021f2c82b80e901da02fc03182c903a609ec0b482dca30f17ec7f95185869e3a128c1c1931ca5399625184a9146d348e732845f1a454606308860f0a6d45fe0788fb0a2fb03c4089517b819634e23d4c4610f5210323d5c7ab103145e619d8d36a2ef13bc84751758a521a728b9c557073145c63b087fea2df17941ce516d875a108a8b5c2e91ef91c0e7c0880b0e0545a60788108a2cf3f7c85850938bca424a8b2c6af0cc5458e01e839aa2c30e947f950e5893a10e41c790e4a1d343a4232515f80b205e28aec6e722b71ac43925159871e0b5a8abc6ad21b545562d28536a2a7156c1d04f19858a3c6416751518f5e1f428a7c4311fe545361d6844ca2970e3416b51498b7e17c278bc4b11e2d451e02981cca28b12dc2238518a287))) (q (q (ReplayFast.packedGroup 6 0x3f0627885e50d2a1c2a39dc7290e561adc37743ab9f82400c7d787cf20020c14254830b127643ec3e382d90d560eac27a89c5243212cc39d8932a4333f0480182e3060a0c2c49d8faf0f9e12a4355924111e60eac4e28a2d09e224f490c8eff127d029605280a3003d49367a68328a49700f491dc07901290eae1858305075624ea416c07d01290eae1b883751f82400c25489c508ba0c14171817b14ba3ebc3fd86650f9e02fc09880fb0f8e400492282d901da15ec031882d075624fc3798ef7247644a419585cb001e121c35b905102f211c42ad81cea21b1f7c2c447c9828204fc0e74741807e11ca39dc3bf24951ce601f804308d91cbe295852f0c2d1586290861687e305e435b85730e590eae01286ab095213d41718a5d1f5e03043e587cd0f9e415c7dd87c702761b0c29d910d08fe0e0c2b0804d077e019c39c873b0e820eac39787c90f1a03d41f885890f7e4484371867ca21b130c886524b969a11fa924c0a10229491e25390b3a3863ef2093c711024e1c3a811c3411f9128b63e39001145904f6253843f2166408a09dc13b027a0b7250bc5d70bb6285a920c0f1069e044c79187cb1f823ebc80150b7864a0ca407f81dc9f830c2c182893b248204b418288f301e2271427684b1216e02fc7e08fe2a48b05140a183249f8319947e08edea16f4904096830511e603c417184af216d450e8a18758a187430c0745243895e03a2920cf17138928b62578edf145a03a23d5c3ed0bf610243d5871aa42f12c427692090cb63b5490b523f896213b48e9cfe123a63f8a91ecee30e2148ee37987270d6a0a14194923981f604c290bc69d0aae11b2904cfe31fc202ec8e9c04101a1401626a84d706553bae1a98eeb22fd400e18289369acb15dc0bc4ca39946041472a4a3584623592094c039007a11b2093c6e72126401207cc549039d037606e8129024e037c07c4a098076474a4e2ca35138a0c1450482e3061629ac52f8893208e29b23e0c079015513068018a2287df13041f683ef0f7a1f0402687a09413282451a92089f231bcc7c851ff8b12468e3c6876a9ef703c48258edc9aef16b43294d4f86ae03ec1944a6381f6049a449c3051126271451a8936912728d418583051126282453148939126299e3328a5d9dbe22567bd8fae91270c1451a8a090d5612a41718d4f1f5e1f2c3e790570f8e400407680631126299c1ab8ff72346419a449c2e30d8615ec44988950dce0d6c90b870d0e52121c24a90930b7e298482890230aa60f9c52e4d4f860a28d450491d9135933f629686a081ef03dc8ff82970526354207bccfd1aee0aa46a740dd81ee03740924fa18cee3e8291bc29505b548d61ab8126a467037480a4f61895e3d84074523189ae419c1958285002a0772917c49d0eb23c8c7c0858d0f96041c16b83ff0a11484e1a7921c946b0c2c51a80c5138a0b8c3fd8976a34709ec8d14a35946a0dc4909522d8f761c54862522b8b12019c39f87dea4471bcc80b8726946b271451a922312d548a620e844ca4470b8c3a65211806202528fec3ed082945e60bc800f1a170a141944a35946a47f4185830505c612bc33980cb20fa352c35390410d3d28d64e291fd095e0b8c2c787450b1a28d406287fb1a7a0d4455449c5a3fa0c2c18282e324220dc409689c51a16488c8bc84ef0d56031491451798d3e12bc2c780c50e8a163451a9179138d48a67fb92278cca41b2912c5e90e21488e4e2922181e212bc06290b7869e3bba685c3051a1624d27f8c4ef232d349e07e82849a17031c1718305061647f49088371138a12bc09680e91f361d0c332866d1e46342c7fc89b29a170c14185921106e224f48bf84ef232e24fa4e2c93b025a0d8406290b709de465c4e24aab9fe21d0a4e2c6ed0e1e1c4433285510d42196c7cd8aab138a0d4c6998d2706720a441d183250422342a8cbd0410dce1ad438791970e2142de062896f216e260a90fc6610509437e06f90dea43b031c251921b81e23bba8bcc66f22f13fae90c8515090e12247f55211a426484290cc4d709aa0d6c89b921786b61c9a90ac4f909ee25a2909d1fd018a3412829c4f720a5484690491fd241f031c682520d8cca41a2905c35706f948261828934a40f17a43865205871e365a901c0c9216d48061fb84ea8f530e3c3d451ff99fe0a4467a51fd860a03528fdc69f1b493e8e7d18464a3e317743824c7d98fa47ec8f88e2b0402324a8fdc1e103ee07d464b51f183d207ac6504c7da3e2370c63e81ef1b6d47c68f88c7b03f636ea8fcc1e103f207d471b51f783d207b472d51f183ca078c64051e5816e03828efc03f23bb15640b34eef9dde044a8ebc6e90e210f3e1ed83cf093115ae2b585690931439e87382de954b12a4552500b8a964772732c1e903ea38ba6facdf51cca402c73d4e65852a0a646f64df59bea399475551d38aaa086c0b347b98f723dba8e4c6731279467633790a18dbe428438e5191a1661b0251ec4af147942ae00281dca09b111428b4fb184261dea73ec07d233939961488e7c949b09a41124a4b83b614da3c3c7871035292625b8514947b19bc8c88fbc87470e8c4924a2fa37a0f82514c2e70ea1209639387290d6a424c7e787b58d2e1c322c7c0c523910e8e48f83a3025a3ec448f8a3d1452031c8f843bb8b1e28d21d1c3a3077620943da40db818e) (ReplayFast.packedGroup 6 0x127c3d449dd8a92154436844a5894a1422470c4a5074a10d4302850922361f2a464c05907e1231e23a85091f9a044a208c4370bf6224c38d847708fa14248a884109127205c40c87af1fbe104423a850890eb32846e182051cb51fb62e28555042217c2235c20f23d5028e0b583511c1900be37390410d6e491405180190a5e00bc388870d08d61fb41bc826d13b91fb6292852f0fda419a235d041215a00bc386924501461b9c38884f10cca13bc00986b70d4e21d40ba926511260b8c4648c2b08d6316a449c893108e208c93588449127234c46b88770b020bcc0b58e1090eb410435a90ad005e1c3492280a30a4a1b9c38884f10d4214bc00c927713b900be01784f1248a028c005852f00321494373872906c230b443a85f101360e8c31e926d03ba058c63e4875805e13c492280a309de004c82086b70d4e1b9c39490ad0bd2308c1bc82e3112605d408c88c910ea234c43b858104ba05ac702487588d6231c82e887a88d711ac413887491932324470926f11ad30b60179245014614bc29286e70e520df431e85f118470834802402fa48a028c005801d0032004c82084870dce00bc81f9002805f1b9c3878c230cca491405190ad005e21f44704c23a48a028c297852520821adc37387290c7a17a485b87ed06f121f617a8c2a805f42b48cb924501464104373870f0cca002c2978525002600bc35b861f0be249c493b817524ca21f4616806d104616046428ddf1b5e062c6114c85990a05fc0cb8c32990b31140c08e10985b004c0ba852f0a4a1fb4192820d0016004c036882313f230b46ea4c5ba0d22312615d069118d307e25780c7245a119243ec8c9210e21f260ec4f1074128862a985570e1927e64fc81950312068460e49f9983e066c0c18c2a81471b9c9318521215a1ca482086b50d6e27e41bc8a21138a316c1be8497190a1c3c38684d709de3b8c849861701463712646cc8d1972397a60fd255183d32e66e782011959329e6e68201195532366468ded03ee32fa646c1f503f6322a051c13124d204ac05181dc990b0de44e290ad0d2e0c4a62dc6b70d6a316c38685bf1dc6330262dc559057e1a82620cc411bce32e40fb8e589883310465381f51909310610081fb1b91288637384f1207e2882523c60d089219524fccff120821adc35a86a7090e1b9c856926320163c848bc923124f63b8c13487110e1a13bc33286970aae15644fc8c4102d6242448a8913148e245a620cc8f1c42100c70f49f98e1a1994373871109de135c82086b50d4e42b41948ed513f2310462d858102d625bc0658d1498b7316c0b5896d0196344c2018d1098b705ac63c8c5b05523232620c9390b0224ea4fcc909122a27e40658d0f188235042018c66988334d414e8d2d06ea34024fcc9f913ee291e174919093bb0774802474b920e1d2c4ee8a46985b31040cd8183185931067048181188149ee941926324f64014510527b8dce49ea941d26324621b9c82084871e42148424b90b71e9e0c8413a91b30256224c277928182620dea918c6e72082148435a87290c7a09b49185179a4c64a0404c820b0dce45e2940c5eb013149f606982cea4631c4438686972461498e82086e70e5249f48284c81a502498c64b81ed1901498e0f99262a50332ec6f481eb1c6d321e64381ef040236f2643cc9b03d2321a93fc1f31d2d3fc637387291fe249f62df85cb22f340143884ff1a0821adc35a86e720a23fc477187110e1a135c34b91789fe31b9c82084871e421ca48af86b70fb205cc4498ff124f71a5c93cd0050e1d3fc61bd9041092e42b45108ff109ae04ac09852738aaa1c32937c43d098149a604c827518f94946002801501a54906001800f01a54646253843d2321046631c8f5a8103046404080a69d1b0064005809a9b8b0d841d1837c805f09ec373802f1a77419c388402f8dce1ca42df827b005e42da660c5552482058a3b3c55502c500be92890410d6e1ad437390ad24de1c4438785e90cca1a6493892771eb649a40a1820d04263b8c1bc82e3058200bc16a8767198241a443a4cc1830606246e247679a763a340828cc0805f410435a86b70dce49bc388925124ee49e485685e91eb61c3c93885eb0d321ca42df92410742077c14386f906c21d9c70f8e171b5e00bc2a39273067d1d9e373926f0e1e49443889269041a0de416090410d6e1ad4109927724f249c40ef82870df20d846da927b0ece1e2c19f8e18a4f714fc0a7814b005600a40ca8c5ca4f305040ba80131dc549de182927584d20de2939c7890eca053a938c217057e0de2937c27b20cd494613d906724a149b6137889306f149ae179846aa4a31b9c39490ad232e1c442df926902864944820526984f60c92933c55902c1499680585b2a4c708146dd52618076057a92fc9c50625288682084870dce1ca485691970e223c84510525d87560c4a928c4870dce13c47909250a23b3b5c88e4f2189e21a547908fe0a4a73e040865251a4a60064928525b9b9e322c0ff8df2a4b331dc6d081f31ad9495e0b58e14a4a713c437390510d2a494c3855255831e369a235c4a70b0211ac7de51698372057a818c0f122d240c43a75251890e490492890510026400a929c48723a63f842a9925180360074828524f8aaa0582920c009001641428afc57322bd48662b486b8a007034400f838708d9)) (q (ReplayFast.packedGroup 6 0x772564c6db0ed52b1e1008b628ee7153c0e0876f806a058a0dac1b513e9157656b8b59159e066c5d844d98a4e17c2208c3ed0dbe1042015c55d00560ac428085030ee6137426d8328805700ac3b784d88ee72c941af476f84a62b8a2aec4d904a600ac3b9855d158e05f43b74ac7805613645bc855d82f605cc0b8856d00a615745af81a1158d15760bd819503262b2226cc9b909fe140426c855d174609b41ba8b4a958b15cc0b9455d89b22e8c27f850306de0dd40568b11049a2d1226ccba316322fe4015817b09fe1404136861915aa2b1456d8bb716c213645f781a315de2b7226cc02b02f615b40ba801309fe140430c814109b613640ae82170b6617447ea8b430ab92b6e5fc8b1900562b5427f850104da186456d8b17178e2d9256dc02b16322b54126824516fe2b2e1b98b40958b00ac56a84ff0a0209b430c8147158a2b6c5658af7033209145c04acb805613fc280826d0c322b6c0bd856d02ea014c565819715ef09145be4acb848a2b2a56dc17b15b62eda56ac26d041208341058ad495b706640cb8bef13ea2b7256acb6309fe13f456a8bb515ee10042268bae95ab05ec27f84fd0332065c56a805302ea15b45818bed080211345f34ad589fe13f45618adb0802113456a4ac582f62c745898199032e2c8c4fa8ac496332fe401584ff0a022c64136861916a92d965888373163d2d565aa8b65164e2dd411e8b8296cb2d94125823f162d2d9658a824516c92d561048b5516f2092c58e817f16252d565ba8bb702fe2d8258ccbf900562c645c58b69031a2e4c125823d17362e5c5bd4b4389b6124c59fc2810cc52cae2b68172963701640b84ad795ae068c0cb8b5e95af2b5c0cc8ac695df014c0b84ae382f62e8c5df819d033e06145718bf313ea2de2564cae300a605d42b68bf293eb014c3c5c56d02e91dce3c5821f172e2e7c3b9478b89fe14047698f150ee71dcc3c58b53032a2dc23c5c18902fa2d7a3b9cb551726060c5b4476389b6133c912402b93722b24577836103be13fc2808bd300561e2c3b989f5174500ae4dc8aef0ec60d840ef828700560adc1618c03067e2bbc3b184dd09b61bfc58d8bfc805700ac0828b3e963708441964aef959226e413684ff0a02186428180ad123623bc48789150bfa028459349f584ce187c30c8bff09fe14044fa476f96a608cc5b047638056022c10e89b906c2077c14384ff0a022f845778bff0c322e7c30f8de700521d8c3b7826717452bbe5f08239174527d62ff89f4959326e4015808b02a229341348305043a2b2458d8b2b15de08e45ff4aef95de2d0a58dc08316352fae1a8834f132d2f1e1218241164d2e3e1838ef0964b0dc45a84b1b89fe140c6e28e0903952bbe27e850302612b267698b9f039926e64dc8b5093eb17f44fa49b989fa140c09a455d82ea004c29b44638dbe118a0a5c35f065105260d7813980a615cc0ba402b83be26e409c802b050e396401381490ec61dbc5c7814b00c6094c27f85010a0615745cf8619172e187c0e7826706c22b241af8bd891c31aa44704ac98a02140c1a58349132d157609c8bfe8297094c0a5402b827226e41298b8f0056052e10f8bf909fe14040a58f150aba2c5c1138b148abb08ac70f414b970608ac593402b827226e40158213160e052c561439f973e2bba0a5c4ff0a02140c78a8aef04622b9c0418e08805704e44dc82531cb22e3c0ef828709fe13f4112807d00561dac3b1878d0ede157456e8bf502962c9c11a8bd51592099c30f862d0c5e2fbc1cf8bea95931404281836106bd157603e84ff0a062e7c2ae8ac9046202b4562455d8b9613fc280861d0aba186430f8b9f172e052c5bc8231045e2c9458f8b230a820c642c48b1b0772140428182d106be2c74227c30500e9052e27f85031c1100ae0a5802b0a822f1a1cfc3dd089d053627f85010c3104e679089b8805704e40a6814902961514015853f0a820e7a790c4ff0a0608e47904bf989fe140c0564be189fe140c790455f8abe16221cfc39f17d926e65d189b904162c324dccba313722f6427f85010a062ce41368373015a2d2c5c3824516552ce6280850306bd26e65c784dd09b60d041958b390a02140c1a8834f0686265c4dc830517160b4c5b48dc5173e2c641268b9a9673083410585010a060d441a78343132e29344dc439f95b62ce45fc8be108d20e7a805c4ff0a0218f430c4f21815a2caa769c4ff0a0218e430c4e59971e2d8a5cfc4ff0a022e7a6f3cb5304622d525cfc5cb1cb12e5e27f85010b96159c30e4b8f971e083c5864b8f961a086c10a8de7172e2e3c0a884db099e3b4c15c8713173e1bfc48c4ed389ba136c1964de782a23b4c6f38f20a0070d041954ff185720cb26f3d0031fe213fc1a981150eba3c8c3d787cb121e379c1f6850908ea104a801c50112353fc628188ee9e43054427e89129da708ac5c34e598ae6187270fc23116c9383639e87709c13013c0544de789fe13f44898431121d37562b98f38805300a40a44dc589fe140c041805901610a8e14f82a31bd534b60138ed29a4b17141068f4e9a2b157c29f91ff1a2700a47694d119e5e0e7401b81d49983330469282a91ba1330614982911a0d32e624b90d30e49321632d828498b700c491d4a99886210e454c4c2d8b7e17b2615c4b509e21a2c7f0439f87b2153401b839e8f53) (ReplayFast.packedGroup 6 0x72c7a281d4964f14ac1c4852f07162c9a83ec4a120f9495603c923b809e029a918c9c504d20dfa911cfbb0e41454e0219152a3ff0af48fbc03f02c947b61ee85b8976b2ed405f8e58a3bf1aa486551cf807e3e3a8e1c079014d01a667e806903a946965aa8f2f167146760b8817300ba15da8cbc4b11ea2435c26e519187aa22041ce51798fea45a67dd8a98a2ab0dbc6c8441f8762107a8a6c13f028608722cdc1d50b36453273bc2931ced391672482931c8945360ea81cb0ada3b9a613c359184e14528a5c151149942fe1e990bea28f02ec1598284a0cb1284832512b8aaa059288dc5c50bd9443629385eca1f709b41bf50b7876201a41f3508785f61aa4836505f809e01b2680cd011b0140f6290852d0d35340668080e318312fd60e68bf503a9407e2ab803d0741402e7d88ef0a007120c2754feb8cb6300a7dbc5510aa611ca7d8c5230a5a17b2449c3ed0862181444987209f4710c42844f8f8aaa059a7b1c35317693c860ec832a9bcf379c1bf4f1b8ab2059278ac6a923393bc62a8869a8a3b0b6c16f827d0aca1472743c75b2349396617a86ab0f8e401c76f82db0cca09ec1644e579c7238bc0fa8dbe9c470dc46c64e1f8dce1c423d0c7a12219382627384249be30d6477b4def84aa397a67eccfd03a9379e17186c09b8b09b41bc45e18bc214da6d9cac702a233f68a3806e948f1534523864e99730d641bd4cab8862257a627c35906f131361f3914d07c9309e243912887f3202c2c684a10cda11841fc87309807156434e4bff884e10ac1d6845097fb14043798f1b06552fe617d903c87f30fe43804bf580a605e25f9c52119f92fbe09f82c492af10e44ab4bed895e03b436180630af6074a17fc4b305fd2f9e0ac82ce97c3174c332871297b3099448c4b0384be1aa42fe834b16052f562ff91fc9793407c1b44bc7800600140534bc1896e11047d24bbfa24e104a075c1510d561f1c80380eb1dbe2ede16d80bf0cca09ec1664bb581d23bbc3a184cb1f6d2ec625b8441075a0f841f4803723d92ebe2578ba386021b0a5cfcdcb16e238b2339c6730cde19b4528467394b219cc5414b9b8712115c24c4b979956117c62e4b938a42149c2db4b8b989a3ac40cd8dee970f395c72e845f1a392e0e7458d3108be3a1a5c0c04f006201c25bfc43d08662582398c4530f7d1476398851c90e321b4438801e8fcb1f9431a4b7d8d6a0a125bdc4f91f761ef4261910081d71aac25786bb0f8e400480382d901d60b7c2bd806302d2073c0e9815106212de6355926a96270c2c5894acb8b8a2b2a563c305158d2a663568f62854f10f454c42a3854e0a8a5bac35d24452dc60f091f6954b12bc5524b6d860e473a16cc4af05b12dae25790fa96d312d489547a187061e8208cc56702312d9602e8cb896c701448f2446b80fa11aa5b0c03522d12d7e25c8e9c8fd314043f44b5d89f2417a26ec4b109b92d660968fea96ab0b0c8ef4b5389de43ca3b6c4b30ed92d46376903e8c6f0a047f4450785de3de221fc507087e1f443f386368fe31adc35a86ef1f9e1ca220fc4550fe102162758085083d2d2e16782c50cb61a6a473c68d0e19222644388890bb6239a5a1c6771f45221e2eb85dd110d2d06409880b0e011eae21987aa967312c42768fe0961b2c34613818f033636ca593c61508552c7e0058525162b06e40b144e989d21c42474c5ff0c0a23a2586cc4f1c4606046f847d593f22c343ea8daf032630ca589c26f0b56074a0a3c1471902080c643431d863a13aa588c6ed0e2122f6218843911792c364fc8c3d1b9206047024b07870e0e248a54afb83761cca57bc1bb15b52b9e25a846c95c7032c0788f8e959708342f84ac782a209a40ea49b981c212623f1c38f1151157661685ed0b821c9226ec4ed08d912462cc915488c703c4231439fa38642c2126d05705b904e62a983a08053137426d8029200604e41268b3906e613fc28180ad1621093627f8503015a2c7a09cc139005200ac1cf824d048a2dfc5658b38873f04e4014900b15ed09365c18bc9047a07bc0f481f116ea2c1c5b08bf5034a1d9a09cc029163200ac48f824d06de04e45ff8245170d04e627f85010c3209bc320890702720e7c11e8b7d031a2e0209ccae3027215721cfcb7909fe14042b9839e849b00a41268b7e873f05d430e800315b909360158b19123e13fc2808245047a2f545b6861904de2b12014cb1900560a1c26d8b411372093469285c5201642dc0ee8281001a001400c807d073e12445ae8bc1163e2f5457d820104962db40bc81710a3e05ec13785ef00521be43f14491849a2f4c5a08b430056402c2e284db216e0a040ee800500320e7c03e8ac716190e7e2aa84910376058a126cbd317fa2fe45a58b430056081c101824d16262b9c7948f67162a0924593424d849a091c5a88f67073d2d465b08f2916e92d2e5a08bd8968700ac1a78b42968b0adc1944b438a02140c1a889a8892317140a1849109263ca42aa85790a6d2d06280850316a20dcc1af4b25828a050c1964b2380fa3ec258ec6630a6d17462e8853696330d844dc4b178a4e0772581c36b1ee61c823fcc7f906d52bde5e98b8703e22ff2571cae315ee2d7c0bf8b7095ef06340cc8b5295c72dac5d8818316b11d9e01d876695bb14840b14adb8a9e2b5e01d816295ab195c13e4acf801a)))) (q (q (q (ReplayFast.packedGroup 6 0x3a617680e8a6ab15342db48c786b600ba08bc0a10692045c4638bbea6a706040c98e06a6a34d1c6268450a69f4d3c9a88d0f052637629a8c2a9052234a29a7cded1a720a5c73d534d98960f0c749534b875e0f9a9a4c2bb1da94d1e25d84b908a14d16007801501553b2e314862d1d954d0e0028083263126464ca85d713214d06078933f8d561e0a99ecf3502ca153c1f350eb894e43aa99dc35d01f644a477b8497220604aa99cc25d1c01496e01a91f78a9e059206cc45b08aa036212ac2551bfd41ce2788fc120e61c2a8d5c2c323ed3ad60248e818046019a73cc5390ac60f14315858890eb21d492d4e7586ba03ec3798bd71d6a44a46f1c085235523261f888c901be04aa6ebcde31bae39e414e8e749bc7378c6f5828b1d01378e14482911bc54a462579290a60b1acc35785371f0a4c1299bc60d22b94a867dd87ad0c0a4a8438d45c18b8a17041954ae78846109c1da80a68d3b1a8c573869c9bbf0afc78d4d599b82377c0c48da890eb356443a81f503ee32ea43acd591952080443a4d59840608140fc8ca09aab356467a845f1aa94cd63738fd6a6670d841778edaa6631ab416f40b981720342997c45508b21a8a996c34b21953f4e1a18fd2a4bb4974188532b8d623c1c86a84d50c861c9220bc4170229386e1a8816b1c354c2637987249a5f4c2454c4d079a5634bc1558d06a653032c19c8c60a64f13c43458ff6a64b17147a751b9a3720b22991c0c709f54c861728364a12f168c2cb86ee882f1d7484b87af08ea105a92fc011002e029a8acd25f062112fe24f915887df12fc1f7480f9336203a516c2f51459448e25791229e83128c7a04cc185ce330298fc5970da14c7615c865b0d454b0604192c0a63713143de5319844244ac10e53178d661b627e6cfcd21614c5624881d4a6271b7c3825311a1e22afa987c45b08b20a123e2c7c50cf13a763588e9d0da216ac186530d85e21fca5f3c30517cd3bb63568eeca61717643825309a2ce2062983c01300320e240538424a60b16743695303860e0de2950c43125412f8609c83e488c311845f08404858b054416251bb88ae46ea980c1ef1c5d46e68dc82c4a447488c3e54bef828a2fba97fc5d91d4d4bf62d683e0a5f709b40ee52f9875646d297bc0a112cd4bd603a85b90fa94bce05f92269aef09bc6bb50218a6e0fac810504b81e2412c28451fd81e20d4c93843bb87763b728a8c43123fa454428452f19fd23f3a842c6ab05e64212977c00900360342976c2f5145a3a1a206c10508194bae3738fc10fe14ba67f1847309663cba3f8c7f10e4d4b9e17d830313bd4b966ad817d1acd453e35582ef229d3eae7d592db06cd4a3e01f80d89dcf3e249478ee70e154b8e18092d6a2e335d41b18d8ca29f3b948b89024a1af11b486b8fe2894b0e9425287cb0f5a453a970c03f02bd4b7e1258116a5bb306c6ad81811acd4b6e3c88f811ed94b661778b02a5af0c446c152d58d323d42969c0f1018a3bba968c6290e4141de34c9076a59f03c495c52cd866a1f4a965c4d50e4d0f2e1d2842f07954b2639286371f9d42161a79084a58f154c2a88fe08f070d3c3c18feca58b00e406952c38bf245823aac33d0bba1f4c3aa8704a0cb149c2f74f9da1ba3e748325289809e007a1e4c66d079128961b48a2502154a0e4b8838f12b5141e12f897e81d70bbc07580f10a0e28ee1a28a268a0f4acc12b834904a6141c1b086bb1e2e360c18a8a3b01e24a240894a3ba43a28ea521c03301a51f163e287ea8fa7024408540eba5064acc1a282ef0a0e03c47bc8ee5144e0cd43ad825314860d14177836101d61f4a56ec03b00fa083c56e81dca5830164053529982520252380c40525321c027f3c25f1fce044a95fc7a30c1a111426984d5084612543925161885e458295ec7cb1f794aee1808eee8ff3097c3fc52b98692097c5134a3194621ffa95bc41b0931141e9598506a56b1c142638404a3f735d460d81931ab5141e94191fb0a0e3c5c5365283894e3ef43e587d71e46415c3cb82ef25050f2621d83c8a3f747ec95992b4a3f747ec5fc893ca56b2994283c3310a0d4ace19b8506a3f719b435d91faa5071aac1a29282a5632c0c4b952af871e1182956c2e912610f261c7857f079111862508460a55716b40ea4f5d841e3d72954c55307310f2625583c88827028420952a78d2e1a1c29b47b7888a42f22ddc4b7088214421e4c4610f6e16342dd87f707913c3e78786c0a54b1bcc5fe832b0b9f173c1fb480d80c64a7a205c80d08154a8e2bf82d89ea312c47a852a188fa3fca94fc4b7075a11041f1529d97aa250a94dc4b10252465a517c441075a12dc5178bc097b32f6450150cf8f260daa2eac5d5219d1e8e3068445209a1e8c288447988f21efa94cc38d0cca2ce294bc38d08092d0e0648b42a52b07846f652938d564a4617786c0a51f15242d84a3f84be095c51f528d84b6097c4fd47d393fe1aac3e9528b859e15445a5528981d61d6a943c6b70e594a161aa90dca507045416f823106d5402677781130526402293dc6ab095e1e3c3c990570f8e400416d8edf053603a25eac43301422f52938c4330142045c8938bd4a4df00ec78d51758a3e45d2936ce810552378a660ccc11bb639cc14b8d2aa4d71494299869ca4d3149429585b2a21b147c88652658a5614cc35c8b9aa4c7) (ReplayFast.packedGroup 6 0x2dd4244897306a22f5a252c391128a20ec4b7880112d604b447d80f11dfe25cc7c886a705ea12943c18910894b20ec4b78eff12e60bd441c883d07222514400896b106e25c409688fb138a49dc1bc892504a60d3c19e84a49dff0e444a2880112d604b447d883b12de1aa41a982f522fe1d6c3b087c7200e206c16d90dd04f625c483390b89003141491c880112e63ebc3e590571dfe4c344884eff907625bc17a8391128a2714699c3511d09200641d896f095e0e444a2883d10721bcc7c88df106520cac353827b0b960bd43f090510f961f3c82b87c720020b6476f92431002199405f8be7122133de179878292bf469c8424953867a4c2a41dc47512d612a41c889451f2625cc356883b126a0c1c4a986d30d1a3bfc4b849538722251441d8935060e254c4b685a90b5616440b98cf700ea24440b582f1185d254e23a896b09520e444a28f9312e61e6e3cd8fbc90770b9c23a874d12d51f9606a8d3888eb0e444a28f9312e61f9449a8fef025a23ec07880c5107625c427786ed16a634cc19c8925244a25b4216835302260b9c777875d08ea12b43d789530882461c4af4d33872225143f289351fde031406a812d11f63e4c4b9835305ce34cc1b88d2a90770e444a2883b1fdd40be19d8fb29fdf1f9449a8391128a3e4c4b98fa712e20cec7f788fb06ae035406283511a653fbe3f28935072225147d3897106763e4c4b98fb386a63dd23f2c4b9072225147c98973107a20e41838e7512e21b7c7f7896d205e14641bf837b085a094c1ab88fb1f66175c2fe87e4a05f20e441e8391128a39d44b8883b9f2625cc096883a9fdf0e444a28f9312e620e441e8e7512e21b7c18384b91fde04b447d80f106aa044c3ac875b0ec23e04803881b0fa6249413686ad261a1c8c48885f90c0a16ac4af84450ca51f4e19e87d29fdf0e444a2851921f60dfc49280990c923f9e048833d0bba32ea73ac4b9060e13bc473868d1ade4b0a5ebcbd7233a3872335cfbb20ae0e444a286a922021c8426586dd0cd623ec1ab80fb1bcf40e4194466ba0ae3c8c96f9330894b3a0c72f836f1d1d0e46335839112d612944b986ad068e39d44b68fe70f961f5c82b8fbb0f2e1c8481289351fde25bc7db8de69fdf0d1c35682ef1fde1e02812c2e520e13f9e1c88fd19f5e25aa3fccfaf0f3745a43e544a58cd60e444b584a512da1e6c4b790ad068212a417687f899570d74856479b894a25b41c8896b094e0bbc3cd44a58cd60e444b5883d10721294358909312de129c7de87cf0f8e41d494944a58cd61b9c1c8896b205e1c9c4af8341094a25bc2538fbd0f963c8c9249358894b19ac817895f205617e41c8896b107a20e47e890a512a632ac2524fb78bd2239a335c66b26ca25ca335c66b12da39d61c8896b19bf12a4176879ba6aa3ef2335c79b11f64d744b7839112d61f843eb87970cd625c23cdc39106c2043c3cd896f01d704d4075479b8722043c1b0935b0c1a02b44af86e1814204d466f43918f3625c43708973072220ee40388fa8dc31b843cd8971072223ec075896f0d6244a4984834101e23b9419b875d0f5e20ec7f3896c907712e428c9063265618ec31f90548f3713bc41d839111f61e6c967896c90770bbc172896f211e24d241bd33509de1bb48cc46e187223edc47d43918dc225c41c8896d0f37410c6f346e1a6c625bc3558fa912e61b843c787930f5a1f1c8008baf16d615ec031839112da13f41ae91291dee121c24b84950bf218341a1902712be39d48b0850d07d2254a370d3630cd725bc19b840585de40ea1c8d36312de1aac177883710764dac812895325624da43c787910f261e9c405900126da25c419b84af1dbe2ebc0748b6b0cd6199c2bd857d0186018c5e0895f0bae0fbc21984050e0a0e44370879aa6db3b7c3329334a5634d8c4b782ef25614dae3ff879726d34d8c4b7936785de3f4a9b1d35d12e64d8c9b2c9711f531b7c19b8fa8a6c74d744b984ef211e24d49b0c2f7018a0cc49afc6ad068e3eaa9aec6b12261415682a8952a6b71ac49845055a0aa19529acd13111f54d563eb87971fa54b0e38786d30daa15a45064fa985da3ea28d9cea71bda07b471c5197a0a240aa82ac4450c9e4b0c4af504389de3f7e2f48b109f6f0d847c1c10f025d104e3a787ad0825379e4928099066a20660488cbe8e3317a449284ef107a20e438c812d013223ec0488cbf067224d47fb91b3211e19944b9905512dd1c6627785831e0e145c243896f0c7640ac4b986a9208613bc826895f07da1d5c4a983a50a2e10b438c860520911c6627785170c9241344af875712a612b42f4837d0e320d0487f4719902a20643e38f830e323c1c28b896f0c92379a38cc925099604b404c88fb0122044c38c8cd28ebf0b943af81129e933f7c3f04d7389da22048cb4d6f8d2235762a486d29aa31ac43954cfb9f6e11cc7f184b32275174622b845909be13842e84cf7922201944a9479d83be17c233dc45f1e921e7433d4cf580be05d402e849899b703c43c14cd987b24d5251accd91ae628d466e4cd999b208e41258d5c99b3336c1198cd8990f0034002807098db08443b94c6998d233ec67a817d19ed31a66368d51020a31a2636cc87020a31b40be8c6a990f35bc0be8d6099030034002806c98f73204643820703e231ea9abc3df00e90f6e36783db0b71)) (q (ReplayFast.packedGroup 6 0x4bb441d892e969f0d8499383a2969b0bb49674a33923e4de43a549a78e96269c097499f9f764cb23a5c92d229e13bc78b892107723e9c519874b125e267c4968f171f4e44643a1892b218a12923a5cee71b3e1d2c4e291e91b0528ce8a7858309363e9c49084ef209a28cc613892e94672d345a7899f22323a1c35687f508fe3fdc1d286651dbe28ca8a7c9211f4e13bc48f914f2612145c04c937f0dda31dc7fc87111b1a19248b88d8305824e060828d04a29f23c4495914f12514dfe8ac93331b054df618093709dcf1b9c7735373818a4dca9bdc17f1c9d4dce35482f926e54de61b0812e8f8b478c16b85430f89267e4cf89a4a6ef106c30c537386623eaa890c12d1e2d430635582d921822daa85cc2f5104d3c06780810ca14f1ab4449502985da0d1c3568faf21721f2c3eb90570f2e40a2824c6931ea111e636f86a908660fb489085fb209211e44094921924229249b984ef125a187c27790a6a6eb0c048235373a28a24a28fac0d51a09407680e85829a0f03c48fa49a7825a341c4d34e4d89721e6422385a91f7e13b436984951c994dc61a4921ca6df1ce48ee457f934626942bf899ca693050409f81cca37b04840564e4d87c20fa42ab91bc9c1f1b4c06790be9c070bb48344327864e0cba6eec65b2691371e35985910db136b66d68e4d1c1e05f46ee4dad9c06371c0c28dac9c0705fc0c88e028e1713c422a8c2b0d1611bc3698f6b070e153402092ef09261acc35780b90a6e28343854afb95f60b1a8e6c68d239944be019912ea39b47341bf4fdb9fb6288a5cdc013003a03845cd536d896a1b62924ce11032a37f2618c8fb186146b61a792489aa31ac46a891ad0e4d4dae1a78f7499cb37fc672823d1c554da636787d4a6cb42442da40d78066035a9b1c04107354d66254858ea1fb30ac34584f1144243f27bac33b1ee94d560b98ac50aea1caa8b6c173163605c4295800301b9110e221916c9f1703c47c5533ba49e499c3864d0786c20e8c0968d068e83499c3a0815e8ea303c43a8532ba6763a5a985d20d1ff14c260978f16824f13c437381269f9f1a047e747a38f46183426a915aa5bf12b41d281088e173cc438552d1938a0dc478b52c38b7e18f42f852bb8a9a44ea28dc62b0d7a0f140d1851a9abf063c6af52b18ba6077c04c925895ab014403640b381662b526cbc45f1b2d2c5601a8b14a55b1abc14252a18a5a1a8a943cda51b3e1af46c1526d8a5a17d291ac1df0131488e1a492baa3e31e4c20251c985ee1d328d5cf2508e1466602c80aa8e83010c3a05187868a0bb490e50dfa1be1262850c66d0d5242828b0cb8d0dfe2e7287dcf6d0e3943d619e91f085af031c16b50cf89e211bc3458c2b0e16010478450b9a4463eba842c6b1225141f61178e18a0e30c04741506581f613aa831c6d10daa12441865055866e0db281dc1371b193fce018806f1fdf003404a4fd1818e041a7e2c12d0b053cae36f92a09e4313c4275474f81e20d3419b810b0e9e3c8c8be4f1d864a0cac07e8c8491270d2c4494eef8fba007a2e4c0c91ddd0fde2e483f69e2b40048674eff8a3e159c35186d087d312ec1f44ea3883a186274fc55923560c9480282b90cb63cd434e4e998ab246aa74bc0fb0de60d741954e95838a16d2745c6a90e4139ce0b98ac5250d37a67548e39047e38624cfc6a91a0e267c06382f5104e41f44d086651ff1341e6f489a116a2341a6f4cf170dda20ec4d486ad06c20e8c278903f0e1e2664332868b018a0b9c83689a49ba71a3489a4dd19f8a3eba6e1c6651b5536ee7dd92d09b5713c47fb4d07a3e6266251dc0f1147501ee03d809497af05140a1832e935726ac1c789ac976b242c13189488fc71f8c4534b71a55a252a571c51f20c92a0681e90f4898b3c7426281248ce719cc5488a810cee295a262c66d239104262c780c506621d0c3a287bd1f021314084462395c6188c74a86211d2d2b8e74c8e9f0c563a8a4b9c97323f22dc471549739b8637a40f38dba92e3128c07880cb1eea3bbc1508ae292df12d427892c292db3a0c6f6817f1c3125ae6b0818b182925168ce8e18926b01d496e49119d561af475048fb832e062c6d542af9a0e0abc93642ab8556374214cc2951bad0a3e14c828f054a374a14ccddb053239ca44ac1bb1df520f6692870c90770d640174839803e3d1c79047b58bca1ed241bc33105ca3de2400c541040a344a38cc12d246919ae3d68fbb1fe611f438d41258722251441d896f024a24d4252897306b200bc33544a5824a24d441d896f0cd61294277896b024a24d441d8f2b12dd129641d896f0d52049449a84a512d6129c38c8ff70cca0bec44a86c08e3320ec4b78125126a19ae4b8869f0cde0cec75544a5824a24d441d896f05f64564252896d0cd625c434f866f1d1519ae0928935107625bc2578ff70cca45e48b544a58722251441d8125126a25bc17d84af06a23c544b886ed0e321c42092c4a512e220ec4b78391128a049417a835912e60d0433587f50f963b7c3328ff709de3f42252c391128a04941ac8973107625bc17a835711f60d042579285102a401c9868911138a2ed2092c391128a12941bd837d138a00a4488816b024a23ec1a7880112e63e442438bd6900320ec4b78391128a12941bd89c512220df4014812512be23ea092c91102d60e444a280fb024a) (ReplayFast.packedGroup 6 0x21f238cc72f086f10dc7c1809e886f14bc295883b0153184c422884f106a17ec04f810f0032004c05493a6878302848754117886e045a04fc09f107e208407d801900261c64460839110420f0445f80fb082222e435582f520fe3c5c454471981561c62460c391104223b407d841106c22302160c4dd05822ce2476c8210782238624b9130917f125c07d8411025a047c45f912911830e1c180884b1f52444c26e8b390d564bca45fc12d01f610441c388b90d7f1aac17a9047115213749798b388783208400c801307820d7405590ec8783208407d84110a060e4435d9265093612c41e086bf202a3b8445c88a911760d0485046bf825a20c21e0c3910d7620842819265096212dc35f850f0016004c0378361104203ec2088391222614cc35d85250d3620d41c3852f0a5618743028c531d9e3b0c75e83c1117d1afe1c886bb1042140c93284b1096e126c07d8411106a3b841a086bf06c203ec2088fa922251afe27b88cb0d56230447684530c0a0e9423f88151d15027e41086bf013d22f635587bc8d7f438c1c884a70a0a140c35d88350032004c1ab88bd097a4e4c28487cf200202ac87686bf220e125c33288e1168a0e449bf93a4968b14ac2978019002602ac87684972262187441a939301f61414376844906563b0c0ee920711d122f61ab8019002602ac8768489224a2d141ba835701f6438c2828391106a0e1c29780190a56004c05590ed092e44c430e8a671fc2135466e88bd089223a47614b459f460d5c07d90e307221aec1c38019002602ac876848911262d146d68a671fc136b62828387003a419c45e84491b5a3d3415984709b5b004c2958179001601bc6d68b4f10452d168a884d520ce2d1415c8470a2a33f84161846ca24b0d5c00c80130156298a871c6bf0cca0e442538835070e44942598471017e10c48718508a24b0e44874cfaf0f9e40048628124a0ab117c6334893870e002c00e80d124d611c235fca5d0721105606390e8813f20841c88835013e1afc20a88bb1f463ebc3e58fbb0c0a415220ac09f07221afc41a88930fc23e8c476830107da10c420a4fa389e246ea449c3910d5220d43f087cb1f7643fa35fc09f0722129c41a88930d7e2332449c391106a3e8c35488929f47129c45486bf8d7e3e8a889c8bb119a4dd447650558d52444c390834b117122fe9cd88be8f5b04dc53144158fae1e5c3e587ad066e374482a8237046a1052883d0c5117d027e379835d01f60e44253883522621ca424b85f90256027c8a850a78262341223ac52f0a56185c6f8439188ea0e444104cdd8a5e00641bc92fb0655335e0508cdc88eb211c853938b08ea429c4238013072200640548835018e002c00e938b01a6028466b441189fa0e2c22b84ef22490e46208883f272a211c883938b072221141768b071e8220ca883c84727164e5441a935d109e17ec1c883470d5a0bb48838720a72b429c4188019002602ac9d650a7907e104620888469e57100c6654c7b84da4c0a208c835086210444228c7b1f26213c85380fb06ae42c43e593951e56212a9cac533003a1bb45b68d0aa14f31ec41a84311f26213c4108417814218141aa841698f720d44188c7b104210c408bc3ed01e2045a63dc83526ba213c8538830882320d421885050a5e149430f844d18f6212c2f685d70822213c7c981371b3131ee30f88350862141463d9395109d43fe1a390fe900717ec40146fd8dfa3db29d9c34122f94ec619b9312a75f0cdc9c1c2ed27053f2e19b8fcaa75b03ec38c53ab86061fea9d4c66d11894e9e0508cf0a73f13c41c3800b003a4e7c23653a5919a19b4476539b8cda230297ec38700160e2400984b725fa111c9cd53a382a2073a9cfd39f1fc14e861c3800b003a137459c939f8d320342397c72f0b054e7671c8e5f03ce3a9a9cdc06d07c51cbe243872f20554e6626e8b5516714bf61c38389096e111c97e539789760c2c8c65395906a14bc295861f0bf6184c2268ec2a72710d44194c7b8e5e45720a3c14718f50aae6eb939305560a3a9c9cdd705420a3a9c8cf8125992c1e2238b06a71f12e450f538d870e237461588c4a7170e1c005801d09ba2ce434980d0a71313bc8ddc6ed23754e1e1a6917c8667128c1998b42a70b031c0745383868637429bfd131173546ee28180fb2375496e0e0925aa6f30d6c1bd4d3b895246ba231c35508c5136e27084db0931133e26784d10ad5325663f8c9503da32c2274c4d709d11d463768d3a85f712bc17d8750a6e713c47f045e18bce1782996c4b90da14c767498d41020a331a967c559263949ce1bc837f024248ea8f4c2091629476e0de8ddea39b0af4768821ca2f3377c36841e1993e31fc0f08c94a1430bd48505171a1fa0e1c61550758bd241d28a7c3072399368e2fd8da2a1fb12d487e50cf857e49cc0b147339f2a1cca80cc30706fd3b9e0c88e06984f45e480c4b4f8396476c0ea4a3385da3f4a491c74b125a2d3c80e891f124628ca5a7c923025a247c519c2ed125628cc995892e94670d1c9b9891d16a2269e7fc920d024924963c98fd292472d4c49284411f4e04b43ab89231252247c13b825f0bfe39bc6558618924b249437690ce924b24947d3812d123e0bb42778a2320021e4c655908f125e24741a390248e9724b43a589a714660d841d184b109de309c5a7892a984f))) (q (q (ReplayFast.packedGroup 6 0x42864c7835514012dd621e89148f7f45543df826916ea2fac6bccf9306252dd68aa826916ea0d4448d487f869e263a3dfc36f04d21efc43f8beb1b2121fe1b787bf04d236446c6835110fe45b46b3823b05aa35b46bc820b0566426e9c08c768f7f0dbc6c88269069e2dd4477474f8de63e221fdc34d21b611ec36f84f901e24e1c3a7875910161efc1fd93b08fe31bcc3f8432f8de60cba72cd0011cb202fc474501d81aa30cc163500983ba46a407f84ea9b7332540f982051b71378e2468de2a00712ec35890a29f070d5c1bd4f2b861612443694f1996723e347a84ee1888a4352492c2ed01d240044924bfd86ba2ff2767c04f083a3b02761c2b91e353b0604180aa9d7b1cf47404eb980060e8226cc51f09b139c662c92c298e719fc3314b1d82860c6458e41238932015c09143c1878231ca552c4a3154934de69b85b89ccf397c67582311c31396e001912c8d3b3a6434e4e4f800a4422715c4b51c5538b61c4809f187a18342154e2b9c221a3c3684e2989aa14525a1c4a3168538462a6854b1fc1381679192bc97932f243824dfd85da37426ebc1331b19372635884b916be152c36c4dc1851a34e26d9d2ef269d36be8af8e188d3b3cd42ac869c81f3155407c4c538aaa154414c4be981aa45ea5edcc5317b62fa26d6c3d521ed36a60828bca9b4f07fc5e24b37966e2fdc22f8bde97530b445d44da388062f0a22bc14308b2115c2e285550a6d366622a91529ae735cc59e4c5387fe314a6c9c1cd03aa014e02990d29ae704145e74b8988b2115c8ca4ae181c62b82587c22b161d2b365668b889ab3038c59b4bab89c613841964ad195a22eaa5b9c2d116e534fe43b86d90d4104e622a845b251d00de01b81388b1314fc0c185630b1134362b38d0c9a6f15341f14d2389a212048ea4a398cee19bc51c4a0f942a19b45074d0d88b2115c2a4919281b316fc30b403980720362684c45508b6290a66ec03108ae116c03c928899af115422d92c495a32cd40718ad0959b2cbc0718acc995312048014ca183c632ea649cca919ae324c0f88ca099af081c0f98e2a995332a471681ef1cb532967978e991fc1317613591a503a12f6e2018bda98b3147c290861498a710045ef4c3d8026006405342af9d9e390c11f8e26854b0a946638eb908023aea152c2a51d820ffc66842a587fa3caa151c083014d0a661578c3d054634241528d36851f0a641478dd6988b003c00a80a68557345c61c80e31c650a6614c82aa987b0abc151829d0542343261dc373024204ba616c4ef18590c7618f831c986702ec0694c2f84be25d25cbcb97194907860f08c2f1b8207946dc4c2f83ee07ac7144bfd81f6463a5dfd18122b92dee33692ae968b20c412f8844964f01e420e919895ef190c91448ed80f24d0a20ac49d082923a625790e085af128c16b48d3896235ca3bcc2110ef12336096901c85371ac499640b3853602ca465c4a323c523160e49356918306cc59548bf89de413238cc38b0e3121f6593809e90ef00d48ed4767842a2bda2e7c21b0ecd0fbe04485ce870b0e141f7459ba62a166a407c09f101d212e37992c8907f0b9c804483584d236ca419c4d325490ba6174927a80d3000c034474b8d522dea397c0ff17f91c66983809e8dc30c0497346bf89de489233dc4ed2535186e28f85290d6616649b686a28c2700fc15e815e89ef348c73844a58a8619ea23cc479094a186c0cf819d1865129623c8c2f1bfa0684708447988f212940c381891889129623c8c3b031e393a23cc185031a062c61e447588f211d46ac8185031a372223cc479249206440cc8e0488f336a46d3819f1b5d11d60be818326f510c629092a0882310c44b140dd8286001400c808301b90f066cc84031b250e462a08d2c81df399c66581ff1d8103ae291909a8163409c24b8fe48153100c749409f906a0e4404f83c10722027c05880a901e203ac07788b9060210449b888ca882312bc1c384dd017e488a077c391013e02c405480eb070e1afc1c892b3013d03ae08780eb115502a641a8391013e02c407780f101520f0446e8ffb11bd02a641a8391013e02c407780a906b2104407886bb1f22121c3538893050e0f0446982f525f21e0c43b441188220f0420bd3a911b9104660f84108827054478c441194ba2312054c61f08ea14bc30f852b015103be29980b10a4a0e4435d80ef0d36027c41a841108ea027c07880b1072220d427b8845109611e44274411a5fa42f421683ed10660e940508bbf235903be058884b072202c4077841125fa149433684131be230b47ff884488270e4404f80ef021e1aec25b84fd0a6614ac35c8b9a88230e1c59c812481df02c41c88833070e2ce4077812500160e1c59c801d01a60e3c0638d3e81df0494336884a816302c4418809f106a03bc218883b082e213a077c0ef107d045e6308c5d03ea3162077c0b1072213bc418883b1fee213c9d08665183e1292058c1170df2027c087883506c202c4208875701de10dc21690430e9620cc1f692cd074a104a21bc4ef025e145a058c019013e043c00980b1106a0d8408786e0822f211421b883b10621c6404f8835022e20fa21bc4370a5e14ac309809f021e20d400c8013016223a466b4719886e0e44297852b0e32184c3978391106a4e842778ff70cca368c60f88cc8e5f13bc7fb8f170cca) (ReplayFast.packedGroup 6 0x476c06384a300223e644928ab89f330cdc716c0c70946362e1a18746904b1bcc4124aa5901e00441a1845d154a031c176921b104e27326c3ca2317df3e6416b49bf99fe361c22f8d8a901f0d848f347a3a2620d7424b90ec89d300c46438094886b13a459243cf994e241a165c21f1472088200dc21f24de0882008c3cf0596004400d82e306c212e49068e9c8037031c2518b5f0cca232c3dd871501d100463d1809f09721ac41b0935b0de644c43038609143e134426b8011164a3f52008c6b122621e8c04f84b90a020a6c31b8f870022006c070880e85970b2c22e80d50d620d848988133241d0b2e1e7843505961994087845d26b6181c30489bd1faa2fbc17190688597043c358845d225218dc4de834105960b8c90e42cb8596478221ac435079d26f61c58e2c90db183404f42cb828a002400d813f01a60b2a21ac6b126b644c430686070c12027c8479201066e273c4df886d05da3f542609003086a26f2847d35b0c1a027c37986b10d1a423c3da84d7164a212a935c4a324cb031c3a34e558a5249aa724c6ef22b537fe7248e5505a637fa7d0c0cb1f410f3e932836126ba04bc78384d709aa134486a80c708ba34148ad84b90d62140406a924123ca12642b8841b076e3c0c1e7832d05661b6217ec2ed05f949969ae9264a4d714b430b4bc986860cdc93592db17911bf619b80c709460bb407490690e8a3e0440586fd0e0902162798084a4d7097c1a18368a4cb461c90f91f9139549261988337136548ae198833714d9488e21e8634a43f128c0638924a403128c063908506821d1e176874701d12f2612f85d7179118ce2eb8632a3f312747de87cf20024e128fbc6f92086248a8f3c13711c13d8e1ae8f62a3c73ebc3e790010f8e1f2c7dd90570d5212bc1a882f514ba4d6416c88e922020b6c3a586570a760304372851c8f5b0d743d651db8dda13bc6e6459b843a076c2cd51d597fa09ec72b51ad95322a12893c73f00cd2f565ea9127235942260d09088a377270c3fc89c8a34b16ac0a88bf4905b20b410f519f9fde2d3a8ccc3e1075e18722cfc5e70b3e19528cbc2b1043d3fbe0018feea32b110428c4d79938a35e22aec6b113ba15728c9c9c5236935be18388e7260635bc565444d97fe11328c7c6ad2199460e7dd900ea2f7139427383288fa7202c7c087d3099643d28b3c4d309ca1c3a89bc6d30d5e1a8a88dc5670db1429672f83731d1d4196136837c8f2b459c3ca4a61906e298282cc331066e2992813c29f055a467a38dc6df21b61c6c12482371c0d13ee1aa84fa9ec71bcc07d85050e4e04dc89b4ee7997e320482c4bed8d560bd45f64e7fa2d22012732c3511d1d397616d827b17f9395e1a182da9ca7123c876499f933e1e3a728c3431d0938c62fe8eea9b130d3c6c448e191c2409a6f5c6f31b99378e17a8f629b9b03ec281835d2262378c77b4c379f6a0bb461b47398cd61ce2652c225043a4b1c88d4aa18c3228d2380c3ef063919ae79791508bf717ec36f85d707da19ac3d288050e0117fe2fe85ff15411ce639c8ca51e364ba2424c849066e20ba330c503050a4c3c33090649b73296c5298d3b14b128e601d91f6941f28e45074ca7989637b40cd8ea0992f32fc75381f31c7111d67c2870c8323064423a4c959b7238c464a81eb1bc11b863708eda99131bb464b41f79912329c0fa81f71979329e6538e5c991337ac6e681fb191138ee97891969b8306444834d299a520a246e04d299cf60a7c6944dfb8bca30ac7fe8041214a3c2204dc003001a026a6e5c04b0ac648aa6dec22d1a2d36de376832c9b6b30a472f93011959325e3878c4989ae0cb2614cc971c7207ec64e4229985238741148dfa9853089c1178e3a832330a40c881b51892394c0be8e14989305fc7734c299bca373c0ce8185185206d46da41919b6e31240c88c3e9b6f065c8c14caf9cae32bc94a8e5e995f39940f18dce973f0e241c58423013d25ce4b98b9f195e078c0fe8dbc995f372c0f88db6973f25cc8fc8203173d327e6578e51193e07f46584e51840e07ec7284caf9c9232bc0ff8e7e90ff21fc4fb4fdb84fe3cfa723c423220646a42124e45860e479a71bd0ab02c5347683488cb05c61ec41bc8f23276527de4fb921d131d346e25792d29a3319442b386548d0b13c437486850e1d32862788b1097df002400d80d317dd326e0788fdb1fa10a3664d828d1a35326e722828d99360a7c1468e46993734741448d18992f07940f18cbe9927324c64b8c9b03ca328264dcc971c6e07ec64d4c9783fa07fc0f38c969bef08c46fb4f2188aa3c828b6d2e51ae9028e17880a2a2ab0354907512d806a1dcc8ee86d2a24b13c485a936f26e5444e2788472a2134dbc7f04f538b7e18e47a940d180660342883c0b909d5441601a815ea1d7147c88250e3a17a13b4258845509fa220403785bb07aa137472780b92401364615f92668b673e4c1ac85b30fde1adc3954d8986b2364260acd7b182a068c6c440ab809e32040554d2f81f60caa3dfc61918b228ba38fc2691a5e244c78b82690f7e049438f8f8311dd1c7e1348d2f122609b448a87bf1972246c1aa917d0eb21d842c6881b11961c7c3328ff9123134be134826d16ea12a41348d2f209623ba697c26904da24543df8d2f26f2246a7a1c5291e85438648a85d71231428e192921f0655)) (q (ReplayFast.packedGroup 6 0x40fc373915d0d621be49c6868d1546270446180f11dca0bb4791878f06ca0cd43868a370bd60a048c0892515390d961b08133215a0d041b2826513ee0c246bd436980220424335836910961d54811908486d3214c4248679096a0d841b4886310ce1ac49ad8e9d14e63f3a429d0590a0e26b48e489c0909321241988337127921262838848909724dc4bc83451ee921264518679a39223ca335c109002219ac33c88490e2e212c84a88d09097267c1b448498cf20cdc1b0813510a60494424906f156d212634984b516320d843588b9b14e62124425485393b6214c4e346798a0e29d438b867906d129d62838361026a29d448288538d2612d422a8b190d62400c5cd8a7316d2266c03a8cf510a6212a53ad383138129ce25a868f0b3a1b4241bc42f21f11d568378345106e3dd44ea440b8bba02443aa90f50992102a4cfc337133d29c63e987cc86d30da44e84853827e4b74429432f9e8e007c0ec832e912f225c8584a25864a349c19549d5900e29ba41bc83714d91d7e12f875e9147272c4e788a3135d267e81489da8fbb0c24808466b821219ac83793af19be2752335c7dd01e219ac55782ed25711f763ee810906c204cc4e78337163212d422a82ed133e0c244c7919d02d635824cfc9cf066e35ea4b3d1c9135923664e0883714bd1f76008810906c204cc6c683370fb9233e21e8fcd1dc91f764e3906f154d19ae19b850785da3de2084c01111b20044467812509da042433587dd0a0e43cc3cc844512cd141e3ee85070d5a0d1c176936106d6267c538496789f224f44b3895b0d5a4b7a3eec4ed26ba12e43498f511672033c3ee90f30f32266c85f9135088a3c6479780750a4205cc30e891912ce181458647dd869625fc35682ed0fb925a6356834705da3eaa46dd3451dd119ae7d48109824a4d74335893f130e13b446d90f30f3211144ae8969242a12b41d280c5066e13b407481090e8a1a9c3818e2b0cca3c6246dd35d0cd6261c9ae8981114624fa335c6931ea2033c59c935d130e0cdc27684b911b643cc3cc9135217e01d43358ca71235236e05f898717922602467c011119e23669938124919f233c81488d19f5225e2467c011024a4c9c467833726ba261a467d38326ba25ea1cac39508e1229654c8f731fa502267d180888fbb3f4c7b990ca8bab11549638f32819b11bc05f86fc81131bb407d8b250a0613c407d84550dda13ac2378c2b00821a2c25a82811de603347848f31258e3ff429b87dd0b2e007c36b8089056636da047c08f0ba9228e0628bc8913f109404f4393872611c244ec5d724452266375846f0d1612d422a91d325de02dc5068ffd0ad61b4244bcfc320491bf617687fa8acb0cc419b8a748023159400842e585ee26c205ac48921d9004617280b5002238b419b886d157e410c90f8aba89830d0c78a42e585ca02d426080110dfa0cc48148a7285cb02d42608a6b00220b9455a47c589ae4032260c7c50dfa0cdc14384c08dfb1bf43e2c011016a47e455a472381e21c8c77243e98d661abc2f043699f52273a199c347144a404c1b4416f84d6469205ac89d02de02d4008833307d215967d482e5098313e425184531c06480417686ad068e361c3a1874520021ef41c0854320ae3eec2c693310276159416d43e9a3c22572199c0c70972393422385a905c61b4424a83e907c2018c1c68bef01c902d68fc8333002205bc26087c50df21bf41988899112e02d237ec4a30df922763328e028f8b1f140b744c18f8a13041988335143241d470144c192f6031c90082ed1b0e13043a283ff24a51f161b08fb70d1a44d41278335018e0244086920d0ea51bee0638d3886671f14008833305ca1bec45288a323b51bee7d4833386662adc8e48a7486670cdc1998fa115490cce53786fb06651f1600882870f8a3e6484c47c59f520bb441388db11b202d213ec335066e24b20b7c7c504fa05bc00889810df20b9444e889f01691f16008816f0f8a031c22e80d51a720cc449f416f82de45dc13e416fa3f2487c008827d119e3f7205ac34b0d5a48041768e030e861d148008d8720ae3eec2c6854326620b6c0b780b4919f233c46886f923b53f768fc8ab09dd717f43568a991dd6206c4c787970d0d1fae3568eea8f8b097c8bf45658aca02d239bc331066a2842391d3910eb10a0637686af050231ca33cc2ed1fb916f627084e32105133640388ee84fb00442298f99243e2af447288e309f2128c1a386ad24020bb470187430e8a40046c390571f761ef42c687930a860b6c9988565016a0cc42839320816b195c25184f908a61f1433c86e50fd61c8c39b85bd04fa02d426651db89f2114c25186ad24021d0c3de834705da415c99885651c060b6c32b87450b1a3eec17291db1f69404e3c784cb202545fe1a38f15a4020bb478a47358daa1cd436c47b9828204fc0e544658f721192057c6ad09f202bc8bf42e581960cc4172520da00248062519384a3c30bb47a051db8dca1f1284cd1f9156d0b96172935e954b0bb49358827068e29ba37ec34724c91bee37e86fb1c052496393834124e121b619a833712451a1e1a1825b213118de3438636904b209443690d08b43147c2d08bf480230044492933308ba03541b0831101b524964928011230e2402492c92500222a9495f835d013e1bcc07d8bd7104a3e644c14925954a) (ReplayFast.packedGroup 6 0x1aac3e59057060203341b0878105be3964129816927460c5212dc33704b6206c3e590571e46004418086ab1dca4e0c8ea9248866f04241b2833712f10d9612d8347002203341b281510d5612bc180840506861e3c1b3874720ae2eda1b2c361062a10141a18e590f250d1e084922b002212bc0668507068e03146c5434786c20c441808365135d096e008825b05de15943558151068e004440d87cf0f8e4a4433287cb20ae0c0437e80bf068640e4166434780220cdc355833102f604240ef8301156e0d2c5818aaf0cd609ac46988d50f1e1fd43a18347175e2dac40a857b00c6401c87348d5a0ae3eec16f82331d15234e2578301186e21b47888dcf0dc614fc2a28ac90cf923467548daf19d50bbe08483612075096e06683610212004418a88d1066e159412d881b0f9e00441a18e5884b72adc4ff825b05dd15960848565205248aa468c361019a004418083151d05233e3558ba29187117c09248bd8bd23bca177c34b05de0dac3c78fbb21ba415c3f989fe914b3c2411248a38dbe254a0b6c16d05bd22862018ea690a70d8497141e1888a10da084c10903c10be658892451dc507860f0885305f21be412b892285f3214c17c81e10022410c17780c71f36199499a825f1301225e075921890db1aac1778f0e90a70d0c78a82f89097026465f4465894219b423241e183c20426084812500224b64335c011218a1d0c8008fbb0f260d1a0f0c1e100224df417c41e18cd60be40f08011127a261c48180c706020d0c1ae8bfd1a7a0acc742466b866e19aa33cc6ab05de19e2335c2f90cd6004233cca310d8119ae33684a10cf10be6084812483c3004408480cd024a032c19882f9050e03548ac8d2a821307845a8810883c319ac0f0484994960caa0f0c1e112720cc40628011095e362a3dbc4b109da3f8478c8f2f0a9a073a0f0c01105de04241b080cd03c10d9e1b38f0d252119ee89788d2825312c42768129012a393c33d41e1896213b428887b726121be422a84fd01f61bb45a8904309d60c4404c8923224a0fbc0f044a5a19e057a016c02d09491e562738794886b1bb421a4837831e39e23c0c78100211bd637a8b3e906b1abc639483385723faa40dc7e10021033635d80cc901f45743038609266e027c7c2451d88fa14723ffc4af21811f76345896e8f430c1441a479f810649ca2e4c4a30b911e5626f88328f0b12bc45e46c585ea1b123b0c00302e104260848f168ebf13b42588225043e01f494c42ed9dae4a62084c01102120bb430f84ed096228b43c98723902a0d1e7da84c30d520d1c390830106d613e4257908b21fe180c11993310f0a415c7af879f0fea2dac0268baf25220efc29d87a08213042439189868eb34c6c3a142c5817e0b121a2c7af06891d5667582311cbd1c8e37984ed06c237349844679a5261ffc3cb84048cd7004425884ed0b6328b43c9936685db004417685b112fe4b644c345b1866e0bb400885b106c204bc27e84b109da03ec2ea8fca8b632604180908086d342d49cc42ed89da0d846f5812e8213004419b84ed096228b48f840118022042409241e183c2192464a424f89da37aa084c0cd049e26142d8810905da4d8449d92d5017e25a41b488a512f9093e2d8824f021213b43738dcc8b63093c08484ed019a260c7d48deb13090fee70885b0849f093c08443698212410c436434d81f61bcc1ae8bd71f464baa1a2c3ed106d0bde1158e3885cb2d440924109821203341b4834505ee42541728ff513610bde1a283690212033453589cd06620bdc078834d1eed0d161b4902906d2042400880cd024a0d144e680f1069a45f43ac87611f02206c1fd8ab309e21a6477985e9259a29021b4c10906d203344ec906f15690da61b48345101e26f41a18dfd002203340928331066e19ac5a888a1024d19ae7e489d686d303341b489cd0022049428380cd11aa235c1a28337024e2aca1b4c0cd11aa235c0088125068a0d749758ab3066e0d741a18e8e868b0d140848faf0fae1e5c3e58f23019a3b9451989d2868b04240668aad169a2732084c0cd06c204dc0848edb25ad04264078109002204945a8834486cb0d747284345819a40a49d78abe86673b8c83b42618de60d7407d850308aa13c434c8ef309d62ff474b91a9041a084c7258ca30566347a084c011019a049455a8fa926c22acc5a88a6a819b0044084826101990a068038de684c30d849848124849f0d84984414b8d6212e44ee8c2c819b0da4066814b18560e1c25a868b133613c480d846f16a24bbc6fd86ed20e5052e1b480cd021200440a5824f20de259a127c8d902970d847db8dd3049e423c3918091066a263413083331391033608483690022033414082eb08de30ac020868b096a13c490480b90dda0d840a542eb8d1613c48994281819a0a0446c834513920d1c1754281819a42b41a0828105d60d164678a6085d7270c4d6843d112d0a0606690ad0682297c55189c1066203c43af40cd8502033414082eb20de46ea175c6e7207e0d8409990ad06820a043ee8fc91386263421e879505d50a0637c938d06ca19ac14083450cf20bb4078928d144d19e61408309068a0d84099835f05da35f2140c46f019e02fc61584f1096a1a344e5886313a225a419a89a105023bcc7718f090d66165c36b83091dd519ae1b28aa3138244f455443658dce))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43449780db142203c47fd892281b7096c0798a41205e036c49640f3818a1f0c0799087125a370c092425ba05e248a086c2db00220bb4086833514d60d549918125264e096a19ac2db00220bb408686a9066a29b437680f106aa43349918a69024a13c49124335802242ec176410d866a0d0c086932712790d0e08684b109da3a1c516893a866b13ec05f80c7024a3d443328f6f22322012176c93f05b7004416d82e7069e0b5216dc01105b60004176880709f602fc06280c714b20c462378a5085db00041888fb314ae0bd474142db802200045448a5b018a0bb4549936b152a13bc37682da85db000452d82e724410b567418e231d1d096e4ea8a6c82130d4c776408d88aa0bb2008c0110212096c04689af0a06226c08684f105aa4974615868b1442226438742d59d061c2c17a8a6a811b0044084825b066a26844e8886710c6031417386ad0dda2f4c0468bcf1a721a1474184f1264e396c8f28ed5062648945888ff7139a39ec13489cb1dc619942338e5f0aee3b7c2b58e190fea3a8416a8dba866b004408480c50dda0d5c07d8329011a34e43428ed4866308ac675425b84b604342588fc511e5096e37c8923011a12c47e280c51a72396c8f284b11f8a4bbc72d868527422f3c27784fd0dda3fdc58884690bc63b8c74990e30ad6312c750934b078623da084c0110002247c0848a530002296c12d80d50df6294212dd3270002295c25884ef0002410c12d4109802203140848311264e1f92180c90b00ca250216dc70f1a721a2c06a408f87d62122008c011011e23f44bd83571cc909f6741810b86ea363207ac9cf13a21f0c4e6408f821603d404788f2821b049406a86fa811f042c07a8903021603d448286df16860494276810d11fe023c47b85bb05fa23e2047c81f103a023a086c6df1686049440f881d09da1e6404788f681eb04b47d680f48217043408588f284bf031c232410b821a097c4ed89d701e604942588ef50d52031451683510215097e086825f12010436096912101eb455409240f38d52445a008c01105b600044a3408f895a031436f8a290b1e09f407980f50e8a0ea41d38f8110161c0c08687050cd219d4047427d89f21ab413e42db800224c404682db0002253216dc2610dbe13b416d82ef0bae39fc38242fd886617ea177c00112910b6e27c800121e61e6422289410d5a250c25683a504fb163c3ac8a2884c300044a7425f8cde031438187452245096e52a816d945a205454c410985ce3a0a008c011021104ce36f8351220228b440a401186a20042085c753102a43ea008c0010022252a084c00114b62a5454980e985ce03143378f6081b74c9c04640cd9e2e0492059d25b189502365f48124802300044a68931129e19bc7cf4001800241bc084825b05de0cd4493400181b6033412d80110266000440d87cb0f9e1f5c82b90010f2e0234059833506864d9c07489a281674e0c000408d84c2000606d825b002212bc180810913422184432833504ae1aac1a184050e8e19e43c7879120ae3e040b682db0186030419a80b30efa000404680f5021504ce06d825b00220c0409983431ba20cd481489a88267036c1b0835f021204cc12d89a104be0cd46c240e98dce004425783010d56431407482db024a02fc13d84f11f821a64128911320360e1c1ce80091c75036e13e80da85d33a5c8d48f2084fb03ec40d8b1904c21f3c80087cb20ae004435582e884c3096c13e938281b7033406d825b2655036e07d80110602036c19a825706da036c12b828704c10ba6376825b00220c049008343024a0b6c790827b23520cb2130c0110d560044257833505fa1e4c80092010f8e4a445d7853b0f1e415c3c8830106860b6c05986570efe1b6c3e9867c81b7004408486ab1632096c1808a4506963ea4581866b125a04943768f21235236dc13d82db20ae401c3c78722819b033400880db04c20ba408483610a0d0ba640d87cb20ae00441808bfd04f60d22130c0db23920044066836106221aac2d040db86620984084801101b60d1c4d7840506860ba206dc0cd06c20c440088301024a035406d4347868e098412d8011060204241a68a3f17fa0db413d878f20ae0d263558e5686630d9c130c25b02121cda12fc3490696274212dc33106ca096c1988565068600443558687060204241308125230e4314260874304be415c72e89ca84c31a1c0848c2f09e20d0c00883010212098451d836b13961e4c2d887c709664a8c4dd46878dce481c81f86651c0604922b2c33106ca096c19880110d560d0c0088301021215945a88125218a13043a1825f11aa2ac22b2c6ed0212187c2f49077024a19ac4bd43318662004408480cd06c2479c283c13310a50cc6008850706621aac06683610622096c2b285a18022206c3e787c7175e15ec3eb879720021f2c82b830120520d0c5b586870f020b7c03189e504a6472a2b2c01106621aac2578301021229bc1a58b030cd629a409284f1117a199476f886d11aa1fd2283c0cd06c20c44838801086cf141c0bd80110d5600442578301021210141a1878f0f260ba41b3874720ae3eec3e3900114de030c16f8a99119e2dac3a5853b077e372a283d38302120044180840506861e3c174905714de1fcc4f0433782aa168212dc25b066e0d961a1881b0f9e40040088b6b00c612bc3e388cf0af6) (ReplayFast.packedGroup 6 0x1cf438583b900ce00947808fae80e73a9c72f8703005a241c10f8073077208cc75485671e76153474983fd1d360e9c0e0417d9d4e16e40be8c4b23da0f64219417d8b720ee47538e5f0e0600b4039878f016708cc754407380963a9c6f680270722449c3b4402d82fa061c0c280b31bda312c74182870a9e21dc8ff82b11d5634e473d865705da1aec03983b907b200b474942ed9a723aac2dc83d907be3a4c23888c28063397c753861f00621aec1768ea10c9e158c29c81890462161c675878d0eee397c0c48001068e38e488181df04cd0bb672f8ea7000216a43818073120e0bb43a28c4a87532e040e042ed8b5201cc381861f04663aa431f8e9b04ce1dc43b2839107fa0ea46f6407397a62f3c0be8187030a37b46258e83006a1b3c364807300a22022018ce5f1d4e0bb475086550c9e06241df8509006232fc0ff89070cde0882284ce5f03123a9c6f681f9120e19bc10f43bf8c3e0bb475086551cbe062433a8c4b085a3a9c29c8bcd17a21df465f8023122e244c6e584a7077e14243c287ca8efb00ec72f823119d60f6c89c467598963a9c29c8e5f000237b40fc85b7804e3cda176ce5f1d4e00042db82ed18961df431f8e9b1d4e159c33a477d9d4e397c38189070ca20f743a2c23119d6013c5c0803504490bb638189070c3e012c1198ea904ce1dc43b283911bda0bb43858cbf07b7083c1ed470383be07fc0fc8cbf15b637b22dbce5f1d4e05f40c381851bda312c74180350a9e16dc68c8e9b0ceb336420245b797a62f3c1ee85b7118a2b542b544c18efa3392021c043206e1c0c65f8e191132010c81b8703197e38647538ded040a130448340438cea40dc0008703197e3a9c4698ded0086242c13688a110c919d681b87030cea1d1465f8e191133094c44c82091c7209e4467871e91330244483486d80963a023a2d0370e0632fc7538ded040a19d44838e19098309e4260871f1d1e0dd43a246759d4e1c0c65f903711a637b448b8043113221b401a8e191d06244476186748087187c65f8e191d4e312c01180431d4214e4468826d1e4a4d346e548d18002242a021ccbf0c96234474d80430b112346000854f11a2058a469c001040a241c468c26d1215233e11d90a4917b0dd413c48a1860e441244cc6410a9e47a46f4486d9b1a0dd409b4865962a1dcc431c5590da5206e8d486191eca440c40d483782c2057c29090aa85b7177416d4703906e1c0c105827490c300044f64703906e386471c8275042a13043814837906e214e105809890930dbc1838d0a906f37a43218ea71c3238e474d83fd047a3a4c9258cea903f153c79d481d8dfa37c240dc57108491e063c08f54900b20146188e0a900b20140c088fb1bb52016610817f18851fce0b981710a3e000c0b147e582e205cc0068b168fb7172c89f47d789621ce23e1d03d21d618723e0c6811ed51ece56d815f02c60c1c34886d28f2f14a477f47938a02072c5a78b651e791e468bc86d88f1f153c3f7461b8c361b4a3c0c50321bd03260648cfe8eff183404f86090c0e414458e87f08efb1df4671822719c11df61158df685db159c2a785b683ab0bb40ea4725891a1384392476b9ae62be23acd15307a642f23a9cbcb1786117c59a474b82860faa382c23d0e0a33aa3a3c20904e91d161698e828e6f190c83083a71d4615bc89847238412172c71b470b87723af2382cd8d18761c0e11d8e8e8dfb172c34346fb849633ac6928de88db72c6c675468784164712038c20f1ecd013e0278070835b0f740d6467d8242495233cce8f063219d61688e7a8cdf3b3c0e0455f83562caa28dc7db19d50f6e1138e3887af146c71c4219843202620e0c23119d506b631f81c0808f026410a820b1c72077c12985051896011c74d83db035a33ac1208d8d214a04da0d6c09903be08546f683910ed61e342a0820b1c72492c57b8e931d5206b411f84511c320ee47ab83d71d41155e1988dd506870d0c72f451b844e386204bc63b229100c672f80311eba38e41988e5f007601e404b820f1c72089c70c8b2706850f6e6f68c4b179e2f4c0bd8ca70302065c3258e191d060f6c8ce43d78c42157a0d6c61f0c96190c7508ea90786157a023cded18962f3c5e983fd1d26011c0bd8ca703020f5c95d4047885a312c01383910ed21dac39f878d0cde147c2a685571d423aac1e2862b106e146c0338e191d06011c0d681748cdf00f4625913b07420ee42598067008e01240258ceb1c323d5c7d287c08cd7155410b8b148cd3082488141c18ace07043d945fb887a255a233c50508a2119a1ebc3d7128916c611c8ea88b433cbc9a6458987fe3a4a2b2c2451d5111962328e828a0f0d0c71c44fb81163a9c0548224898309e47a5837312da1c7a054cf2f015111a62018e9307aa119e2008e9a88cb038c69c44339d3610161fe8e9287533cbc74943a7883a3c0a1b6c24b1d510dae2778e1e86cf3a4c4508cbe86cb12dc8ca41c3886610ec54b41ad82f607140e181b7035a3a846258ded1c3214fc69691a30b110d7e47a80a1128502ce0c4817d030e3a840598dec869b30ec675434b848a33aa1a4c1eb197d0d1e113822b045a23421a1c22d1d510cd662b8c7108be31d213bc1df04ed004606d801085db00c467e42db812232ea12dc52324d904368528d8c81e717cc43a40db83be026440c40118022)) (q (ReplayFast.packedGroup 6 0x6d61c4838b113d06262e28188834f00348cd41998b8a38da0c4c6ed201102a650491b70b9d02766308cb508be32f2039c44d00e6134c272809c80e717c42e1844c80e315e47c24053a12640aa023c5511ab9008e0118ea70002011c0298f291cbe02a40bd81ab03523a84625862d00e601c465f81ff04ce1dc439e915f19d61f6475a83b909f501ce02980230152011c7948e5f034e3aa40c4837f06f208e40398cea8313014c01180a903563a8475380471e52193c72f862d05dd02a60118ac50046014c0238ea90db63ca404dc2391cbd014e0238023013606640c480a90ae6014c7b287d906b21bcc7c8927706f20fc41d5800f1cb62df49a7405380a637b2054c1890332026c72f804700463aa40da8a4d046e08e47478ceb06320164054837f24620c2c18283ab194205e48ba8df4836b026c01180471cbe3aa411c851a831306646f6809b008e008c0da857300a63d948af87a31bad014e0bd8ea71cbe07e42a080010c3e014c0c441b5813600046f68ea71cbe07e448f822500463aa411b82391d1e33ac0548d8c8333026c72f8023158a3aa411c86da831316dc625409b9bda011c011809b036a062413487d883133a9c02381b50dfa32fc01181af189605ec0cc8188836b008c0d88ea11d4e3aa431081b503e609a40e041b5804606c47508ea71d5218840bd8047000206645438853197e081468a83b908cd0666000826b0132061448f409b80462b146f68ea71d52026c0da81991d42188448a826d120e070604c818483332cac0114185840a32fa04dc09b11a105260ef82708137008c6f681991d0623045778ca6808f3a9c0118047030a026c72f862d0abe3a8204dc185008e187c71c8ea70046094c0d281c11d5215cc0a48dd518962cac0ba8ceb1d4207b404d824b120e1c7c12090a48497068c13e41ed834a09e20e0c1a50c422cac7504185808e3a9c01181851cbe18b475082f71e8a33aa0c2cded008e187c7538023030a05ec0d881af1d42312c3108ea9207609a404c8cbf0313062412541b59bda070401140479c723a9c0118047036a07b40d281a71cbe0dfc1bc82f719d604840548cbf045a3aa420090611d3507b60da80471d4e38e40118ded03da07cc72f822d1d520bdc125d15f19d507ce134826f125106d60da8e390046155c72f41b580462b140da409b83be07cc04d8cbe836b008c71c8047036a3aa4176824b02163a0c5958ea103462bbc62542ed9d523a9c71c81df03e632fc01d9139069506d67538e39004637b40f682ed1cbe087c4838193032a312c0da8ea085db38e46f6804700460bb45628ea885db3a9c0f680230382092e129890704931c7c0e4c2432149070613e8199832e06640e040479c72000401181c9008e06940d5939d123e0bdc1108ceb06862c9c32a8948808f07247538e390002008c6f681ed123e088c10f81af04d6011c54341c99c72008c0c28e5f0392375419841c9830a141c72f41c19d4227d4625418580462b1471c8ea91b1a090c122834d1d1d043632c8c028153016409091c280e70484960404f8a3e14845678174804b258c3028980804700940bd8ea71c3240ec0118e5f009e01cc65f80a91d4214e4316823119d604340c2834681533a9c72f8cbf046233ac08681bf06f208cc754856706b23d942d680a8821b397c11281c080e7397c70c810d046233ac1768e5f1c3201cc0e7410d9cbe3a9c086861f0c4a18bc7548e9b0ace0e9c3aa41ad83be0772086ce5f02f608c4675846b1bda06b462581c90f3d013e01183d71cbd008e81d8e191d4e009412983911d420ea471c80230c4218ac7548e9b0e6e33ac123810c804705ec1348099197e14e41378253077e37b40dc80230cd23aa4124810c804732fc625802319d6092c1238ea9009e3a3a1dfc20512510ea670c8253047708ec0864391a0760094134826f1c323a9c0bd81bb038e07146f68c4b1d061c1471c8099197e062467591031d52092433c43479896008c6e583b90b410bde17b8e5e85db083c0e0d103016506b62a081f9000216da018c63f0061062640087690e7e10040168e9a830b06f43cf417d9c6a49fc65b404f86ae0d6440d89751b9623fc21683c7209500b60168eb4808708548f540318ace0e9a016c3b908a1009602180011d4e386472f8031004a3a84316818913da00b40be8035030a06b465f823119d611a402741ad9cbe3a840c4890700620004753862d13da00b41ed817c830b010c70c8031004a3a840168e5f03120004753862d13da05f401a81df273a07fc0b18e7d197d05f672f81891d4e37b40fc8907044a01ce11782311d1e33ac1ab9254805b397c0c48ea70c5a21ec00089ed10f214e4625802d00e6241c1198ea902fa32fc11080230b9608c46e58ceb078a4d3474d855b1d4641447c8417d83120612039ce5f1d4e077c9ce81ff197e39f456b402d9d4e397c3168674804b010c70c80311cbe3a9c0008703005a241c0be8025189601cc92d81ad13da0c1c17682210f3e0702176c00113da0c1c1bc837f120e083c33e84c0835b18bc3128e9b035a3aa2039c02518963a9c72f8703006200b4483822500e63a6c1ee84e880e70ea41ec8404804b00c472f8ea700e6009474d82331d52207c1e98e9305da100c65f42ed8e0600b40c2c3db120d0096025802d0e06000431789fb0466099c7548771103e) (ReplayFast.packedGroup 6 0x297433283c687a74cac02343cb86b642121e3c7cf0f8e0bd416c857b2311011e2828046878b00ec3d943bf8b32186a11cd1911b59013e17a804e8387070c11c43bd89da1f5a1d4c7591e5d0e5635787c087271ba441a4391920e09bc48f4383a29a166a1b6c3830a390d3662e81d2868f172c58e4327831e372a17bc6f7064d02d633286990685011e05a804705ee3ebc3e7900116a20494862897c85ef0d5c07d86ed1ade0caa023c0b5008e2d4487440478ff20bdc4c2830711ce011c2f1884f109a1f747fe8125171e031c25d90e512b90bde4c283071c8a239c023857b0ba6213c426892f0fba09640928827087e0bc44ae85af123502d605a82f7069a2af44968faf0f96415c986834714050d3617b8d3b13010d1e1ab927685ef0bdc05a8faf0f9e0d1c69d834d060a24bc4c29277068239621a6c98516f2246a1a3c307068e1b4c50d83571a7643b47a2892f24ee08dc48d41af963605c406f90ec816b02d412c897f016a12a4129833d004a3ebc03187cf200203b41718a2a816b077c05a834d035e0cf455c8abd11ca238c8f141af9cbe363413a8375035d0d3617b81df067a397c13a8d8d060a06ba05ac307016a0d5c7c18379069a06bc19e897e835f009474190a5035e0b4c70c434d845a0bda1a3c6650d260d0e20a8124816b0c1c0ef827506ae02d419e897f05ef3ebc3e58fbb1532261a05ac503171a37fc58d80b523390b7e1838f82854f181470d4267a18a2a2a124c453018e0b5c3de83bd01cd091600088aa847b0c2434891b084773484731845f1cd508de1789256846b3ebc20a87cd045f1f4c541422d895229c47de422789660e5210cc4b3072507ce24f8f8a83db4d7409741eba1a6074a0e8d1731e4e1b4a0e4c2f113e106ce5f28bfb08062c2a0d8cd051b2e3692037cb391ea20e3405f806f079506860008a90833700044db40f985ce2872037c74901c901562438f9080a301bc02880551e1502ce2588a2c8153128c06380e68137000447a407380022502033c2e714b101966088d7103363532027c6ab05bd012e3d3880b256901262eb9312805b304c6af8d7e804f01944ac4025a076008e62580230096009c012863d0c9209bc323826d1d363a841e28049120e00b469283431c7237b40f5884a805b3aa4675840f005901260138023004a191c136826f00961fcc653402d921a413c4874025804e094c0258023004a012471c802d1baa3d5c1a18ea9194e092413a402d8046012c0138025009200b471c4049841a013c565402d99d615940128ac50095009601382530096008c0128d251c72457c75481c91b190096675804b004e06c47508269005a3aa41228e39235237c40248e9b084e189c012404980e6008a016cceb004e012c0d88ea1034a37b429f826902f6312c3ec8e39068e008c10c8cbf03d6344c3b4873f0059009e62580231cbe019c01381a1033a3a8431c8ea9046e0b52013c09b00961b6c04d80671cbe012c62585b10092187c00080230c7618e474d8ea1078a009c39f877504ce08ac0ef87d91c71026e0548ea9013605ec033861f1cbe312c0008023016603e475040a98136457c025409b80ce397c0258c4b19d616c46758e5f01363a840bd861f0002008c31d8e9b078a02a471c8b23197e3ad439f877504ce077c3ec40a999d608ac72f409b804618e405440678096026c62580671d42397c011915f1d5218a40d0800101f308b471c932505ee077c0f68dec8137397c67585b11cbe33ac02580230b7e15cc11a836d0c29019e025856d00ce026c79c80b3809606ac0d9926281373aa404d8cea8153026c754406780460a9c0d9837906b23d4a025c0231c32019c025863d045d012e70c8e5f0166386462580671cbe03e475081870c3e012c00080230c763a6c1e2823119d602a413382270ee238e439e8b2303e503e601186390165019e70c802303a2019c75080f9045f1bec75440f984a6008c07c8d25047638e207ccceb1896063c1298023048e3a3c852871f06b239c2033c1d101f2008c1178d2500ce37a2119c21704e908be67581d11c32008c2a4823d159638e20e8ce191cbe02cc70c80f90eaa312c72f81870096000401180671d4202a40e88e9b0c620f141338e0d004d0746117836d1d4502a60ef9103195e02a46144067804615242d98f52804f008c7408067197e009c2e78dec81f3074407c80231a4a0ea471c41f39d0232fa07cc17b1896386402580010046397c07c81f31d3608cc754834d07223a840e78631078a02a41338cbf1d7a1dc21c8ce5f00463d4c117836d86b23a3a1a6c0230697077c8a441f3804603e472f81d11c3207cc3e481d305c602cc01185bf083a027c75190510de61c9c1a082d483e7397c01180b30b7e107489f41d19c3233ac733826903a207cc123823d1d1e38e41ac881a868f3a6c01192c30132154c2c48cbe83e70db467541d199d638640e8836c80e701cc2f941d19c32399c1348347004609a496185f303e615544e281d0868f33ac011836d0a924b0a1a1c1a5042e1fca198c903240623ca17bc211264909f628f827c85db10444ba42a78f16004c2b68f5b0a9216d425d81410b7e34347698ffd19e909f629385f484e3171410885551c6d092e0008a8a84730a9c54d842f153d07e6280831c83e745243b68450838710f40e141ed8a7e16da0e0c05507c1))) (q (q (ReplayFast.packedGroup 6 0x2c49148d9a816b18dc1ae80fb0dda2c942818fa31e420ccc3ca86b70c223f92051c047009a3ebc3e79001095200bc00080a31f6e2d4409280c721ca431482d87fb01ce29e44f782e300c6054413592aa814700bc7d787cb1f7600041308a9912910136026802f1ec501360178001009a00bc000894f016a00bc7d787cf20021f2c82b84a9008e00043568351014616ac184815104d607340348b4f02d2018c17080e704f60b12026c04d129d02d60178001129e00bc0008d3b0ff22a32051c4a9261a46bc4f840899e5e2292023d32b008e0004017891f01120b947d787cf20021f347c087cb0002247c0488fd1099640b48628a9281133ebc3e68001016a0136254804d1a763ebc3e590570d5a0bd409d8001116e478a026d1af0341011e07d8047005e00040268dd30d1a1bb4044870d164a177c0518a8520ba27ca051cfaf0f96415c00086ad01464c344f440a39f5e1f3c80087cd0b1a1f2c25484f50002031c413824920b60b8c43989e7260a3efa026c047000200bc48f8faf0f9a013405180b58fa62a52051c4b50d263ebc3e68f810f963eec82b80011a760d4498686ad0e4227c438e85f90c0a0c242658a7d0122041c05f84711fc60b3c26984431e5d01367d787cd000200bc48f822f000200bc48f804d045a2a52026c001005e247c11a8faf0f9a163416b85430702031c22987cf20021f2c7dd84a909ea028c19e88b506a21ab4390824901ce1ef438e86030c02181402686e32191028e0638faf0f9a3e047b6902d0f95011e05186ed01f6011c0178503000202d445688af04960bd48f18827151e0ba409240b581461bb407d8047000200bc48f8503016a3a5c8d48f21024a3b743e68f810f4e10f42ed8091081213247e840b5805e00045a881251f5e1f2c3e78fbb2002431454c8a9281474cac0514047816a32ac044868d008e0c2401784f5000212a47d787cb0f9a1f3c2c6900101ba2a3c53f86ad018e0b5c0738249071a018c7ec8a7681bb3ebc3e790010f9a1634254868d061200043fc8a85018e0b5c073838d00c63f648728a7a816b4d74051c4a9005e00040518a8f235e2a32051c02f0002247c051833d0169028e282903a808f011c01780a31f5e1f3c800800116a20494063905b218a27ba051c047195600bc0008faf0f96415c06e8faf0f963eec0238cab005e00040518faf0f9e40043e58fbb008e32ac044802f00020bc451191ac81bb2a3c98689ec81472a644f94047814600040178047151a0d7405ac7f91529011e01782730952028c000891f067a3ef43e6880b008e0d7405a40a3800200bc48f8273014603cc54689f104b20c540d7816b1c020d4454a86f317fa3a5c35880dd0e5903ce051802f04e612a4000891f067a3ef43e6880b008e02d418a86b11fca2ff474b80dd9ece0ac407940a3805e09cc000891f01462a344f88259035e072450540a3805e000448f8273014502d654789f304c6397a051c33d00022ed472f4047867a00044518def13d900be017804704de0c145154047805e028c05a8047118e3edc90386650d320494465922d1309011e05a802f014609b402385030a0a03ec1ab80dd140e1bcc1e58f910f463bdc076c48d010903761ab826d06f20b8c282835718f609b44c3898317fa0f2c355816b04f6049451191c105b902d6051802f016a17a490383570ea20ad46e240b5805e028c023835718f602d2051c04704aa028c49688c7125d028e12a80a3008e00bc28280fb06ae4cac4c387b50dda2d4404c809106520cac09280ed056a0acc158870d0ef6001406e83a1022f0dd45cb811703ea07da12ac0a3008e000412a892d01f60d5c3768b5106520cac1d182b514c620f41be42558146095407d83570dda0264194832b056a0ac4386877b01ba0dd464641f583ea117c641425581460c1c02380b593061f843e5905704a9028e023802f000203ec1ab932b016a028c4c38b6d0dda2d4404c809106520cac09280c7130a09fc17a8c5e84ff0aec619870d000a1dea05ac92d16a20e8c7c140a386ae06bc07d8047005e028c3da86ed016a2d44399832b0e1a09fc3bd8271000a49f2051c0a3123109569868918849b333465986bd19a9063e4888e8281db3b9c011404786ae00bc02383052369011e017818f04da3ebc3e6932b000234ec02387d30721011e2828faf0f9e400425482f101da24bc0318046831f0d5c0d784a9005e141412a87e10f9a1f3c2c687c720023f1c09283c7049a063c1e5c357248a1bcc5fe8e97189e3e4477b82b50566121c3bf84710bce0864523424d8f9e40043e38357035e4cac0c7c91b16d60b64126818f1c0d0f1e12a8357035e1f843e58fbb0d521c6a12ac02f06ae4c0c9228d3b04aa26143798bfd1d2e313c3d18ef705620ad41e3425586ae06bc9958a05149e05ac19e8254878f18343bf8ec10bce3fbc112424da1122daa023c33d004500be017804717fa09ec7c983d312fa09341828269078d09364be89151f5e1aac17a816b049a1f2a113d10f169d042e0858e5e805f0f4c023802f06b649da017c04707a63ebc3e790010f8e0d6c01783cb07ae491474b8bfd03b6076413f8b79218a23a452e92a31046049405f8665121a115410c82270966414477743d79f5e1f443f387cb20ae245c4c182f104ba05ac5fe827b05ba1a9c7f285f911390f1e7d784a90d56) (ReplayFast.packedGroup 6 0x39cc6cf8d670306356c15e8215046508a602a83590de608a2117cf93045b015418942299ce603a47c980ec832b011c4fe40ed827603b20c9c019001a001400a822e82173e4c6c4899281d73e4c2dc84b301d503b64fe824b139903a61ac86f30a0203a408580fb0e5244a407687a282d73554032c065032a064c60b410b81d204947c986f306b20154171816b1fb609240988e7303ee44a41be86a704a608a42c0810b213a16cc2a7854d25ba290c0d842298276336c4e541f7827621fa0b5cd7901d30d647c9805501d22ff418982b505660ac409e9129090e11c41e58e9703b2098a09ec37511c104463ea844f0966098c238410d935e0cec4e7410b9b3e0dd473440eb9f260d6407581f70b66451c8338e1081d3092402a82e3021623fc07488fc821704c46c440f581a20d3c7308e1d1d6218c411482311d5e0e9c67640e98d5604f43fd8a5d0fc22de433287cd132a262c2598991009710f402540d19f260d6411685b8816f0d3c0b5933880ab271422a826907560c1405b84f10dda015427e84b12742233496880d080ab271405b84f10dda489441d805504fe0eac182830b05c603d41ab89cd01d2004207ac9c5016e13c437692251076015413f830b05c603d45568ab5139a2a64356835101f60a0440a40f5816e0eac17186ab018a489c13d40e98d5627444e58351153220543e39007246e3b7a05bc05504fe0eac18580b706ae0d6496880f4816f015413f826907560c144e2830b05c603a490b832503b602dc008833b06fa04b44eb80c50d56042c0969233244e48fa085c6ab0216276a05bc4b1112613b492282690de609cc894810d016e4142074c27f07560c1418582e301d2004419d8ab715661aac062810b86a223a4555906c81d3015413f86f307560c2c17180e9139a2acc07d88c90676042c83e82d481d303a44bc405584fe0eac4e2830b05c60154278883b0dda4894088834125a23fdc33280c525a63d8423b8aad1c622ad2088c0550dda2714278810f08aa09a41d58305022213f425893a101a309cc3428b1105f228942f18211052a0ca49a780fd1cb603448f28d650ad6073a14ac4b109fa11547a690af001e15dc2b590e3039d04464e2805509e21bb4912883b01e209fc1d5830b05c6031413d86651ec22ab48c78ab480ab09fc1d58305061601541ac92d105ba004202ac9c5021e015416280f104fe0eac182830b00220cec16e9217217a111497b80ad19ce044414a875b238e260a16ec33b01e20b72162d24504d226f43f882c50bce05543af40b789da4b1c3af405581e209fc13483ab060a271418582e300aa004419d82dd242e45ec06280b7157e463c55c40b7896213f408784550d56490c83687430cca3c8c91f8f5121de003c05b8c4525ee359477c912f0f6d0b7655b8ab306a61ab4257883e80ab09fc1d589c506160b8c02a84ed24420b8202ac27f138a115413483ab060a0c2c171872f00aa199416e84b12252043413542dd85ba0b869b58ab285bb03147b040558de60c1402a89c4858b09a411a405580aa09ca13fd1f3075509ee6d589c484e7482479f91d284d74a6465242679e6a3a6478d846d000e3214833426384c60e5c01e81f484c70254061855303e9098661e887c80f701ec2ea4255850a0a3a0e4c2cf03920b22125c16b069e38720fbc5b90b66147c0fb424984da0d6411ac13106f908ce84d8d8c845f491441c422d89660c1c18285b30a3e38440fb82b320cd07de2d98f59043107d610e822503b617b20e6c2b71e5e11c20e4c2b72355012e3d380bf08e20e34206804a83431a3472288e7060e0b3c80c81bb046504ee092813b034207240e681f7107612741dd81f483ef049409d81a1039220ec0e6893b248e24fa0e6c04711e60eec48041c9824a04ec0d084c50d3e011c28280d50262031c68141a1834204ec09280470a0a07247c9849d216624fa0d0c1250276011c47980cb008e14140d0413b824a04ec0e641f5a16626120e6cf7b008e42e4480413b824a073424e8f7b1f26011c2828905235e04ec48141cd824a3dec7c9849d008e23fc3cd89048393032c0d0c0d5214d04ee098914e820f14ac2978615173d03ce0a28f94818720b411240b5941249bc38640a3923a0cec4964099981e32cc0d18ccc809b1acc8544047a3e6026428291e701320004023888b111e296c05180470132000428281371f5e1f2c52d916914aa22344488db9009a43f48fa4099a3e6011c04c835b210a3ebc92e87cf20021f1c3e687a70f9603ec46386f309ea24f449d82d91dbe23a45b582f50a76131406180b50c3e23245dd8e150ffe0c9a05ac0631dbe199c16c853b0af61aac41484a90a0a24e4951857d126612cc62685d7087a0e1494b409989523ebc3e790010b1e011c1ab80b501f61bb4194930f0656140c08380f3013204ec27881890e2104ee000812501aa464c0638d05267634e463383a30402343a083cfaf0f963eec023893f153224e2027cbed02d2013a079d2071fbe1994278834281cf45042d5826f17ea15640b3912d000605e458940b5816a3ebc3e790010952011c2c7893c81bb076485140b59f5e1f3c80084a9008e34ec2c7893e816328f449640a3a3c6295a026c001017e031c1884047808e00bc282800101f63ebc3e79001009a1bb459280a306ba32ac41280b5024a099c21e81370f5a)) (q (ReplayFast.packedGroup 6 0x17c993812505c60df4985813080af0ebc1d9844a808b017c3768055016a2c6c02b850301f60d5c189832b06524c9c987837d01aa0474038805b000e0a147a685230a52197c386821104261f541e6804480b7015405a805706ae0c4c02f86ed01f60ca41be811d00e24c3c592832b11da2c6c04a805b015617ac10887d50d961b3c3648ff7099e4d92055c70d1bbe089202dd30f0a062c6c04f88db1d820a1402d85230cbe05949b4878080e34c3c03a905f015612ec84880072559015e02a80b511da2c6c02f883b178e08d4130925f015a48ec02d8057012a4c640ed8313264e03540a6813106fa03a418c839300e220ec1308ff722ce1c3457382111dc64d1c26787d4829b497c2778b531fee4184038c6cb0d8e01c2086c8970fa902d602f86ed1076015405a80fb06ae4eb40d78ee906520a147a68f4322ce2ffc02380b792c20a9c4bd40b580aa02dc1b880b502e62bbc0b8851f000605948fd40b5845a017c05b83711f4e4c9c06a883b10fa015451a86191e863164074810b027e3cd405a81650442001c01a8f531dc60a149a885711c1236da085c21d043e3fbc7a9909f0fa903a662c814d0dda050c0ec81db1eca3ff42b3857101d208440b2870d0e22000c00386cd09a226e2074c7d5242231a206fcc89042245b205bc05f107621f43768055248a08b4993837d026213f42778b5309723fdc58886890d9619fc36385e3110a289410880df0faa02dc3df807481bf03a4117919c816f1f541e88578810b3d243fe405f80be02140968357016e1c7c1be40b780be0214096901501be12249d69233202e0d5c02a8b5901f60b8c05b826d1e2e145428c84d520ce401485782091d82110403a810b0b7204344c3835117150436086802718350436823812482171b4442485230a523a5205bc05f010a04b4905408b984e092a02fc05501163e4c183805f17d6242448c8f7511dd017e02a808509fa017c0458307097202dc1ba837105c60974085807504660154086425d80aa021402f808b060e12e41b8837505c60974119c2330249097606e84ed04d63cd41338fe08467031c25190c30661043627690bd0e7208cc3af410b89723e4c9228799160e111c2d484ed200a3ee42cf865303b60fa451787970c3902de0b98b2b233a147c359932f0da1022e042805505c6022c05b8beb0216049425884ed122e246c97688ee8217031c90e8993208a265205bc0b7010a017c02a831306ea0dc427e810d024a115425884ed217a042c8ce87990ebe01d4119c6450fa9043604582e3242603fe4828903021a240207acc3f26a6373a05bc05f00aa0c4c07a812501160b8c05b40f586ea0dc404284fd096213b4160810b04c61d7c07f85d4816f031c25190c304ba23fa045c08500be01541898371248a0dd417186f3225239cc0c986b70d6a02dc4de87f10bc20574112875f0116484409280f51936264c823899481eb27e464d89030d8a240205bc05f06e2021402a8375016e44a435b86a70de639cc394831305c6245c48a891911de41fc07a8124816f44a424383130de61ca435b82730d6a125424b8fdb032639cc922823320c2110403a85b900c21f54158815b065e208405b884484e73c0c30b83250b7e465a119d2450a221c6426984d720ce401404782b11e06109491d8d370fa9017e04282e300be3eb4783830704660d047d68125243a0cc2119c0d5200a0df4105823280bf021402a805f06de3c5c092822d04e60af415f827b228a0a0213dcf17024a09ec140cf2d036109ee1ac84fd06ca292425b80ad0c3213448ce8a3484e708b4042805f06de0154171827304f504663ea8119146909fe0568aa084f73c5c092834123f648744774273810a3c5c1b7835909fa01542278c81228a292425b921109a2146410e822507a20c647d8910d20160b3435c8b630931017e0428055045a0df438f827b04e60acc02f9067149224d213dc2b104120c92139c0851e2e049402a827302e2000c78b817321d6147c1d081b084e709cc1be92dd0e3d09ce0428f17024a08b42278a49096e135483385191fb63d346d681b080bf05cc0b8805f0aea490402e8f0a84bb24144818b5d1201092e4bf82491301037607f80dc846b23b4053422f89c60ca206ec01501b908a62918284827b09744ba40e982e605c4294800f0509034666886ff19a90216068897900aa0344489824901a202144bd40d1808e021402a813d01d20b8c117830701a104f60428055027a2fac7e489971a76265209ec13d060e02141718229046a1d344d9422985c634ec11a8228827b021402a813d010a0b8c125827304f6275c435886f23c509ee923931084e708d44ed424b810a476469d890484934c341a8878722ad08d607887831efe11dc702422f85c608bc4e889cd021a273a117c22f100e257c559422f81e24cfc55a42298e9a26d209ed1d91326265c428885523c504369868351200e205486e40d1802204340088cdb01a211dc23e847b015e2ada088c33b002103ae1aa8d1a81d328044c7880713fd034619d89d4810b01541ac86f31f2603a40c980eb01f62ff409e819511920c4c15a82b3056202141e580d1022102161ac912901d603ec37987a3091a1ca42808084830747644c9410b857a0afc15890671fc503ae1ac80eb04da08d2075c05501d208bc098810b06b20df411480eb0de6) (ReplayFast.packedGroup 6 0x840a880a780ba05bc03dc4b900ba2fd42d780a701b901762cc931680430154027801b007a09a425c83bf00ba00842d583371a2201ac26e867b1cb605e41a6402180ba0154027803d00360efc134837f025a12e462784fd04c2008422a84ed217a0e5433d81291f2e112c3dc83830d1e0fac29b815307e6441c86b4021807a006c1348055009e0efc25c837f00ba313c0968261016a03740aa806b0356074406a81250a0a01ec1108f531f621a8c008931d004213dc157845f1b7901ee00d803d04d20154627804f06fe04b41bc805d024a12e413080b5077e03740aa806b03560d0406a81d10156037c8a683eb03b612447fe8663263a19944d5880700f5037e25c806b229a074406a826109fa4c3c967831906361b5411086af1ffa3d4c79985c3050a0abc2868c45263a117c21389511a8502ae33b80ab259e34a416a8e771a6103765fa85a503e902d61df8ff3014e3fbc3dc815502a6083c7a383eb012a0cb400a92cf050a1abc36a407b9a3a26d2035d1370db1017602a804f007a006c1df826906f20d041bf812d0972313c27e8e4d0b5e4e5c130934917ea1b4c35386af02aa054c33286a30a6e0fac27681db011a16ec11091bd0ba6175418d80b900ba24fc36f8b4121b501761468d2919d208ac719404f8036015401e8269189e13f402781510066017419b805100d2115427690bd088a029c380821c80d301ec5a540518b5a02d2019c03d02a209a400d806b00d212c427680330f420fec2b4856d00a2072a034c03d02a209a400d80dd158e01a40ea910f2516452a06ec151082601ee920822680d700f40a88269096e01ac01984ed09fa1d7c03d8ca480d700f40a88269003601ac0a884130b4e494476881f480d72b1c0358bf50a3e43ac80e8b4a8187193c1108ff31fde07aa05bcc0117ca117c59e40b58f3212dc22384ed1aee19545178d930b7e454c8cc40ab97063aac14f8d4a814f3fcc8cf404f80aa006c01e8269189e1414053834100220cec49f804f1275029e01e801b24e9023e06e83eb1e8e007c1948283011d013e8ab88150f8e4004803804e80e30dfc038813080ef0b3c05d82c680ab015401e826900e3006c5154055807a09a4098805480cb006c03b403d80e2017c01e812d00ca017c038803d00363e4c0968359122e23bc17a918481170d5c699407180be04c401e8070811312e46e3938b072a178202ec01b1b8900f604484fd003600f425c82f1177a467492b403d80be0224096801b00ba09b4053803d0115029e02f801b011201741b99355046d01760968c4f00ba13f407f82f1177a484c09284b109da46743cc83bd0321017602e808b9306261c257808a80bb04b401ec0ff00ba00f2044c08500360d5c0d78236810b04c402f407786ae3712032c919099a246a02fc05f00360bc46c1405f8e3e015202ec0f10d5633da02dc6f31e8e0caa02ac01b06fd01362f18ee31ffa4c7a01ec249130900de253808522d500ce0ad8005096213b4135402f802e002404a914c805733cc75b82471c4d008666981051a91006e02f86ed003600841b7826d1fb601147a68697064a2b2c3a840218036017c37682e3004240fc4d340218036017c376883b00aa0b8c010802b0d320ad46a7804c8057008400d805f0dda20ec02a82e300560d5c81f804c8057017c010801b107601540ef802b005e244a015c2870df20b8c1b0813117d6363c6c2804d067e13c43c487650a8a354c15e92e88043006c02a8021057e00ac1b8916d15de47ea015c01b00420ad402f86ed065248e41be402180360c1c015805f0dda01549038ff722ce1c3481f84d100422b145778b2b02e22c6c8ce8003089a2f8425e40218036017c010870d06e2037c158916c8043017c376801b207e006c02f86ed004203ec19482b1056601540d78125240e1c3401b802f0279008602f86ed0326491400d8307005620ec02a813120ca008483b8261006645ec1928211059a02fc83c803d02e62b145778b2b163601742ba8bff089a019420f81c31aad00f622a92f509660ec49b9803d2476043403b403d82624bd408c83d5084a186405b93ab00b500ce27882b3056209442398cfb25ea1d840444021824a006c098805f060e0a1c37c805503be0d840198ef320ce0acc158822501863fbc01e802102e226fc6aa80ed067e1e243b2814f0ce2151c6ca403380be006c098906510761bb40c980550bd600cc192832b239a0ac427380ab1fde05c4053810b17fe09fa019c05f0bd6006c09890650dda3f6c183883b00aa084410980ab01a60acc9208033178e45ec0b887d50fde04ec5ff80b68157049409880ab15de2cac0b88eb902d502ae0988c6880b725f44808bd512c900de07a803709ed0136092813b131e428490e401b80be006c1b780450dda3c741068375008a1bb441d87110ea213c48028ddd041604ec84d8010808b3fdc611870c8037017c3768055008a17a491292070156001c7a6906706ae015402f80450bd2481c055800b000e000c00d81db0dda489426884350ec6410c02d84750d961b3436380e11a32013432784990836112202dc05500be0114376922509e2410c02d813b122502ae6ef80c280b7017c3768045244a13c482182e3027623f49a08976808b016c02f804500aa2334038c0471225016e02f804500aa0b8c189932700b60dc47d381f680b7)))) (q (q (q (ReplayFast.packedGroup 6 0x28bc5a29269038e39aa074c525016214bc2f6853301661a6c00788871d99039605988b31152229c1e488b081bb037404f80b9088a14cc059852501621a6c1c3852f1d7e3b141fe8ecd0bea003c3f140dd813e02e42228b9f036a0e1c292929f145e316c31c82a4817302c4059809f071603740728001117222cc454866d0a16229c07487e9017103a605880dd000222e405988b3115219b429985250d3614bc2f68fff1161039e05980011165039606e824481bf003c01b852f0032334475381ef03ba390206ec00f006e02c409d88dd067a02cc46b84170a66149434d8eaa816302d406e80df001e002c2978019012602c413040c381be030c06e82608187030c06ec0e5001e006429786ed01b9039602393890489037e41d80b48163077405840dd83ba0d5c69740c3813e111438c40b1813e0e2c1c480b0817322ec45c804708c6217a059c0b3016b000441840b3870e002c29780190a4a003c0498f930166077408380b9271630ac2f68451014609d42d79351163e02d205ccf930166098443e800f0016007429280d30172059c0b1830701860684722812103760de2061c525001e002c05c8167060e00740698f9301660984297801903ba024c2f780a3162a030c09688891a01030e05c8525001e14bc00c81dd0016024c0518b1502c606ec7c980b3020e0e1c9a840b9816614bc00785250be202d6007800b0032024c05340b3801e002c00c8093013e0e2c297838903ba02cc058c719187a02c421540b38a5e003c00c81dd0016024c29283570166028c1378163014d02ce05986490c7a2e7a059c00f1f26002c29585252606059c059830b01cd02ce005852b002601b40ba80b50c8a02ca05ac0130a5605d4005806d173e3d4c059c7d5104502c631d8643014502ae2fa80a78a5e00640ee804a8147324c110803680ab029c9ce8e2f03e239b2025c223028e00de02589270002247c01b813b264e24b47c9804723b234ec4d4404b806e000448f804b217a3eb427684550972015405590b501461bcc3588f711c560dc41b982390db21e4c6e040aba17a0c1c82486931c1d028e000891f009600dc7d6812d124614140888999100e286202ac0370096248c37c850516721a4c02a80a300210156000891f1f2600da025c001024a0e8c02592051241012e00083a312420ee401b891f03a23cb487b8f2722c64d8c185909b079d00de058804b006e02ac22e8055125502ae000892d07461a7c5078da4806f00dc05580b1009624b452082fb142102c6000891f107600dc02586f91246284452080ab016a2912055c0370096000448f80b1017202ac0598a40815702c4000891f009600dc05c80c317f2015405540c394222d644cc40b9925a044450880b9142902c601b86f9124602ae05589a0806f012c000891f008e04ec06e80c3133202c427886ed20f600da061d03501b9012e061804b1482037602391d91349012e0618927050e000448f804702761f843e687cf0f8e1aac06e892d23b2217442c82f51dbe1fec16c8665017e037c4d4835900964be448387f10b0a08644ce404b8002247c09d8047134615fc25985d70095037e02391d910ae216c8f140dd8002247c5a8813a818724ac05cc055124619b476f800100aa11741d1892112461fdc2c68b7a81672d644d240ab808e249a02ac125015623c409284ed00a902ae89080aa80ab0d3c02a40ab8002247a053d39d03c607f4720408fa366023c6f981f11b7d023e0f482031c81022e000888c8113050c5254085840207bc6df407b831631aa038c2071cd901a60488cbc80cb0ae40e640639e4a454202fd0b5221101466ad8da1040a31da022c665183d00f6078914322f900ce2fd8955087625d2010c6b32235006e09d8976801f008400d805f001e13bc8bb812d16223fdc332867f0036008499381250dda017c01e83731a3a03e4479400f80421bb402f9239164a006c993813100e201941ab8d4f0326011419586890d1a076c105820d162213442818c85001e001c00e88db1dd2023c1d08ffd07661e049a382a4805f283491e401b805e014402f8033025a2404010805f025a13bc7ef801b05ea3a0c48288ff06a22a6440a87c7095e400472c88e9204e23ca019c05f026200cc027c04712ed00ce02f8131005e014400d803312f60d44031881500ca013a031c4af200239642c7893680670bd400d808b0065015617a917d243a1d6c059812480a30144010883b0dda015435f8985227a25f202ac10f01090146010805f231613bc7fb86651dbe43643fa404f92ee25ec8ef8974807b006c1bc820d144900ce0238904805f20ec010c02f007a00840a882690036015425c80a6805f015401e802102a209a400d8033189e0cdc0288069096213b4027800311022d3a010c021127a015401e8269003602ac0108903007a09a402a801b01ba0de41a084fd12e2049422a84ed217a018c726802f0b56022422287010185018e06e8055003600f41348379068225c4092938b072a13b422a80c522fa1d6c8039001077e12e427e807b027e05540a9853707d6163c17381db011a3b64072822102d2018c79981d301720ea426e40dd8042015400d803d04d2313c0558983130e240c49e80b585ea03aa055c12d06ae0dda038c01b00e1013e85e84ed02a209a43cc875f0c8a1e82010c055007a09a400d804f0972) (ReplayFast.packedGroup 6 0x13aa155cc771b4207fc6ba42a7808e251a14ec41907ed0136026801e852b14042e3915a851b04941c78940851713fc95b427d928e10f44a44025804a08d472f41c984fa3c4a032c4b50d26072416482cf0b5e0192144c091001d0a0e8c1874283bf077c6c8425b83be096a06ec1df01b90a060ef92608113077c3a0406383be018a01bc089006d017e0ef805e8393077c0e4400f801e00da13ec1df04f909fe0ef881a84f7077c41b418983be062213ac1df0edd09ce0ef8ad684db077c3f2426b83be4b82134c1df0789025e0ef809684cf077c1b442638ebe00da130c1df0ef5097e0ef8e3684bb0b2c01b425183be391a125c1df09b109160ef911c8483077c9cc423b83be402211cc1df0c2508de0ef8efa846b077c58a423383be42d2117c1df15f508b60ef8894844f077c933422583be2a02111c1df234108860ef91a8843f077c8ee421d83be3e3a10dc1df239d08660ef8772842f077c56d421583be17da109c1df16c108460ef8a16841f077c927420d83be2d52105c1df0e6508260ef8f4e840b077c792420383be173208cc119006d080610d803683ef085c01b416783be059a0fac20f006d07ae10a803683d3084401b41dd841200da0edc1db006d05460a8803682c3077c0b0416383be058a0afc1df02bd07660ef827483ab077c2f941d383be17d20e6c225006d05560aa803682bb057401b41c7843a00da026c1d9006d010627684b108de1a2c6158685038e3f5c38680410dd63c2402682fe8017002c01b41c794421a5459c4175885e0e3c229840720a61e92066c00f006e25d400e80cd127221044bf8843130205d4466897d005e23fa066c00f006e007449c8975038e23fc09680cd05be25f2066c12d001e260401b833d04be03320e3c80713010666007803708e206d200dc00f0332156456b81c324ce006c34c868d1e3e071c63b83730649071e00781c703322d542ac876f15ae070c01b81cd08ca003c01b81ef055507366258c3903de303a0e1c00f033215640b18005038613bc3bd8b108387003c0cc92670d321a3478f85590ede008c00d8163000a2b5c3bd800f006e1d441b98c77040e368200dc00f033215640e18b1109de2b5c93386990d1a071c01b8c9f003604ec17989128387003c0cc855902c6001456b80370ef636d20ccc199001e3c94386855502c600fc88980050b9e00dc092877b01d5009e013891681cf039c62a8241198506660078f250e1a15540b1803f2226173c01b86ed024a06640e1837324f10666007870d0aaa06620dac125018303040da81fb03fa3314667845f18c9071e0078d91038e493c38641c7801e12940078d91000a1c343bd82b1001e364464441c3937e0cd40f78d6919f2117c6b541b58476081c5cb40c1970e02740ff8d351d22117c752402f81e212bc35484f905ea0d4c08491191d0e469c90d84c30dca1b8c3fa80c108fe1b04361853b06d9002e005802e8113002c044404d80160132052c00b0149014e00580528363002c39d41af80161d2a0d5c00b1c9106860058ffc832f002c795419380160d1a0c8c00b177d061600588828303002c6a841278016049a0bfc00b254d05d60058e7482e3002c84b416f801640820b5c00b176105a6005849082cb002c7a3415b801646020a9c00b1419053e0058fd4829b002c7c341478016414209ec00b0ddd04a600583ea823b002c32e411980163b8a087c00b0a6d007e005801e821b0cf497f410b840e37846d8818b1849041e1018107188e05fc61a4107832e06047094105820a080c6068197196104166048c79031631fa07fce171c42081c0f88c8f0d0e37e202dc00b00b503e600791c481eb003c6468036803b0a1c00e40ed972241ac59740eb89ee039c0f280e999aa415466340e79c86345c22f8e3c81cb06c409240df8906124c36a40dd80162b8c2f785310b7e3922061c0c303d20d22061cded03de322a05fc0bf1bda322c1038df2817f02fc0c28ea6817f080c1008cd081732dfc17640938016418c045c093011604fc0a28db2816b192402540b3812a012a058c143027e453463e80368157087c4b98036812749144158143027e0514058836f0156024c14e82891bb102c60078037028604fc65740ab801e00dc0a1813f028a37b473d8caf05160dbc74140a78a3e158204fc00b028647ba049c00f006e379474181e91c65004e0078db5006d002e009800b0126027c1c380a7017e299c88940a78026284c0494013813e002c05a883b0186024c1c388df0026219c0538699273e444c24d80bf1bc5029e00580b51076030c00780371136007619c80108027027c7d1800b816a002c00780370a5e14942fa8e8d00263f9c46e401981223342009c09f070e4e64053400b8126129c005801d0032004c0558047206621c2055c00f1d1a003c01b833d0a5e14942fa82da812702cc04980b911ad024e073800f0162027c1c3800b0a5e00642929399012602aa05cc0b3008e476443440b1816602c406188d6816302cc0738047107621a4475839f0fd610b42fc8b9e813f000405880dd1172003c01b80b9013e002c1c5852f0712149406f84451c8e17d474680a3028e09bc0b140df81ba02c445c800f0a5e14942f788891d1a037a06ec0dd01660494336884681bb1494058852f01ba17b405c853301661a6c04f838701d222c407285d7253e)) (q (ReplayFast.packedGroup 6 0xce0c280f522ce1f1441d8289013a0d5c096850300d2003c1ba8d250256123c0198117031100ce692824b00650626007826f03860984928816481eb02741ab85030b8a003c2a881d30e1203d46928e53031103d62e2800f0aa2074c383809d06ae0614096837901ea062c00392392499045e2788188813b003c04881b1013a13bc00784fd00d22c2c0c4409d836217140c28069001e07540e985550aa2154c59c81250392059408b809c839306c42e2800f03a615442a98b3924a2098207ac06901e906c6098818480673d9422680331995069e2aa80f48177059403b80bb051e00ba0c5c00f02ce0c140b14185801e01a40488c7682df09dc2ec8e6d04ae09644a44165859e0a64017415f82ca13aa08ed2f7120502e692c800e806710b405c8f05006503fe5ba891280f7006c3bc402d805a085c07f807b1af6081c637407b80f625aa07fcd811ac6062c60c402d982a00b403d8d63031a367203dd2b1040e11ac03d8c0681f333240f78e3e81b7155401f8162816b146428b84872595021e3958729090e38a2034d235001d014677b8727042a1234397402b89de2c4200fc01f00d20dfc00792350056021c943864700a1021e015801f00d20dfc0438647250d021e00f806906fe00ac0079235228a09bc35d92871726153c12f92588057007c034837f001e48d413791451e2e1aec015801b01b6021c92c402b803e003c91a8f170d7600ac04380be80d3007c78b80b5228a01a405a8ff880d3003c91a812505c601a47a0895a80d319b419e8068816b007c78b80850d76003c015903d010e02c407c80508163023c007408784b63bc2015c00f0d4a48d401580b5059500ae2c188bf09de0fbc588810b0e0e021c654401f801e48d4015801f0162021464640b1801e48d4015801f01623234007805f024a454c4e2801b04720304073c5c50aaa074a02fc00f096213b4133830500bd02c616580a30aaa021405884ed0f323c62058c2cb001e04948a989c5047203aa042c00f057e077c13389c4803f1aec015801f06f204b40078085016209441f785c504c2021c627831f01ce074c0e485490ca5039e2778ca9223d02c60079235005636d2042c6bb0056007c1bc800f246a143422384451b6a48d427e83ef04c2069c18e845524a22b4458581fb1599007e0079235025a028c0e68251003e193c32a85cb0a1a111c16e8f2f000a00546278b110482034c3e181b4803f003c91a81cd07520904092854f025a028c12883ef06f202c427e80850a1a039c0c2903d01824904928803f003e116c18e40e78a9e003c16e825f010e16540b740858ca234642e58c4f0c3900ae0158647001e48d405f802b0c96191c007923507520a92015c37506e609bc0079235025a057c042814304a2039c102827b04820494015924124a20adc01f816504060ca2015c205048209ec7948271015a08840a186bb09fa03fc0b1872304be000c003864d0a4e14b481e80e10a1a111c28791b900560edc1908bf1023903fe102824104f63ca413882210d7613f429085230ab206b48dc8087064600ac5f880ff09d61434159824719dd00ae5c186bd0055039e042815f06ea003c91a86bb01ce02fc2e2826103a64944629928b005d039e0079235058e42f206dc559077a40f412f4085801e036c0af837506e609bc0079235025a1aec0428205048204940d882e104b6083c2aa8ef10416058c15b8bc701cd0b8664e822983e233420d8d235040e07bc7208205027e192431e855503620acc719830317d5021600792350109057e137800f246a006c0af80db010b0214061c0c319390216042800e82bf13bc00784fd1622348c0c44105820a2012085c5c505b9041e0af8161000e08a201ec03d195d01c672f807119590416082810702150ad63258645039900f602a8a091b6900be0008931001e00bc479803d224204b491a8125228a0244499838f119a24f42ee833d19764aa465a403d805e23cc0238936805f000449882b5127a20ec01e893b127e20a4017403d856a24f40008931127e0d4c007808b22e20494048803c830b149c0c242df995e088c6da42b5800224c40079235067a206214ac07d03590616296818484d314d415a41758de20a52031c4ad02e9017e031805e828309a400740598282016216ec1ad001d03ce079808a85b7051432d810e85b31b9c407915b0d623da2037c4ad00dd0b562b78796845f03cc11742cb9b6a071a0c2c18502a7054c38842c78c9202fa0e6c875039902864b280a112010b1626a8c48805f0d4c17a8d1b005d0b06160809a83cf2e140f381e303e22e520f3cb8d03ce2f12088c287022104862118429024245ea160c94f100e2532128c251000204bc77082c1129500f6063803c85830004128812f088a144c09281e1257e253c4a688f506aa031c7ce42a3844208545734251858211140078221246a42f41288485076a0eb488f82a3084e172c10a800507360b1431e82a4858b48d432a81d30aaa3232160c4450582003c1109235217a09440928485076a0eb488f82a31e4e0b1421382150c8249440cc86651fce347448142c5888a4afc7a98078858307840008445257e253c4a688f509f21b7c07882c112964a1440983f9217a0492160c12f1dc10ad60a786f485673abc75683ff198501e62148427090a474202cc07900b2007a157cac11586) (ReplayFast.packedGroup 6 0x58c29084e309c21a1c1964039836e0134027845508b60164947803880b313842688559031100e60db804d009e116422d82850071013e10781f6809b06dc27184e1057a0ac415f803904e20cb201cc4e308aa00dc79684e1009a016201bcd9909c6138401b8039056e013c040809d013e2e4420180c315e1027e04f809d006e013c01c82b70586138c27080b7018707d4196409f806e00e415e82b7009e054404f809d0186003c07681f5175503b60768363022e2f0a076c5d313e2067c0ce80ed15fa2f7456983dd17b503b61fe840315fe2c041ee8ac081872eb42de8b8503ea100c57a409f89c2138c01b8039056e013c16184d1026e1c4a04ec03700720adc27184e1065a00dc027815100720adc15e81e917662e9c5b9848b09022cac57783e6810300dc0278039056e138c270805983ba0cb2027c03700720adc16182bd09161204027809707ce19ac02c8081040e368a040c04f246a2f1404081551e522e1204bc54f045d020601b8039057a2ecc15b8b73174d016601b8039009e48d415b82bd15f22bcc57a8155170a3ca41688aec809f48d401c804f01b6025c57c8b0503fa2bc2027c48d090200dc01c805909160f841f39235009e2e1401f845b02b242dc0d4809f0102025c0958456812f025c6d38b8c812f07ec1038b9480b348d40278b850916120410c83e30186027201cc03709c6138401c82b9026a04e402c84810916025c1f183e701da0574578804f040e2e140618b9482bb1204245809707c60f9c32581bb03b201620aac1f103de2c1209cc03700720afc04b8ad080b300dc01c82b909c6138402c813588d60cb202cc0ed00b207740f48138812f00dc01c82b909c6138409a8137007203b409a866b0ab2122c246848104ea08640d483e116ce025c5cc857908ae08fc5c2413581da00e42ac8135046a2e345ca81e7040e11ac578413581da04d45c281dd08d604e65c88b9508062bc209ac03700720ae42de411788062be2076c03700720ae427184e1065a03b401b8d7300720afc2ac848b091a12042358af50ed6045c582845703d231b413a83e1035204ae04b8578822f2bf401b81fd02a2045c1fe8afe822f07f4007836307ba2c04316819f10c2111c4f58aeb008e04d2076c0371ae600e415f84e309c2137c268805908d62bd457480e3055d030e32287ec80b3138427180371fe200e60618059007211ac01b8b3b01da2b7c5d582b101c62ee2076c0c300b200e42358b85173a04fc66e812a818700e491a81ea80b300e402c80ed246a003c5c684e108aa13441008713172a1bfc08b4059807211ac5c2803b006e04fc270848b09a2120409c8bc303c6003c100815102ba1c4c5ef86ff04562c8466e83e308b6122c2408cdd00b20f9c5698b6f0186061209cc1550ea604e20aac03908d62e1401b813f09c213440f1800f040205440ae81390e262cdc22f86ff02aa33745874155891612041f383e3018605520c2c18717b227c20aad0e1129a09944bf4039807204e622a8124822f000454140398072045a09bc1e9065900e66b98038816f02dc2018be30dfe2f0a05bcaf90dfe2c22026c455022e04943a98b37040e00e6574845f15f900de22a8039016e04e401b8035009a087c10e81b4809b00dc92d845908aa1234240804d0ab234fa026c139001e00dc01a8455009a44ac0de8001024a1d4c09b8930822f2cec6d48b08809b13842688713016e00e4051800f090200dc92d8035027e116c24686d1022e42dc026411788aa045c18b86e1177100de0aa800f006d0556240848b07ce153c09c80b70072116422a8237009e16b42d78b850d421fb40da40378902122c1f3854f027e116422a84d1006e4cbc3508597001504de09b8b3b053e2ee209bc2a1055a2cca01bc039090200dc2708455091a134400081550e2604dc36a8672806f00dc0aac1e909c6138422c845b050a0cb201bc48109160f9c05b8039006e028a09bcbe31612100c5fb403788b2153c0df80370b2e0c3a061c63f0b26174205bc48b090202dc1f383e30c9608b40dd800f04f102de01c848b0902496c335821303720f8400780b7026e111c13c40b795d62d242018b468073122c2408039016e1d9c0f5821307cd02de034803b0916120406183e7267a153c2d7845508b21a8422a80b70249030e504813f09c2134492d8cdd08d62e1491a818502aa06f406181898e224cba061c4e108aa123426884810e26030c36b81170255061692d846b170a04fc66e8a0924de030c504926f09c21344389812b0076115424684810f22045a061c4e109a21c4c22a8b2f171a2e548b080ed018504ae1158b28822f000433940c3973a0ab4532409d97f62f3c0fe8ba081032bc4576823115c9013e0278af903c62bc2027c1ef03ca2e32019c1bb0db1000e0078091006601a400780c3000618f46da4003801e01a40198db5001e01a4019809d018606141ba837304de013c00d81d302c6000c00281170b86191c3248325106609342e080fb01022b9c0508c54822f3a7c8df40c3801e00cc0c28069018603d61b98db48187003c027834b006601a464e8cd30486330a04ec03300d2030c007404f801e15540198069018500ce0c28069001e171404e812d051203d401981d503a615240d38375237e09340274033813a0d5c019837900d2003c08b89c50386323208bc0f51b55))) (q (q (ReplayFast.packedGroup 6 0x1a40e640218016003c1b78375010e3c5c4e28f91090e146400bc64303b1002e001800b001e001c379835910760de400b881d00a2419c41980be802f0d6492280170161002e7c886b5091a003c280800b0de60d646f88021009640145128245059d00863798051042a13b4833801524a20b3c142400b81e63e4424386b70d6a12545ac800f000e48d437983591be232e400b85cb035a08241108051028e001400a84ed0a1a419c2ad854f01a610941f0828517ce185c03a801f01220284005401786b20de46f886f31f221ad424a8497090e2d640078a25200a1444321906103b206940dc815700c2016a005c0271809002676686bd1d8d001e7c980170cca002400586f322b6183c308814f00660b8c01080070185008600b80090d6213b4715868102b5001e004800b09721bcc8ad860f002e18440a786b10076001c987865b017a0a2a003c03b000e019c13c8009001612e4379915b0c1e005c308814f01aa1ac40188021051600dc07b403b83da4352019c6b109720024003806704f21bcc8ad800b1b92056c1ca80170c1e18440a782db006200cc0008930806703546604031836e00ca005c00b03da3e9a010c0c900422cc41548b5680430a4c1488b2c80171ac40338017000e09e4379915b014e39540f684b91e2e1464351844b06124632003c0170012019c25c800b06d6008426884d509ae13b48ad80310d061a440ad803b0d6214040e680ab00fa3fbc781935d012a15c400389b880771ac496782bf0db21f6c196403189721ac4018802109da454c005836b09aa456c16a8f7109a23e4c03385010076028c78180571dfa00044a6800105de24c414685d706763a4202bc4210106048a01dc02109da002c1b5801700624b3c26a84d7026900c6005836b004213548ad84ed09720b547b88f93002e019c0e680ab00fa407c9088ed11fde0c64781935d253e05e4018854b0d96072c79d40318faa073c018934f13c500c600089e713be27a40f989888043002c25c8511004200c40e680ab00fa4d6c14e80ec80634d6c25c86b1004214447838f93006200dc145403189721ac401886d9002e0afc005806706d6008401d80a30ab2140472a86a30de6023201dc3ef01d900de842811f025d00c600b8559004212e4288800b0012019c2808181006216640d5813d006e028c01d8ed7012900de3ed841903f100c601b80170ab2002436584b90a22002c1b580670d621a74113825d0a5206ac39a87db00623bf201bc017001215643418f931e0e008401b874f021d00de0c08175023604ba010cf9309c23dc41ae938e801702cc01b84b900ce035c288844b0aba1b9c0498009002e19fc35889dd00163e2402b8041203e0f9c783850122ba01fc06c8d0908b60084171868d04023e4c332812f0cc2037206cced7242102ce25c86b113ba005c00480670aba19fc0c840378972035c0338037012602cc06c81c681db07e484240d98a02157438090ac81671bcc06b80b309721ac436c806722b63e2406c40d780ce13540a5915a816712e403380b305d61572059c4b90a22005c049800900ce157443b86cb22ba19fc08c9153089615c41f3403789721ac44ee800900ce134422c87250a22056c0598037089502ce39284b9002e00245c4802105c613847b885731a1a115422d80931f26199403381c70632157434680b3039e035c06ed34f018700048348a508167005c3468f930619024e25c86b113ba019c06e834b22b9005e5af829b0012030c04981bf0b3216940d580170b9616fc055401780120a6c04985a503022d7c0df80c3266a019c25c81691fd20c6400b4093818602cc14d80670d6212e43798f7122b63cec0bb881f1f26148429181cd0156024c03e83191da20b32061cb5f0536019c0e280c309aa22f478340c39e963dc2059cb5f0536002403385a30b5e06047a586b100ce0a6c2d18597001205c40c081ab032616bc5af84b9266a157405580a301da02cc15882c51e0d02ce14d800916be168c06181808013019c25c808b00121a3499a40178aba02aa004c143027e002400b855d016503265d28b5b052e2cd2033cf9300ce045c9ae802f261204bc06a80c90249045e25c8117028a050c090812b058a287a095c143027e000c058412196b2000441741178d624d6c3048607029e09a408b40678d6212e49ae86f31f264d6c3048607024242141a08f9326ba000425c808b005e0b6419d819b01e2019c98485c9150504861348a1f09ae2c940a78117829a0a6a076d26f14720a6a061c37103d902de27780031621027e923894a813b011c403809a810300044a540638eae01cc41784ef246a024401585d30bbe020419c802f16a23fe409292a9051a19940bf80c700c6318c3d48943057610b482681e10c160ecc09040818bca024491a875700e60204017809d25520a3465a409d8eae1a6478c4081a46a0a1c0628c6101aa3e3410d912f217a32d415a8c0b0c920f0c62040598972003c1858375039a021410282390331013e726844706ea3ee2026c5cb0c9d010e3ad8fec807300dc02780390372321c0214039809e07ac66b8059007207c42358b848073013c66b804d00722ecc6ac8ad880b300e4568404f809a00dc22a8f2d036501360fb8039009a2ef406d821b034a0adc5d48b76809b00e43358b3d15c22ef201cc039036e07ac14082b10076) (ReplayFast.packedGroup 6 0x264103804518a1007e007817b037606940db8003004e00260078009040e324463b82d306e6330a004cc510012038c1068d46803b013c02b801f06d60004008801d0c7610da027c0b7003f007c029800f246a000c0098059009e0c1c01686930d220e64030833d25060244663406180060d9a02cd2351fce260a029c057000e020200fc01f00a6015e000803680a7000400f894d002223d495f894306be01041a781150f321d741a28072803b015c00f801d105e014c1b54057816e0074003894a8097097c0ee403593fa06540c14031a46a02fa016c6d3246a00d4016805700b216742d580a30062073201ac0590b3a16ac32582b5014600c60b18237007e0c64164402d80b200d42c8859d0b5600b4328823500960c640d7820b22ca00c201ac59d0b56190405181cd0b96097a016c0590b5216442ce85ab0ca20dcc0b990d5006a00b40824035806a08147c68164806b00d41e040598b5601641bc864b017e0814152405d9922081c712405980be015e2d58148802f005c026ce41040e327200bc1ef045100266288ebb1d8e33447128009002d01160d18ec6805f00bc7648ec70c4a39a2017cecb1cda18843168e6e8057351c6a486211a89006602680a28027003c009826700b1005600a8221040603f42754013805e002c007850501aa01840b082230056004c066804500060062022c02f001e01840b080d500560b7c116822300262714022869f097201aa015c02f001e05840b38005044608cc092805d04de000c02b802b00c50176017800f02c201740228063805e003c0b3800508620b7202ec00b0a0a0334017800f02ce0014130801880af003c08580c0808b13bc4e2802f001e022c001870d00ae011425c805c802709bc0094061801e016691a800f000602fa02bc4ef02a500be007806104ce0354017805900c215642aa854f001e099c0368125246a015c03389c50e8e496200cc00f246a04943868063001e48d4108801880db003c91a800f00c2099c09280590ab215542a7823301820dd4033c06312760244126402f80c2003c133802f024a48d404880d52651018e048932880b301842ac85550a9e003c11982670a46148404584b9032e1b4c0a08125020e09ac060805906de419c28a4061800614840078061052a023a030c0bf001d017e028807080b705f407c820703e2326202bcf5122a606d400740178a7a005a027c04f2289014602881ff03f63a9a028ccd103fa32fa00bc3c30ac6005c2c5404597e61a843ce91d6807700ec4a6833b018a004481888f4808300dc003894b09da442c092403b80760a1c5b88041024a13c400888f5129600dc373882f024e2524022917d0eb61d743e387af0e1e199402884ab094e25044a385bb253901467be894a809316fc0a3404580220d3c47a40418076252c355828716e2445201dc037000e42b44a3834105d6049400880cb11ea03c49178112806f00744a3894f002223d404f801111ea00744a38037024a253c417809d073e25348b8827c806f00744a3849d129e42cc024401d807620bc00e8125006e45c4020401d802223d44a7801d00ae250c02289410eae47f44a4404580a20076229801111ea253c4a584a1015e01144a083a51286078400e8948808b004447a8757008a252202bc01103c2010409284ef0b762504028c01111ea253c88c87b122ee12fc0658930808320bc02080368093004447a4045a27a253a01dc011058100de4a5801100a2252447a8d07129d007621d801111ea03c41e4838f129a13bc0849119098e1b743d287b108c1004600e8011024a0a9c3768fd70cca128c4658c1f0f76252c38a91770b1e24c200ec011024a00744a7894d020201244a5401d80220494153800712960074885894c803b001c022894a8023004402f894e80230a9c008803700b6015c4a440118e2e011c15389310022007419d894d23ee00ec4a4405f849e0a9a02dc2a7008e1c5c4a681111262016c4a584b109da04ca02dc4ed0d2643cc89a8799088a242c180894112860bc40374049854e12e40238717129a044449886df105e1174063805f05c60bc44858049129244d47268dc7047a0744146814f0252350420581db01f63774196404988ba253436f86ad0e2e0a9c02d89430092204c401405f824a25341418a2280af0a9c27680571bd6253a02bc2a700ae250c17e803b1299015e38b82a7096213b430f882f15322054516894b0082015c4a6405b929e0a9c8078125102620542c6900105ae02a41c6880d0519015e15384ed0df2140c258894f129203ec2ea8047022224c42eb882f0bfa2a64124816f102a205c4858151145a1f9c131894b04a60c2482486930c6a18cc03b80cf087615ec052807307ea05aa024c80b0092175c36f84f905fa0fb43d5812502061cc2028c8f5129e0144878894680a303c44a786a900a220444a6405180c647da022c125008a0a9c86388f4808b011499a403789621a6496a93730076033c01b89488077187c278882f054e01044a584b102d900de3ab916f0e1900d64868439122500ce1028219006a01d40368447096e0702018c0bb04aa00ba013ce89040e32ca010c00502c5005e1e187df0e7e21b2005c00b0042017c00789c5004e0dd41b78087002e002c013837506de02d2013c00b001e008402f89c50472454c042800300d206d2010c0030042)) (q (ReplayFast.packedGroup 5 0x11ac02f400d8012003c91a802706e60dd40078015040a016401a820b0592025c19285211e5206b4006908d00450026013800f002a08140098241024a02440198003246a00bc00f80e9002e32fc1ba82b71e52025c004402f8006003c10282410026006c2ac82b9207a058c002802b06e606b4192402b85ba028a013c02700d200aa013c00f002a08140138241005e08e40ef80e4805f009c00a800f06fe007600e81d8804f009c034837f002a006c01e8d8c804f01a401a801504e2003c102823903be009c833847301c9009e007836f0555008e0048022802b01a400a802f004e06e4011804d06e600f60078c77040e07bc6d0804b1ad900be01381bb002a0dcc78b800322a606e401781d7008a0d9a017c015004e0dcc015c0030171009e0018052804b00bc066401f80a232b200ac00f002a09bc1bc8305246a00f200ac01500d201640ac800f060a0de41298025034a013401a83250ef2011c0134015801e48d4009830506f604b40078015015a000c00f801701060a8a00fc013060a0dec0968015188a055c0078159015a0de40dd81b917820e7412080d320c2000c0dc81bb00260c140058505019a007c0158c4b01c63a0a00ac00300260c141bc81b9037600e41bd812d02ae05640058505019a13f409f800f00b6143c2868017001e088400a804f26ee3d9410a85cb0ade003411d80e109b5013e588804f08560ecc1da812902bd013e007810d009d016e005800f002e09fc03c90bd22a60f940058505019a003c30c89510c46016c0eb8044809f04742ff8cf0809b000c02980590036055c0ac81b90046000c5888c1d003d00d602c82b9006a000c3864047809a0b4c02e4035801e01641588003004e00d4031804700c1009e0138e82808f011c027406180b20ac4001800f002e0c64940403580ca019c02c82b1057201840078f29009600d40dc806c806b016415882b900c2012c794806700c6003c037821900d63a0c0c78ea11c32063401a406f801e01b6011806b809a009c068820705a63892025c5550ef21714137804a80cb01940074067801e0c64032c003002d018e02c82b905620adc00786d301be0194030800f0072000c00b84f3064208848884061801e0de418c8db480b301640308107001d016602c803d001e084c0118233003e003c044827b0589018601e800f0426008c119801e80b300f40078213004608cc02c801f00350166007803d0426008c09d8339067a29b201ec00f00a60874002810b0079015e00b800e80a7017c007404f85ea2aca00bc017192d013675982071985011600f800f008a3ca40264045801e002411c83752135002600780270012) (q (ReplayFast.packedGroup 4 0x660018036802f000c04d4015800620ba009c003128d004600188f4801f000c4a6400d800624c2005c0010006252a004c001000b0044001c003000a00c40074005801e005400d8027001a00241838013000a00e41b980290282002c031804b20ce005c016855904be48e417b40178026002400a81410045002e00a8005003a003a002c015001e002c2a7816300260014085821700bd002e00a800f0026007c0068009060e005c0018019001609b423c4019801a0c1c00780190da600ac2ac80208017000c00f8017002600540068009060e003c102813f005e141425c86d30db215640d085cb00160092017d35101fe03ba00fc015001a0024183800f10c609d200bc013002a2b72009c003001200540a080568013003c91a8017001e00541028241024a002400d801f0026081405180db044a03aa00fc017001e005410282410012006c07381d9024a003c102801f018200fc92881630a4200aa00fc01b001e156481e8163000a00aa00bc009004e005c01a801f0047005403d800f0e8e017a00fc00f01ea0c9200bc015001e173c23580550027003c00a800903b10036007801305020162004c003004e005400d800f001a1564139800901460dcc74f4009802a003c006855902c60014004801b1066009c1018d4f02610036007800d00aa) (ReplayFast.packedGroup 2 0x12000400c80070016001400880150006003417a800f003e4cd434c8341243a0492007c00900020064003800b05ea0014355801101e2003c00d907f024a12c400e40098002004c00491d9002d007e1b593350aa2410402490d0803b28b40214003800600ea00dc0030081)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29396 : (runProg 6 (evenMask 217) (s29396,get4 s29396 0) p29396).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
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
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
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
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h14 h16 h23 h27 h38 h64 h72 h76 h78 h87 h93 h94 h102 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u91 := (R u27 Z1360 27)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u45 (R u38 (R u14 Z2338 14) 38) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u11 := (R u43 (R u27 (R u12 Z522 12) 27) 43)
  have good : Claims4 f s29396 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3866,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1112,Z5411,Z1112,Z1112⟩,⟨(R u38 Z1959 38),(R (R Z6710 u64 64) u128 128),(R u38 Z1959 38),(R u38 Z1959 38)⟩,⟨(R u23 Z2802 23),Z7504,(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨(R u65 Z231 65),Z4330,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u93 Z1287 93),Z5776,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u107 Z2226 107),(R Z6937 u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2975,(R Z7739 u94 94),Z2975,Z2975⟩⟩,⟨⟨(R u14 Z677 14),(R (R Z4781 u8 8) u72 72),(R u14 Z677 14),(R u14 Z677 14)⟩,⟨(R u12 Z1432 12),Z6082,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7184 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨Z992,(R (R Z4900 u8 8) u72 72),Z992,Z992⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6432,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2646,(R Z7358 u16 16),Z2646,Z2646⟩,Z3572⟩⟩,⟨⟨⟨Z35,(R (R Z3984 u8 8) u72 72),Z35,Z35⟩,⟨(R Z1145 u94 94),Z5468,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z2041,(R Z6784 u94 94),Z2041,Z2041⟩,⟨Z2841,Z7557,Z2841,Z2841⟩⟩,⟨⟨(R u23 Z320 23),Z4458,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1320,Z5852,Z1320,Z1320⟩,⟨(R u43 Z2245 43),(R Z6973 u94 94),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2996,(R (R (R Z7790 u64 64) u94 94) u128 128),Z2996,Z2996⟩⟩,⟨⟨Z758,(R (R Z4804 u8 8) u72 72),Z758,Z758⟩,⟨(R u93 Z1509 93),Z6142,(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u113 Z2507 113),Z7234,(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R Z3236 u64 64)⟩,⟨⟨Z1008,Z5217,Z1008,Z1008⟩,⟨(R Z1782 u102 102),(R (R Z6490 u64 64) u128 128),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2667,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2667,Z2667⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4033 u8 8) u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u23 Z1162 23),Z5500,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2080,Z6834,Z2080,Z2080⟩,⟨Z2873,(R (R Z7629 u64 64) u128 128),Z2873,Z2873⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z4616,(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨Z1349,Z5954,Z1349,Z1349⟩,⟨(R u45 Z2306 45),Z7011,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3075 u64 64),(R (R Z7839 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4859 u8 8) u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1572,(R Z6244 u16 16),Z1572,Z1572⟩,⟨(R u49 Z2529 49),(R (R Z7277 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3359⟩,⟨⟨Z1031,Z5298,Z1031,Z1031⟩,⟨Z1850,(R Z6572 u94 94),Z1850,Z1850⟩,⟨(R u113 Z2712 113),Z7424,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3722⟩⟩,⟨⟨⟨Z139,Z4233,Z139,Z139⟩,⟨Z1212,Z5639,Z1212,Z1212⟩,⟨(R Z2176 u46 46),(R Z6908 u94 94),(R Z2176 u46 46),(R Z2176 u46 46)⟩,⟨(R u113 Z2937 113),(R (R Z7666 u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R Z559 u76 76) u91 91),Z4712,(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨(R u27 (R Z1386 u11 11) 27),(R (R Z6026 u64 64) u128 128),(R u27 (R Z1386 u11 11) 27),(R u27 (R Z1386 u11 11) 27)⟩,⟨(R u109 Z2323 109),(R Z7086 u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u45 Z3113 45)⟩,⟨⟨Z931,(R (R Z4884 u8 8) u72 72),Z931,Z931⟩,⟨Z1625,Z6340,Z1625,Z1625⟩,⟨(R u49 Z2578 49),(R (R Z7311 u16 16) u94 94),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3467⟩,⟨⟨Z1096,Z5347,Z1096,Z1096⟩,⟨Z1884,Z6640,Z1884,Z1884⟩,⟨Z2764,Z7449,Z2764,Z2764⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3875,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1122,Z5433,Z1122,Z1122⟩,⟨(R (R u38 Z1967 38) u46 46),Z6716,(R (R u38 Z1967 38) u46 46),(R (R u38 Z1967 38) u46 46)⟩,⟨Z2818,Z7517,Z2818,Z2818⟩⟩,⟨⟨(R u65 Z239 65),Z4364,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1308,Z5782,Z1308,Z1308⟩,⟨(R u107 Z2230 107),Z6944,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2983,(R (R Z7765 u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨(R (R (R u14 Z694 14) u16 16) u46 46),(R (R Z4786 u8 8) u72 72),(R (R (R u14 Z694 14) u16 16) u46 46),(R (R (R u14 Z694 14) u16 16) u46 46)⟩,⟨Z1454,Z6094,Z1454,Z1454⟩,⟨(R (R Z2457 u16 16) u46 46),(R Z7193 u94 94),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,Z3201⟩,⟨⟨Z996,Z5198,Z996,Z996⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6454,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2651,(R (R Z7365 u16 16) u94 94),Z2651,Z2651⟩,Z3601⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3997 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u23 Z1150 23),Z5476,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2047,(R (R Z6792 u64 64) u128 128),Z2047,Z2047⟩,⟨Z2847,Z7568,Z2847,Z2847⟩⟩,⟨⟨(R Z348 u72 72),Z4568,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1324,Z5856,Z1324,Z1324⟩,⟨(R u43 (R u12 Z2249 12) 43),Z6978,(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨(R u43 Z3005 43),(R (R (R Z7795 u64 64) u94 94) u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z775,(R (R Z4809 u8 8) u72 72),Z775,Z775⟩,⟨(R (R u93 Z1515 93) u94 94),Z6162,(R (R u93 Z1515 93) u94 94),(R (R u93 Z1515 93) u94 94)⟩,⟨(R u113 Z2512 113),(R (R Z7247 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R Z3261 u128 128)⟩,⟨⟨Z1018,Z5221,Z1018,Z1018⟩,⟨(R u43 Z1793 43),(R (R Z6530 u64 64) u128 128),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨Z2671,Z7401,Z2671,Z2671⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4042 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u23 Z1166 23),Z5504,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R (R Z2097 u72 72) u102 102),(R (R Z6847 u64 64) u128 128),(R (R Z2097 u72 72) u102 102),(R (R Z2097 u72 72) u102 102)⟩,⟨Z2882,(R Z7643 u94 94),Z2882,Z2882⟩⟩,⟨⟨(R u12 Z475 12),Z4684,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R Z1356 u94 94),Z5976,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u45 Z2310 45),Z7023,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3087,(R (R Z7847 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨Z904,(R (R Z4864 u8 8) u72 72),Z904,Z904⟩,⟨(R u23 Z1580 23),(R Z6278 u16 16),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u113 Z2549 113),(R (R Z7291 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3436⟩,⟨⟨Z1035,Z5302,Z1035,Z1035⟩,⟨Z1858,(R Z6592 u94 94),Z1858,Z1858⟩,⟨(R u113 Z2719 113),Z7429,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3756⟩⟩,⟨⟨⟨Z177,Z4244,Z177,Z177⟩,⟨Z1238,Z5643,Z1238,Z1238⟩,⟨Z2201,(R Z6917 u16 16),Z2201,Z2201⟩,⟨Z2953,(R (R Z7681 u64 64) u128 128),Z2953,Z2953⟩⟩,⟨⟨(R (R u12 (R Z588 u11 11) 12) u16 16),Z4720,(R (R u12 (R Z588 u11 11) 12) u16 16),(R (R u12 (R Z588 u11 11) 12) u16 16)⟩,⟨(R u27 Z1417 27),Z6034,(R u27 Z1417 27),(R u27 Z1417 27)⟩,⟨(R u109 Z2327 109),(R (R Z7136 u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u109 Z3137 109)⟩,⟨⟨Z936,(R (R Z4888 u8 8) u72 72),Z936,Z936⟩,⟨(R (R Z1649 u16 16) u64 64),Z6356,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2603 113),(R Z7325 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3495⟩,⟨⟨Z1100,Z5376,Z1100,Z1100⟩,⟨Z1888,Z6658,Z1888,Z1888⟩,⟨Z2775,(R Z7457 u94 94),Z2775,Z2775⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3881,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1128,Z5438,Z1128,Z1128⟩,⟨Z2017,(R Z6767 u16 16),Z2017,Z2017⟩,⟨Z2830,Z7526,Z2830,Z2830⟩⟩,⟨⟨(R u38 (R u14 Z267 14) 38),Z4432,(R u38 (R u14 Z267 14) 38),(R u38 (R u14 Z267 14) 38)⟩,⟨Z1312,Z5786,Z1312,Z1312⟩,⟨(R u107 Z2235 107),(R (R Z6958 u64 64) u128 128),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2987,(R Z7778 u94 94),Z2987,Z2987⟩⟩,⟨⟨(R (R Z746 u11 11) u16 16),(R (R Z4793 u8 8) u72 72),(R (R Z746 u11 11) u16 16),(R (R Z746 u11 11) u16 16)⟩,⟨(R (R Z1462 u76 76) u91 91),(R Z6108 u16 16),(R (R Z1462 u76 76) u91 91),(R (R Z1462 u76 76) u91 91)⟩,⟨(R Z2482 u128 128),Z7208,(R Z2482 u128 128),(R Z2482 u128 128)⟩,(R (R Z3208 u94 94) u128 128)⟩,⟨⟨Z1000,Z5204,Z1000,Z1000⟩,⟨Z1755,Z6466,Z1755,Z1755⟩,⟨Z2659,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2659,Z2659⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4012 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u23 Z1154 23),Z5480,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R u38 Z2051 38),(R Z6797 u94 94),(R u38 Z2051 38),(R u38 Z2051 38)⟩,⟨Z2859,Z7593,Z2859,Z2859⟩⟩,⟨⟨(R Z352 u87 87),Z4576,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1335,Z5865,Z1335,Z1335⟩,⟨(R u107 Z2269 107),Z6997,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u107 Z3031 107),(R (R Z7811 u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R (R (R Z825 u72 72) u76 76) u78 78),(R (R Z4828 u8 8) u72 72),(R (R (R Z825 u72 72) u76 76) u78 78),(R (R (R Z825 u72 72) u76 76) u78 78)⟩,⟨(R u14 Z1531 14),Z6190,(R u14 Z1531 14),(R u14 Z1531 14)⟩,⟨(R u113 Z2517 113),(R (R Z7256 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3324⟩,⟨⟨Z1022,Z5244,Z1022,Z1022⟩,⟨(R u107 Z1819 107),Z6552,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2675,Z7407,Z2675,Z2675⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4189,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u23 Z1170 23),Z5611,(R u23 Z1170 23),(R u23 Z1170 23)⟩,⟨(R (R Z2101 u72 72) u102 102),(R (R Z6880 u64 64) u128 128),(R (R Z2101 u72 72) u102 102),(R (R Z2101 u72 72) u102 102)⟩,⟨(R Z2890 u128 128),Z7648,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4695,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u27 Z1362 27),(R Z5994 u94 94),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u109 Z2314 109),(R (R Z7033 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3099 u128 128)⟩,⟨⟨Z920,(R (R Z4869 u8 8) u72 72),Z920,Z920⟩,⟨(R u27 (R u23 Z1590 23) 27),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u27 (R u23 Z1590 23) 27),(R u27 (R u23 Z1590 23) 27)⟩,⟨(R u113 Z2553 113),(R (R Z7298 u16 16) u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3452⟩,⟨⟨Z1039,Z5306,Z1039,Z1039⟩,⟨Z1870,(R (R (R Z6599 u64 64) u94 94) u128 128),Z1870,Z1870⟩,⟨Z2731,Z7434,Z2731,Z2731⟩,Z3761⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4248,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R (R Z1248 u72 72) u87 87),Z5648,(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨Z2205,(R Z6925 u16 16),Z2205,Z2205⟩,⟨Z2960,(R (R Z7687 u64 64) u128 128),Z2960,Z2960⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R (R Z4769 u8 8) u72 72),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R u27 (R u12 Z1421 12) 27),Z6054,(R u27 (R u12 Z1421 12) 27),(R u27 (R u12 Z1421 12) 27)⟩,⟨(R u109 Z2361 109),(R (R Z7171 u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u109 Z3145 109)⟩,⟨⟨(R (R Z983 u87 87) u91 91),(R (R Z4892 u8 8) u72 72),(R (R Z983 u87 87) u91 91),(R (R Z983 u87 87) u91 91)⟩,⟨Z1657,Z6384,Z1657,Z1657⟩,⟨(R u113 Z2613 113),(R Z7338 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3547⟩,⟨⟨Z1104,Z5380,Z1104,Z1104⟩,⟨(R u45 Z1905 45),(R (R Z6686 u64 64) u128 128),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R Z2783 u102 102),Z7480,(R Z2783 u102 102),(R Z2783 u102 102)⟩,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3885,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1137,Z5442,Z1137,Z1137⟩,⟨Z2025,(R Z6775 u16 16),Z2025,Z2025⟩,⟨(R Z2837 u87 87),(R (R (R Z7538 u64 64) u94 94) u128 128),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),Z4451,(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨Z1316,Z5798,Z1316,Z1316⟩,⟨(R u107 Z2241 107),Z6965,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2991,(R Z7784 u94 94),Z2991,Z2991⟩⟩,⟨⟨Z752,(R (R Z4797 u8 8) u72 72),Z752,Z752⟩,⟨(R u93 Z1503 93),Z6124,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R Z2486 u128 128),Z7227,(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3226⟩,⟨⟨Z1004,Z5209,Z1004,Z1004⟩,⟨(R Z1778 u102 102),Z6482,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨Z2663,(R Z7384 u16 16),Z2663,Z2663⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4026 u8 8) u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u23 Z1158 23),Z5496,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R u38 Z2060 38),(R (R Z6817 u64 64) u128 128),(R u38 Z2060 38),(R u38 Z2060 38)⟩,⟨Z2867,(R (R (R Z7604 u64 64) u94 94) u128 128),Z2867,Z2867⟩⟩,⟨⟨(R u65 Z437 65),Z4584,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1342,Z5869,Z1342,Z1342⟩,⟨(R u107 Z2274 107),(R Z7004 u94 94),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R Z3047 u91 91),(R (R Z7822 u64 64) u128 128),(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4834 u8 8) u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u14 Z1536 14),Z6220,(R u14 Z1536 14),(R u14 Z1536 14)⟩,⟨(R u49 Z2523 49),(R (R (R Z7264 u64 64) u94 94) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3351⟩,⟨⟨Z1027,Z5276,Z1027,Z1027⟩,⟨Z1837,Z6562,Z1837,Z1837⟩,⟨Z2679,Z7413,Z2679,Z2679⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4194,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u23 Z1205 23),Z5615,(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6902,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2921 113),(R Z7655 u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z510 u78 78),Z4701,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u27 Z1382 27),Z6014,(R u27 Z1382 27),(R u27 Z1382 27)⟩,⟨(R u109 Z2319 109),(R Z7054 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3103 u128 128)⟩,⟨⟨Z924,(R (R Z4873 u8 8) u72 72),Z924,Z924⟩,⟨(R u93 Z1602 93),Z6312,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u113 Z2557 113),(R Z7305 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3462⟩,⟨⟨(R u93 Z1076 93),Z5311,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1879,(R (R Z6628 u64 64) u128 128),Z1879,Z1879⟩,⟨Z2749,(R (R Z7443 u64 64) u128 128),Z2749,Z2749⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4298,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1252 u72 72) u87 87),Z5758,(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨(R u43 Z2216 43),Z6932,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2968,(R Z7703 u94 94),Z2968,Z2968⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4777 u8 8) u72 72),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1426,(R Z6066 u94 94),Z1426,Z1426⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7175 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3158⟩,⟨⟨(R (R Z988 u87 87) u91 91),(R (R Z4896 u8 8) u72 72),(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨(R (R Z1673 u94 94) u128 128),(R (R Z6400 u64 64) u128 128),(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨Z2626,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2626,Z2626⟩,Z3553⟩,⟨⟨Z1108,Z5405,Z1108,Z1108⟩,⟨(R u38 Z1949 38),Z6696,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨Z2787,Z7496,Z2787,Z2787⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3868,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1113,Z5413,Z1113,Z1113⟩,⟨(R u38 Z1962 38),(R (R Z6712 u64 64) u128 128),(R u38 Z1962 38),(R u38 Z1962 38)⟩,⟨(R u23 Z2805 23),Z7506,(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨(R u65 Z232 65),Z4334,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1299 93),Z5777,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u107 Z2227 107),Z6939,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2976,(R (R (R Z7740 u64 64) u94 94) u128 128),Z2976,Z2976⟩⟩,⟨⟨(R u14 Z679 14),(R (R Z4782 u8 8) u72 72),(R u14 Z679 14),(R u14 Z679 14)⟩,⟨(R u12 Z1433 12),Z6084,(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7186 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨Z993,(R (R Z4901 u8 8) u72 72),Z993,Z993⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6440,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2647,(R (R (R Z7361 u16 16) u64 64) u128 128),Z2647,Z2647⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z3988 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1146 u94 94),Z5469,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2043,Z6788,Z2043,Z2043⟩,⟨Z2843,Z7558,Z2843,Z2843⟩⟩,⟨⟨Z341,Z4461,Z341,Z341⟩,⟨Z1321,Z5853,Z1321,Z1321⟩,⟨(R u43 (R u12 Z2246 12) 43),Z6974,(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨Z2997,(R Z7791 u94 94),Z2997,Z2997⟩⟩,⟨⟨Z767,(R (R Z4806 u8 8) u72 72),Z767,Z767⟩,⟨(R u93 Z1510 93),Z6152,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u113 Z2508 113),(R (R Z7237 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3237⟩,⟨⟨Z1009,Z5218,Z1009,Z1009⟩,⟨Z1784,(R (R Z6492 u64 64) u128 128),Z1784,Z1784⟩,⟨Z2668,(R (R (R Z7396 u16 16) u64 64) u128 128),Z2668,Z2668⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4034 u8 8) u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u23 Z1163 23),Z5501,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2081,(R Z6839 u94 94),Z2081,Z2081⟩,⟨Z2876,(R (R Z7632 u64 64) u128 128),Z2876,Z2876⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z4674,(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,⟨Z1353,Z5956,Z1353,Z1353⟩,⟨(R u45 Z2307 45),(R (R Z7015 u64 64) u128 128),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3077 u64 64),(R (R Z7841 u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4861 u8 8) u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u27 (R u23 Z1577 23) 27),(R Z6248 u16 16),(R u27 (R u23 Z1577 23) 27),(R u27 (R u23 Z1577 23) 27)⟩,⟨(R u49 Z2530 49),(R (R Z7282 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3432⟩,⟨⟨Z1032,Z5299,Z1032,Z1032⟩,⟨Z1853,(R Z6574 u94 94),Z1853,Z1853⟩,⟨(R u113 Z2713 113),(R Z7425 u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3733⟩⟩,⟨⟨⟨Z141,Z4234,Z141,Z141⟩,⟨Z1214,Z5640,Z1214,Z1214⟩,⟨(R Z2177 u46 46),Z6910,(R Z2177 u46 46),(R Z2177 u46 46)⟩,⟨Z2942,Z7669,Z2942,Z2942⟩⟩,⟨⟨(R u12 Z579 12),Z4713,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1413,(R (R Z6028 u64 64) u128 128),Z1413,Z1413⟩,⟨(R u109 Z2324 109),(R Z7098 u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u45 Z3117 45)⟩,⟨⟨Z932,(R (R Z4885 u8 8) u72 72),Z932,Z932⟩,⟨Z1636,(R (R Z6348 u64 64) u128 128),Z1636,Z1636⟩,⟨(R u49 Z2579 49),(R Z7316 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3489⟩,⟨⟨Z1097,Z5350,Z1097,Z1097⟩,⟨Z1885,Z6646,Z1885,Z1885⟩,⟨Z2769,Z7451,Z2769,Z2769⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3876,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1124,Z5434,Z1124,Z1124⟩,⟨(R (R u38 Z1968 38) u46 46),(R Z6722 u94 94),(R (R u38 Z1968 38) u46 46),(R (R u38 Z1968 38) u46 46)⟩,⟨Z2819,(R Z7522 u94 94),Z2819,Z2819⟩⟩,⟨⟨Z247,Z4429,Z247,Z247⟩,⟨Z1309,Z5783,Z1309,Z1309⟩,⟨(R u107 Z2232 107),(R (R Z6945 u64 64) u128 128),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2984,(R (R Z7768 u64 64) u128 128),Z2984,Z2984⟩⟩,⟨⟨(R (R (R u14 Z695 14) u16 16) u46 46),(R (R Z4789 u8 8) u72 72),(R (R (R u14 Z695 14) u16 16) u46 46),(R (R (R u14 Z695 14) u16 16) u46 46)⟩,⟨Z1457,(R (R Z6098 u64 64) u128 128),Z1457,Z1457⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),Z7194,(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,(R Z3205 u128 128)⟩,⟨⟨Z997,Z5199,Z997,Z997⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6456,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2652,(R (R Z7368 u16 16) u94 94),Z2652,Z2652⟩,Z3602⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3998 u8 8) u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u23 Z1151 23),Z5477,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2048,Z6794,Z2048,Z2048⟩,⟨Z2852,(R Z7569 u94 94),Z2852,Z2852⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4572,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1325,Z5861,Z1325,Z1325⟩,⟨(R u43 Z2250 43),Z6980,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u43 (R u27 Z3009 27) 43),(R (R (R Z7796 u64 64) u94 94) u128 128),(R u43 (R u27 Z3009 27) 43),(R u43 (R u27 Z3009 27) 43)⟩⟩,⟨⟨Z776,(R (R Z4810 u8 8) u72 72),Z776,Z776⟩,⟨(R (R u93 Z1516 93) u94 94),(R (R Z6168 u64 64) u128 128),(R (R u93 Z1516 93) u94 94),(R (R u93 Z1516 93) u94 94)⟩,⟨(R u113 Z2513 113),(R Z7248 u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R Z3262 u128 128)⟩,⟨⟨Z1019,Z5238,Z1019,Z1019⟩,⟨Z1807,(R Z6534 u94 94),Z1807,Z1807⟩,⟨Z2672,(R Z7402 u94 94),Z2672,Z2672⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4044 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u23 Z1167 23),Z5505,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R (R Z2098 u72 72) u102 102),(R (R (R Z6855 u64 64) u94 94) u128 128),(R (R Z2098 u72 72) u102 102),(R (R Z2098 u72 72) u102 102)⟩,⟨Z2885,Z7644,Z2885,Z2885⟩⟩,⟨⟨(R u14 Z478 14),Z4688,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1357,Z5980,Z1357,Z1357⟩,⟨(R u45 Z2311 45),(R (R Z7026 u64 64) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3093,(R (R Z7850 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨Z905,(R (R Z4865 u8 8) u72 72),Z905,Z905⟩,⟨(R u23 Z1581 23),(R Z6284 u16 16),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u113 Z2550 113),(R (R Z7292 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3437⟩,⟨⟨Z1036,Z5303,Z1036,Z1036⟩,⟨Z1859,(R Z6594 u94 94),Z1859,Z1859⟩,⟨(R u113 Z2720 113),Z7430,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3758⟩⟩,⟨⟨⟨Z183,Z4245,Z183,Z183⟩,⟨Z1240,Z5644,Z1240,Z1240⟩,⟨Z2202,(R Z6918 u16 16),Z2202,Z2202⟩,⟨Z2957,Z7683,Z2957,Z2957⟩⟩,⟨⟨(R u12 (R Z589 u11 11) 12),Z4728,(R u12 (R Z589 u11 11) 12),(R u12 (R Z589 u11 11) 12)⟩,⟨(R u27 Z1418 27),(R Z6038 u16 16),(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u109 Z2328 109),(R (R (R Z7144 u64 64) u94 94) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u27 (R u23 Z941 23) 27),(R (R Z4889 u8 8) u72 72),(R u27 (R u23 Z941 23) 27),(R u27 (R u23 Z941 23) 27)⟩,⟨(R (R Z1650 u16 16) u64 64),Z6364,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2604 113),(R Z7330 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3496⟩,⟨⟨Z1101,Z5377,Z1101,Z1101⟩,⟨Z1889,Z6664,Z1889,Z1889⟩,⟨Z2778,(R Z7459 u94 94),Z2778,Z2778⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3882,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1131,Z5439,Z1131,Z1131⟩,⟨Z2018,(R Z6769 u16 16),Z2018,Z2018⟩,⟨Z2834,Z7527,Z2834,Z2834⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4446,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1313,Z5787,Z1313,Z1313⟩,⟨(R u107 Z2236 107),Z6959,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2988,(R (R (R Z7781 u64 64) u94 94) u128 128),Z2988,Z2988⟩⟩,⟨⟨(R (R Z747 u11 11) u16 16),(R (R Z4794 u8 8) u72 72),(R (R Z747 u11 11) u16 16),(R (R Z747 u11 11) u16 16)⟩,⟨(R (R Z1463 u76 76) u91 91),Z6112,(R (R Z1463 u76 76) u91 91),(R (R Z1463 u76 76) u91 91)⟩,⟨Z2483,Z7211,Z2483,Z2483⟩,(R Z3209 u94 94)⟩,⟨⟨Z1001,Z5205,Z1001,Z1001⟩,⟨Z1771,Z6476,Z1771,Z1771⟩,⟨Z2660,(R Z7377 u16 16),Z2660,Z2660⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4016 u8 8) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u23 Z1155 23),Z5491,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R u38 Z2052 38),Z6801,(R u38 Z2052 38),(R u38 Z2052 38)⟩,⟨(R Z2862 u64 64),(R (R Z7596 u64 64) u128 128),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u1 Z414 1),Z4580,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1336,Z5866,Z1336,Z1336⟩,⟨(R u107 Z2270 107),(R (R Z7000 u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u107 Z3033 107),(R (R Z7814 u64 64) u128 128),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R (R Z826 u76 76) u78 78),(R (R Z4829 u8 8) u72 72),(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨Z1532,Z6194,Z1532,Z1532⟩,⟨(R u113 Z2518 113),(R Z7257 u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3325⟩,⟨⟨Z1024,Z5245,Z1024,Z1024⟩,⟨(R u107 Z1827 107),Z6554,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2676,Z7408,Z2676,Z2676⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4190,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1201,Z5612,Z1201,Z1201⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6882 u64 64) u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2891 u128 128),(R (R Z7651 u64 64) u128 128),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4696,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u27 Z1365 27),Z6002,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u109 Z2315 109),(R (R Z7035 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3100 u128 128)⟩,⟨⟨Z921,(R (R Z4870 u8 8) u72 72),Z921,Z921⟩,⟨(R u27 Z1591 27),Z6296,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u113 Z2554 113),(R Z7299 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3454⟩,⟨⟨Z1040,Z5307,Z1040,Z1040⟩,⟨Z1875,(R (R (R Z6600 u64 64) u94 94) u128 128),Z1875,Z1875⟩,⟨Z2734,(R Z7435 u94 94),Z2734,Z2734⟩,Z3762⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4276,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1249 u87 87),Z5651,(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z2206,(R Z6926 u16 16),Z2206,Z2206⟩,⟨Z2962,(R Z7688 u94 94),Z2962,Z2962⟩⟩,⟨⟨(R u45 (R u14 Z625 14) 45),(R (R Z4771 u8 8) u72 72),(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨(R u27 Z1422 27),Z6058,(R u27 Z1422 27),(R u27 Z1422 27)⟩,⟨(R (R Z2381 u78 78) u102 102),(R (R Z7172 u64 64) u128 128),(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R (R Z984 u87 87) u91 91),(R (R Z4893 u8 8) u72 72),(R (R Z984 u87 87) u91 91),(R (R Z984 u87 87) u91 91)⟩,⟨Z1659,Z6386,Z1659,Z1659⟩,⟨(R u113 Z2614 113),(R Z7340 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3548⟩,⟨⟨Z1105,Z5381,Z1105,Z1105⟩,⟨(R u109 Z1930 109),(R (R Z6688 u64 64) u128 128),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2784 u102 102),(R (R Z7485 u64 64) u128 128),(R Z2784 u102 102),(R Z2784 u102 102)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3886,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1140,Z5464,Z1140,Z1140⟩,⟨Z2028,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2028,Z2028⟩,⟨(R Z2838 u87 87),Z7543,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4452,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1317,Z5807,Z1317,Z1317⟩,⟨Z2242,Z6967,Z2242,Z2242⟩,⟨Z2993,(R (R (R Z7786 u64 64) u94 94) u128 128),Z2993,Z2993⟩⟩,⟨⟨Z753,(R (R Z4798 u8 8) u72 72),Z753,Z753⟩,⟨(R u93 Z1504 93),Z6128,(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u49 Z2490 49),Z7228,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z3232 u64 64)⟩,⟨⟨Z1005,Z5212,Z1005,Z1005⟩,⟨(R Z1779 u102 102),Z6484,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨Z2664,(R (R (R Z7387 u16 16) u64 64) u128 128),Z2664,Z2664⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4027 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u23 Z1159 23),Z5497,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u38 Z2061 38),Z6819,(R u38 Z2061 38),(R u38 Z2061 38)⟩,⟨Z2869,(R (R Z7611 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨(R u65 Z440 65),Z4588,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1343,Z5870,Z1343,Z1343⟩,⟨(R u107 Z2276 107),(R Z7005 u94 94),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3052,(R (R Z7829 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4835 u8 8) u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u14 Z1538 14),Z6226,(R u14 Z1538 14),(R u14 Z1538 14)⟩,⟨(R u49 Z2524 49),Z7267,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3352⟩,⟨⟨Z1028,Z5280,Z1028,Z1028⟩,⟨Z1838,(R (R Z6565 u64 64) u128 128),Z1838,Z1838⟩,⟨Z2680,(R Z7414 u94 94),Z2680,Z2680⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4195,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u23 Z1206 23),Z5616,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6903,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2928 113),(R Z7656 u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4703,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u27 (R Z1383 u11 11) 27),Z6016,(R u27 (R Z1383 u11 11) 27),(R u27 (R Z1383 u11 11) 27)⟩,⟨(R u109 Z2320 109),(R Z7056 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3104 u128 128)⟩,⟨⟨Z926,(R (R Z4874 u8 8) u72 72),Z926,Z926⟩,⟨Z1608,(R Z6314 u94 94),Z1608,Z1608⟩,⟨(R u113 Z2558 113),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3463⟩,⟨⟨(R u93 Z1077 93),Z5312,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1880,Z6630,Z1880,Z1880⟩,⟨(R u38 Z2750 38),(R Z7444 u94 94),(R u38 Z2750 38),(R u38 Z2750 38)⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4300,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1254,Z5760,Z1254,Z1254⟩,⟨(R u43 Z2217 43),Z6933,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2970,(R (R (R Z7704 u64 64) u94 94) u128 128),Z2970,Z2970⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4778 u8 8) u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u12 Z1429 12),Z6072,(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7176 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3163⟩,⟨⟨Z989,(R (R Z4897 u8 8) u72 72),Z989,Z989⟩,⟨(R (R Z1674 u94 94) u128 128),Z6404,(R (R Z1674 u94 94) u128 128),(R (R Z1674 u94 94) u128 128)⟩,⟨Z2628,(R (R Z7353 u16 16) u94 94),Z2628,Z2628⟩,Z3559⟩,⟨⟨Z1109,Z5408,Z1109,Z1109⟩,⟨(R u38 Z1953 38),(R (R Z6698 u64 64) u128 128),(R u38 Z1953 38),(R u38 Z1953 38)⟩,⟨Z2795,(R (R Z7500 u64 64) u128 128),Z2795,Z2795⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3873,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1114,Z5416,Z1114,Z1114⟩,⟨(R (R u38 Z1964 38) u46 46),Z6713,(R (R u38 Z1964 38) u46 46),(R (R u38 Z1964 38) u46 46)⟩,⟨(R u23 Z2807 23),Z7507,(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R u65 Z233 65),Z4336,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1304 u91 91),Z5778,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u107 Z2228 107),Z6941,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2978,(R (R Z7747 u64 64) u128 128),Z2978,Z2978⟩⟩,⟨⟨(R u14 Z688 14),(R (R Z4783 u8 8) u72 72),(R u14 Z688 14),(R u14 Z688 14)⟩,⟨Z1450,Z6086,Z1450,Z1450⟩,⟨Z2435,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2435,Z2435⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨Z994,(R (R Z4902 u8 8) u72 72),Z994,Z994⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z6446 u64 64) u128 128),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2648,(R (R Z7362 u16 16) u94 94),Z2648,Z2648⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z3990 u8 8) u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1147 u94 94),Z5470,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2044,Z6789,Z2044,Z2044⟩,⟨Z2844,(R (R Z7563 u64 64) u128 128),Z2844,Z2844⟩⟩,⟨⟨Z344,Z4463,Z344,Z344⟩,⟨Z1322,Z5854,Z1322,Z1322⟩,⟨(R u43 Z2247 43),Z6975,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2998,(R Z7792 u94 94),Z2998,Z2998⟩⟩,⟨⟨Z773,(R (R Z4807 u8 8) u72 72),Z773,Z773⟩,⟨(R (R u93 Z1513 93) u94 94),Z6156,(R (R u93 Z1513 93) u94 94),(R (R u93 Z1513 93) u94 94)⟩,⟨(R u113 Z2509 113),Z7238,(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R Z3258 u128 128)⟩,⟨⟨Z1016,Z5219,Z1016,Z1016⟩,⟨(R u43 Z1789 43),(R Z6498 u94 94),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2669,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2669,Z2669⟩,Z3671⟩⟩,⟨⟨⟨Z87,(R (R Z4036 u8 8) u72 72),Z87,Z87⟩,⟨(R u23 Z1164 23),Z5502,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2083,Z6843,Z2083,Z2083⟩,⟨Z2878,Z7633,Z2878,Z2878⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z4676,(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨(R Z1354 u94 94),Z5960,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u45 Z2308 45),Z7018,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z3078 u64 64),(R (R Z7842 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4862 u8 8) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u27 Z1578 27),(R Z6264 u16 16),(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u49 Z2531 49),(R (R Z7286 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3433⟩,⟨⟨Z1033,Z5300,Z1033,Z1033⟩,⟨Z1856,(R Z6586 u94 94),Z1856,Z1856⟩,⟨(R u113 Z2714 113),Z7426,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4235,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1219,Z5641,Z1219,Z1219⟩,⟨(R Z2178 u46 46),Z6913,(R Z2178 u46 46),(R Z2178 u46 46)⟩,⟨Z2946,(R (R Z7672 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R (R u12 (R Z586 u11 11) 12) u16 16),Z4715,(R (R u12 (R Z586 u11 11) 12) u16 16),(R (R u12 (R Z586 u11 11) 12) u16 16)⟩,⟨(R u27 Z1414 27),Z6030,(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u109 Z2325 109),(R Z7109 u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u45 Z3119 45)⟩,⟨⟨Z933,(R (R Z4886 u8 8) u72 72),Z933,Z933⟩,⟨(R Z1646 u16 16),Z6352,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u49 Z2591 49),(R Z7317 u16 16),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3491⟩,⟨⟨Z1098,Z5351,Z1098,Z1098⟩,⟨Z1886,(R (R Z6650 u64 64) u128 128),Z1886,Z1886⟩,⟨Z2771,(R (R Z7452 u64 64) u128 128),Z2771,Z2771⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3878,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1125,Z5436,Z1125,Z1125⟩,⟨(R (R u38 Z1969 38) u46 46),Z6727,(R (R u38 Z1969 38) u46 46),(R (R u38 Z1969 38) u46 46)⟩,⟨Z2821,Z7523,Z2821,Z2821⟩⟩,⟨⟨(R u14 Z255 14),Z4430,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1310,Z5784,Z1310,Z1310⟩,⟨(R u107 Z2233 107),(R Z6950 u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2985,(R Z7771 u94 94),Z2985,Z2985⟩⟩,⟨⟨(R (R (R u14 Z697 14) u16 16) u46 46),(R (R Z4790 u8 8) u72 72),(R (R (R u14 Z697 14) u16 16) u46 46),(R (R (R u14 Z697 14) u16 16) u46 46)⟩,⟨(R (R Z1460 u76 76) u91 91),(R (R Z6100 u64 64) u128 128),(R (R Z1460 u76 76) u91 91),(R (R Z1460 u76 76) u91 91)⟩,⟨Z2476,Z7200,Z2476,Z2476⟩,(R (R Z3206 u94 94) u128 128)⟩,⟨⟨Z998,Z5202,Z998,Z998⟩,⟨Z1731,(R Z6458 u94 94),Z1731,Z1731⟩,⟨Z2653,(R (R (R (R Z7369 u16 16) u64 64) u94 94) u128 128),Z2653,Z2653⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4000 u8 8) u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u23 Z1152 23),Z5478,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2049,Z6795,Z2049,Z2049⟩,⟨Z2853,Z7574,Z2853,Z2853⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z4573,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1326,Z5863,Z1326,Z1326⟩,⟨(R u43 (R u12 Z2251 12) 43),(R (R Z6981 u64 64) u128 128),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨(R u43 (R u27 Z3018 27) 43),(R (R Z7802 u64 64) u128 128),(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩,⟨⟨Z813,(R (R Z4811 u8 8) u72 72),Z813,Z813⟩,⟨(R (R u93 Z1517 93) u94 94),Z6174,(R (R u93 Z1517 93) u94 94),(R (R u93 Z1517 93) u94 94)⟩,⟨(R u113 Z2515 113),Z7253,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3263⟩,⟨⟨Z1020,Z5241,Z1020,Z1020⟩,⟨(R u107 Z1815 107),Z6542,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2673,Z7405,Z2673,Z2673⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4046 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u23 Z1168 23),Z5506,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R (R Z2099 u72 72) u102 102),(R (R Z6862 u64 64) u128 128),(R (R Z2099 u72 72) u102 102),(R (R Z2099 u72 72) u102 102)⟩,⟨(R Z2887 u128 128),Z7646,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z495,Z4692,Z495,Z495⟩,⟨(R Z1358 u94 94),Z5982,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R (R u45 Z2312 45) u46 46),(R (R Z7030 u64 64) u128 128),(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,⟨Z3094,(R (R Z7851 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨Z906,(R (R Z4866 u8 8) u72 72),Z906,Z906⟩,⟨Z1582,(R (R (R Z6289 u16 16) u64 64) u128 128),Z1582,Z1582⟩,⟨(R u113 Z2551 113),(R Z7295 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3439⟩,⟨⟨Z1037,Z5304,Z1037,Z1037⟩,⟨Z1866,(R (R (R Z6597 u64 64) u94 94) u128 128),Z1866,Z1866⟩,⟨(R u113 Z2725 113),Z7432,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3759⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z4246,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1242,Z5645,Z1242,Z1242⟩,⟨Z2203,(R Z6920 u16 16),Z2203,Z2203⟩,⟨Z2958,(R (R Z7684 u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨(R (R u12 (R Z590 u11 11) 12) u16 16),Z4732,(R (R u12 (R Z590 u11 11) 12) u16 16),(R (R u12 (R Z590 u11 11) 12) u16 16)⟩,⟨(R u27 (R u12 Z1419 12) 27),Z6046,(R u27 (R u12 Z1419 12) 27),(R u27 (R u12 Z1419 12) 27)⟩,⟨(R u109 Z2356 109),(R (R Z7151 u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u27 (R u23 Z953 23) 27),(R (R Z4890 u8 8) u72 72),(R u27 (R u23 Z953 23) 27),(R u27 (R u23 Z953 23) 27)⟩,⟨(R (R Z1651 u16 16) u64 64),Z6372,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u113 Z2605 113),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3539⟩,⟨⟨Z1102,Z5378,Z1102,Z1102⟩,⟨(R u45 (R u38 Z1892 38) 45),Z6676,(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,⟨(R Z2781 u102 102),(R (R (R Z7460 u64 64) u94 94) u128 128),(R Z2781 u102 102),(R Z2781 u102 102)⟩,Z3843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3883,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1133,Z5440,Z1133,Z1133⟩,⟨Z2020,(R (R Z6770 u16 16) u94 94),Z2020,Z2020⟩,⟨(R Z2835 u87 87),(R (R Z7530 u64 64) u128 128),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z4448,(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨Z1314,Z5788,Z1314,Z1314⟩,⟨(R u107 Z2238 107),Z6961,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2989,(R Z7782 u94 94),Z2989,Z2989⟩⟩,⟨⟨(R (R Z749 u11 11) u16 16),(R (R Z4795 u8 8) u72 72),(R (R Z749 u11 11) u16 16),(R (R Z749 u11 11) u16 16)⟩,⟨(R (R Z1464 u76 76) u91 91),Z6116,(R (R Z1464 u76 76) u91 91),(R (R Z1464 u76 76) u91 91)⟩,⟨(R Z2484 u128 128),(R (R Z7214 u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,(R (R Z3210 u94 94) u128 128)⟩,⟨⟨Z1002,Z5206,Z1002,Z1002⟩,⟨Z1772,Z6478,Z1772,Z1772⟩,⟨Z2661,(R Z7381 u16 16),Z2661,Z2661⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4024 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u23 Z1156 23),Z5493,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2054,Z6802,Z2054,Z2054⟩,⟨(R Z2864 u64 64),(R Z7599 u94 94),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u1 Z423 1),Z4581,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1337,Z5867,Z1337,Z1337⟩,⟨(R u107 Z2271 107),(R Z7002 u94 94),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u107 Z3037 107),(R (R Z7816 u64 64) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R (R Z4832 u8 8) u72 72),(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨(R u14 Z1533 14),(R Z6198 u94 94),(R u14 Z1533 14),(R u14 Z1533 14)⟩,⟨(R u113 Z2519 113),(R Z7261 u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3328⟩,⟨⟨Z1025,Z5246,Z1025,Z1025⟩,⟨(R u107 Z1828 107),Z6556,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2677,(R (R Z7410 u64 64) u128 128),Z2677,Z2677⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4191,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u23 Z1202 23),Z5613,(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6900 u64 64) u128 128),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2892 u128 128),(R Z7652 u94 94),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4698,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u27 Z1371 27),Z6008,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u109 Z2316 109),(R (R Z7036 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3101 u128 128)⟩,⟨⟨Z922,(R (R Z4871 u8 8) u72 72),Z922,Z922⟩,⟨(R u23 Z1592 23),Z6304,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u113 Z2555 113),(R Z7300 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3456⟩,⟨⟨Z1041,Z5308,Z1041,Z1041⟩,⟨Z1876,Z6620,Z1876,Z1876⟩,⟨(R u38 Z2742 38),Z7439,(R u38 Z2742 38),(R u38 Z2742 38)⟩,Z3763⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),Z4292,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R (R Z1250 u72 72) u87 87),Z5652,(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨(R u43 Z2212 43),(R Z6930 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2964,Z7695,Z2964,Z2964⟩⟩,⟨⟨(R u45 (R u14 Z627 14) 45),(R (R Z4774 u8 8) u72 72),(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨(R u27 (R u12 Z1423 12) 27),Z6062,(R u27 (R u12 Z1423 12) 27),(R u27 (R u12 Z1423 12) 27)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7173 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z985 u87 87),(R (R Z4894 u8 8) u72 72),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1668,Z6392,Z1668,Z1668⟩,⟨(R u113 Z2616 113),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3550⟩,⟨⟨Z1106,Z5402,Z1106,Z1106⟩,⟨(R u109 Z1931 109),Z6692,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2785 u102 102),(R (R Z7488 u64 64) u128 128),(R Z2785 u102 102),(R Z2785 u102 102)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3981 u8 8) u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1142 u94 94),Z5466,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z2032,Z6779,Z2032,Z2032⟩,⟨(R Z2839 u87 87),(R (R Z7545 u64 64) u128 128),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),Z4453,(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨Z1318,Z5838,Z1318,Z1318⟩,⟨(R u43 Z2243 43),(R (R Z6970 u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2994,(R Z7787 u94 94),Z2994,Z2994⟩⟩,⟨⟨Z755,(R (R Z4800 u8 8) u72 72),Z755,Z755⟩,⟨(R u93 Z1506 93),Z6132,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u49 Z2505 49),(R Z7229 u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R Z3234 u64 64)⟩,⟨⟨Z1006,Z5213,Z1006,Z1006⟩,⟨(R Z1780 u102 102),Z6486,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2665,(R Z7388 u16 16),Z2665,Z2665⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4028 u8 8) u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u23 Z1160 23),Z5498,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u38 Z2063 38),Z6824,(R u38 Z2063 38),(R u38 Z2063 38)⟩,⟨Z2870,(R (R Z7617 u64 64) u128 128),Z2870,Z2870⟩⟩,⟨⟨(R u65 Z446 65),Z4596,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1347,Z5871,Z1347,Z1347⟩,⟨(R Z2294 u76 76),(R Z7007 u94 94),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3067,(R (R Z7831 u64 64) u128 128),Z3067,Z3067⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4836 u8 8) u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u14 Z1539 14),(R (R Z6230 u64 64) u128 128),(R u14 Z1539 14),(R u14 Z1539 14)⟩,⟨(R u49 Z2525 49),(R (R Z7271 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3353⟩,⟨⟨Z1029,Z5283,Z1029,Z1029⟩,⟨Z1841,(R (R Z6566 u64 64) u128 128),Z1841,Z1841⟩,⟨(R u49 Z2693 49),Z7419,(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4196,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u23 Z1208 23),Z5619,(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨Z2155,Z6905,Z2155,Z2155⟩,⟨(R u113 Z2930 113),(R Z7658 u94 94),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u107 Z551 107),Z4704,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u27 (R Z1384 u11 11) 27),Z6020,(R u27 (R Z1384 u11 11) 27),(R u27 (R Z1384 u11 11) 27)⟩,⟨(R u109 Z2321 109),(R Z7065 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3105⟩,⟨⟨Z927,(R (R Z4875 u8 8) u72 72),Z927,Z927⟩,⟨(R u93 Z1614 93),Z6320,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨Z2575,(R Z7308 u16 16),Z2575,Z2575⟩,Z3464⟩,⟨⟨(R Z1091 u87 87),Z5324,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1882,Z6634,Z1882,Z1882⟩,⟨(R u38 Z2754 38),Z7447,(R u38 Z2754 38),(R u38 Z2754 38)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4304,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1279 u29 29),Z5772,(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u43 Z2222 43),Z6934,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2971,(R (R Z7732 u64 64) u128 128),Z2971,Z2971⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4779 u8 8) u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u12 Z1430 12),Z6074,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7177 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3165⟩,⟨⟨Z990,(R (R Z4898 u8 8) u72 72),Z990,Z990⟩,⟨(R (R Z1675 u94 94) u128 128),Z6412,(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨Z2633,(R Z7354 u16 16),Z2633,Z2633⟩,Z3560⟩,⟨⟨Z1110,Z5409,Z1110,Z1110⟩,⟨(R u38 Z1955 38),(R (R Z6700 u64 64) u128 128),(R u38 Z1955 38),(R u38 Z1955 38)⟩,⟨(R u23 Z2796 23),Z7502,(R u23 Z2796 23),(R u23 Z2796 23)⟩,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3874,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1115,Z5417,Z1115,Z1115⟩,⟨(R (R u38 Z1965 38) u46 46),(R Z6715 u16 16),(R (R u38 Z1965 38) u46 46),(R (R u38 Z1965 38) u46 46)⟩,⟨Z2815,(R (R Z7511 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R u65 Z237 65),Z4356,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1307,Z5779,Z1307,Z1307⟩,⟨(R u107 Z2229 107),Z6942,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2979,(R (R Z7753 u64 64) u128 128),Z2979,Z2979⟩⟩,⟨⟨(R (R (R u14 Z693 14) u16 16) u46 46),(R (R Z4784 u8 8) u72 72),(R (R (R u14 Z693 14) u16 16) u46 46),(R (R (R u14 Z693 14) u16 16) u46 46)⟩,⟨Z1452,Z6092,Z1452,Z1452⟩,⟨(R (R Z2456 u46 46) u64 64),Z7192,(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,Z3189⟩,⟨⟨Z995,(R (R Z4903 u8 8) u72 72),Z995,Z995⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z6448 u64 64) u128 128),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2650,(R (R Z7363 u16 16) u94 94),Z2650,Z2650⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z3992 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u23 Z1149 23),Z5472,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2046,Z6790,Z2046,Z2046⟩,⟨Z2846,(R (R Z7566 u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z4556,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨Z1323,Z5855,Z1323,Z1323⟩,⟨(R u43 Z2248 43),Z6977,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2999,(R (R (R Z7793 u64 64) u94 94) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z774,(R (R Z4808 u8 8) u72 72),Z774,Z774⟩,⟨(R (R u93 Z1514 93) u94 94),Z6160,(R (R u93 Z1514 93) u94 94),(R (R u93 Z1514 93) u94 94)⟩,⟨(R u113 Z2511 113),Z7240,(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R Z3260 u128 128)⟩,⟨⟨Z1017,Z5220,Z1017,Z1017⟩,⟨(R u43 Z1792 43),Z6518,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2670,Z7399,Z2670,Z2670⟩,Z3672⟩⟩,⟨⟨⟨Z88,(R (R Z4040 u8 8) u72 72),Z88,Z88⟩,⟨(R u23 Z1165 23),Z5503,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2092,Z6844,Z2092,Z2092⟩,⟨Z2879,(R Z7634 u94 94),Z2879,Z2879⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),Z4680,(R u14 (R u12 Z472 12) 14),(R u14 (R u12 Z472 12) 14)⟩,⟨(R Z1355 u94 94),Z5972,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u45 Z2309 45),(R (R Z7021 u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3082,(R (R Z7845 u64 64) u128 128),Z3082,Z3082⟩⟩,⟨⟨Z883,(R (R Z4863 u8 8) u72 72),Z883,Z883⟩,⟨(R u27 Z1579 27),(R Z6266 u16 16),(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u49 Z2532 49),(R (R Z7289 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3434⟩,⟨⟨Z1034,Z5301,Z1034,Z1034⟩,⟨Z1857,(R Z6588 u94 94),Z1857,Z1857⟩,⟨(R u113 Z2718 113),Z7428,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3737⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4236,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1227 u8 8),Z5642,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2197,(R (R Z6916 u64 64) u128 128),Z2197,Z2197⟩,⟨Z2947,(R (R Z7677 u64 64) u128 128),Z2947,Z2947⟩⟩,⟨⟨(R (R u12 (R Z587 u11 11) 12) u16 16),Z4716,(R (R u12 (R Z587 u11 11) 12) u16 16),(R (R u12 (R Z587 u11 11) 12) u16 16)⟩,⟨(R u27 (R u12 Z1416 12) 27),Z6032,(R u27 (R u12 Z1416 12) 27),(R u27 (R u12 Z1416 12) 27)⟩,⟨(R u109 Z2326 109),(R (R Z7127 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u109 Z3134 109)⟩,⟨⟨Z934,(R (R Z4887 u8 8) u72 72),Z934,Z934⟩,⟨(R (R Z1648 u16 16) u64 64),Z6354,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2602 113),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3493⟩,⟨⟨Z1099,Z5373,Z1099,Z1099⟩,⟨Z1887,Z6656,Z1887,Z1887⟩,⟨Z2773,(R Z7456 u94 94),Z2773,Z2773⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3880,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1127,Z5437,Z1127,Z1127⟩,⟨Z2006,(R (R Z6730 u64 64) u128 128),Z2006,Z2006⟩,⟨Z2827,Z7525,Z2827,Z2827⟩⟩,⟨⟨(R u38 (R u14 Z265 14) 38),Z4431,(R u38 (R u14 Z265 14) 38),(R u38 (R u14 Z265 14) 38)⟩,⟨Z1311,Z5785,Z1311,Z1311⟩,⟨(R u107 Z2234 107),Z6954,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2986,(R (R (R Z7775 u64 64) u94 94) u128 128),Z2986,Z2986⟩⟩,⟨⟨Z724,(R (R Z4792 u8 8) u72 72),Z724,Z724⟩,⟨(R Z1461 u91 91),Z6102,(R Z1461 u91 91),(R Z1461 u91 91)⟩,⟨Z2479,(R (R Z7201 u64 64) u128 128),Z2479,Z2479⟩,(R (R Z3207 u94 94) u128 128)⟩,⟨⟨Z999,Z5203,Z999,Z999⟩,⟨(R u38 Z1742 38),(R Z6460 u94 94),(R u38 Z1742 38),(R u38 Z1742 38)⟩,⟨Z2654,(R Z7375 u16 16),Z2654,Z2654⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4010 u8 8) u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u23 Z1153 23),Z5479,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R u38 Z2050 38),Z6796,(R u38 Z2050 38),(R u38 Z2050 38)⟩,⟨Z2856,(R (R Z7577 u64 64) u128 128),Z2856,Z2856⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z4575,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1327,Z5864,Z1327,Z1327⟩,⟨(R u43 (R u12 Z2252 12) 43),(R Z6992 u94 94),(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨(R u107 Z3028 107),(R (R Z7807 u64 64) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R (R (R Z824 u72 72) u76 76) u78 78),(R (R Z4812 u8 8) u72 72),(R (R (R Z824 u72 72) u76 76) u78 78),(R (R (R Z824 u72 72) u76 76) u78 78)⟩,⟨(R u93 Z1518 93),Z6186,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u113 Z2516 113),Z7255,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3317⟩,⟨⟨Z1021,Z5242,Z1021,Z1021⟩,⟨(R u107 Z1818 107),Z6548,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2674,Z7406,Z2674,Z2674⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4048 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u23 Z1169 23),Z5507,(R u23 Z1169 23),(R u23 Z1169 23)⟩,⟨(R Z2100 u72 72),Z6875,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R Z2888 u128 128),Z7647,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z505,Z4693,Z505,Z505⟩,⟨(R Z1359 u94 94),Z5992,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u109 Z2313 109),Z7032,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3098,(R (R Z7852 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨Z908,(R (R Z4867 u8 8) u72 72),Z908,Z908⟩,⟨(R u27 (R u23 Z1589 23) 27),(R (R (R Z6291 u16 16) u64 64) u128 128),(R u27 (R u23 Z1589 23) 27),(R u27 (R u23 Z1589 23) 27)⟩,⟨(R u113 Z2552 113),(R Z7296 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3451⟩,⟨⟨Z1038,Z5305,Z1038,Z1038⟩,⟨Z1869,(R (R (R Z6598 u64 64) u94 94) u128 128),Z1869,Z1869⟩,⟨(R u113 Z2726 113),(R (R Z7433 u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3760⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z4247,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1245,Z5646,Z1245,Z1245⟩,⟨Z2204,(R Z6922 u16 16),Z2204,Z2204⟩,⟨Z2959,(R (R Z7686 u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨Z618,(R (R Z4768 u8 8) u72 72),Z618,Z618⟩,⟨(R u27 Z1420 27),Z6048,(R u27 Z1420 27),(R u27 Z1420 27)⟩,⟨(R u109 Z2358 109),(R (R Z7166 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u27 (R u23 Z954 23) 27),(R (R Z4891 u8 8) u72 72),(R u27 (R u23 Z954 23) 27),(R u27 (R u23 Z954 23) 27)⟩,⟨Z1656,Z6374,Z1656,Z1656⟩,⟨(R u113 Z2612 113),(R (R Z7334 u16 16) u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3546⟩,⟨⟨Z1103,Z5379,Z1103,Z1103⟩,⟨(R u45 (R u38 Z1898 38) 45),Z6680,(R u45 (R u38 Z1898 38) 45),(R u45 (R u38 Z1898 38) 45)⟩,⟨Z2782,(R (R Z7467 u64 64) u128 128),Z2782,Z2782⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3884,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1134,Z5441,Z1134,Z1134⟩,⟨Z2021,(R Z6774 u16 16),Z2021,Z2021⟩,⟨(R Z2836 u87 87),(R Z7534 u94 94),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4449,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1315,Z5797,Z1315,Z1315⟩,⟨(R u107 Z2240 107),(R Z6962 u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2990,(R Z7783 u94 94),Z2990,Z2990⟩⟩,⟨⟨(R Z750 u11 11),(R (R Z4796 u8 8) u72 72),(R Z750 u11 11),(R Z750 u11 11)⟩,⟨(R Z1465 u76 76),Z6120,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R Z2485 u128 128),(R (R Z7226 u64 64) u128 128),(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3211⟩,⟨⟨Z1003,Z5207,Z1003,Z1003⟩,⟨Z1777,Z6480,Z1777,Z1777⟩,⟨Z2662,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2662,Z2662⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4025 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u23 Z1157 23),Z5494,(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2057,Z6803,Z2057,Z2057⟩,⟨(R Z2866 u64 64),(R Z7601 u94 94),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u65 Z434 65),Z4583,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1341,Z5868,Z1341,Z1341⟩,⟨(R u107 Z2273 107),(R Z7003 u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u107 Z3042 107),(R (R Z7817 u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R (R (R Z829 u72 72) u76 76) u78 78),(R (R Z4833 u8 8) u72 72),(R (R (R Z829 u72 72) u76 76) u78 78),(R (R (R Z829 u72 72) u76 76) u78 78)⟩,⟨(R u14 Z1535 14),Z6218,(R u14 Z1535 14),(R u14 Z1535 14)⟩,⟨(R u113 Z2521 113),(R Z7263 u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3339⟩,⟨⟨Z1026,Z5275,Z1026,Z1026⟩,⟨Z1833,Z6560,Z1833,Z1833⟩,⟨Z2678,Z7411,Z2678,Z2678⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4193,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u23 Z1203 23),Z5614,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6901 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u49 Z2902 49),(R Z7653 u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z509 u76 76),Z4700,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u27 (R Z1381 u11 11) 27),Z6012,(R u27 (R Z1381 u11 11) 27),(R u27 (R Z1381 u11 11) 27)⟩,⟨(R u109 Z2317 109),(R (R Z7052 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3102⟩,⟨⟨Z923,(R (R Z4872 u8 8) u72 72),Z923,Z923⟩,⟨(R u93 Z1601 93),Z6306,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u113 Z2556 113),(R Z7301 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3460⟩,⟨⟨Z1042,Z5310,Z1042,Z1042⟩,⟨Z1877,(R (R Z6626 u64 64) u128 128),Z1877,Z1877⟩,⟨(R u38 Z2748 38),Z7442,(R u38 Z2748 38),(R u38 Z2748 38)⟩,Z3764⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),Z4296,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R (R Z1251 u72 72) u87 87),Z5757,(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨(R u43 Z2213 43),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2965,(R (R Z7696 u64 64) u128 128),Z2965,Z2965⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4775 u8 8) u72 72),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u12 Z1425 12),Z6064,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7174 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R Z986 u91 91),(R (R Z4895 u8 8) u72 72),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R Z1672 u94 94),(R (R Z6398 u64 64) u128 128),(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u113 Z2617 113),(R (R Z7344 u16 16) u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3551⟩,⟨⟨Z1107,Z5403,Z1107,Z1107⟩,⟨(R Z1939 u102 102),Z6694,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R Z2786 u102 102),(R Z7492 u94 94),(R Z2786 u102 102),(R Z2786 u102 102)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z3983 u8 8) u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1143 u94 94),Z5467,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2038,Z6781,Z2038,Z2038⟩,⟨Z2840,Z7547,Z2840,Z2840⟩⟩,⟨⟨Z300,Z4455,Z300,Z300⟩,⟨Z1319,Z5843,Z1319,Z1319⟩,⟨(R u43 Z2244 43),Z6972,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2995,(R Z7788 u94 94),Z2995,Z2995⟩⟩,⟨⟨Z756,(R (R Z4803 u8 8) u72 72),Z756,Z756⟩,⟨(R u93 Z1507 93),Z6140,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u113 Z2506 113),Z7230,(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z3235 u64 64)⟩,⟨⟨Z1007,Z5216,Z1007,Z1007⟩,⟨Z1781,Z6488,Z1781,Z1781⟩,⟨Z2666,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2666,Z2666⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4032 u8 8) u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u23 Z1161 23),Z5499,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2066,(R (R Z6828 u64 64) u128 128),Z2066,Z2066⟩,⟨Z2872,Z7619,Z2872,Z2872⟩⟩,⟨⟨Z459,Z4600,Z459,Z459⟩,⟨Z1348,Z5872,Z1348,Z1348⟩,⟨(R u45 Z2303 45),(R (R (R Z7008 u64 64) u94 94) u128 128),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3073 u64 64),(R (R Z7832 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4837 u8 8) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1541 u29 29),(R (R Z6232 u64 64) u128 128),(R Z1541 u29 29),(R Z1541 u29 29)⟩,⟨(R u49 Z2526 49),Z7276,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3357⟩,⟨⟨Z1030,Z5296,Z1030,Z1030⟩,⟨Z1847,(R (R Z6568 u64 64) u128 128),Z1847,Z1847⟩,⟨(R u113 Z2708 113),(R (R Z7422 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4216,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u23 Z1210 23),Z5638,(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨Z2175,Z6907,Z2175,Z2175⟩,⟨(R u113 Z2934 113),(R (R (R Z7659 u64 64) u94 94) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u107 Z556 107),Z4708,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u27 (R Z1385 u11 11) 27),Z6022,(R u27 (R Z1385 u11 11) 27),(R u27 (R Z1385 u11 11) 27)⟩,⟨(R u109 Z2322 109),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u45 Z3108 45)⟩,⟨⟨Z930,(R (R Z4883 u8 8) u72 72),Z930,Z930⟩,⟨(R (R Z1623 u87 87) u91 91),Z6332,(R (R Z1623 u87 87) u91 91),(R (R Z1623 u87 87) u91 91)⟩,⟨(R u49 Z2576 49),(R Z7310 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3465⟩,⟨⟨Z1095,Z5342,Z1095,Z1095⟩,⟨Z1883,Z6638,Z1883,Z1883⟩,⟨Z2762,Z7448,Z2762,Z2762⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4310,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1286 93),Z5775,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u43 (R Z2225 u11 11) 43),Z6936,(R u43 (R Z2225 u11 11) 43),(R u43 (R Z2225 u11 11) 43)⟩,⟨Z2973,(R Z7737 u94 94),Z2973,Z2973⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4780 u8 8) u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1431,Z6078,Z1431,Z1431⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7179 u16 16) u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3176⟩,⟨⟨Z991,(R (R Z4899 u8 8) u72 72),Z991,Z991⟩,⟨(R (R Z1677 u94 94) u128 128),Z6420,(R (R Z1677 u94 94) u128 128),(R (R Z1677 u94 94) u128 128)⟩,⟨Z2645,(R Z7357 u16 16),Z2645,Z2645⟩,Z3561⟩,⟨⟨Z1111,Z5410,Z1111,Z1111⟩,⟨(R u38 Z1956 38),(R (R Z6708 u64 64) u128 128),(R u38 Z1956 38),(R u38 Z1956 38)⟩,⟨(R u23 Z2797 23),(R Z7503 u94 94),(R u23 Z2797 23),(R u23 Z2797 23)⟩,Z3864⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29396 ok29396)
