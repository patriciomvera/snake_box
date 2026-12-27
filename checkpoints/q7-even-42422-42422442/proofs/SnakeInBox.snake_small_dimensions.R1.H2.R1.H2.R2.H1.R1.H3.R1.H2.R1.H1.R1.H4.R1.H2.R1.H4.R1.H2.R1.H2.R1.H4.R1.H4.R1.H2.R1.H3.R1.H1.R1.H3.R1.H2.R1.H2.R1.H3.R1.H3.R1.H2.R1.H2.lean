import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s33719 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506557) (lf 57349) (lf 57349)) (node (lf 1368199) (lf 954857684640038940) (lf 1368199) (lf 1368199)) (node (lf 128107132035209) (lf 122606552743972) (lf 128107132035209) (lf 128107132035209)) (node (lf 2072811) (lf 8560118003799113007142) (lf 2072811) (lf 2072811))) (node (node (lf 13490004101) (lf 878307491057238046) (lf 13490004101) (lf 13490004101)) (node (lf 103915460010125) (lf 9371783745845017919518) (lf 103915460010125) (lf 103915460010125)) (node (lf 123709085573321) (lf 103363220209672) (lf 123709085573321) (lf 123709085573321)) (node (lf 17114783987) (lf 134154378182736) (lf 17114783987) (lf 17114783987))) (node (node (lf 13892706439) (lf 1008916280780783688) (lf 13892706439) (lf 13892706439)) (node (lf 466985) (lf 7822284272944942678060) (lf 466985) (lf 466985)) (node (lf 14564368585) (lf 10738581518) (lf 14564368585) (lf 14564368585)) (lf 3293453)) (node (node (lf 2080612379) (lf 6862963493724590800912) (lf 2080612379) (lf 2080612379)) (node (lf 35738356228145) (lf 9371900858127027437632) (lf 35738356228145) (lf 35738356228145)) (node (lf 106994141370981130044981282) (lf 107762877497392) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3227973))) (node (node (node (lf 1597587) (lf 774708755769425936) (lf 1597587) (lf 1597587)) (node (lf 31338833158153) (lf 1008911876090232860) (lf 31338833158153) (lf 31338833158153)) (node (lf 1679437) (lf 134154579509296) (lf 1679437) (lf 1679437)) (node (lf 1135035764260307116) (lf 103366441500720) (lf 1135035764260307116) (lf 1135035764260307116))) (node (node (lf 13624270987) (lf 900827139132686376) (lf 13624270987) (lf 13624270987)) (node (lf 130854635782310) (lf 9371873817837565493278) (lf 130854635782310) (lf 130854635782310)) (node (lf 8265082710607389065360) (lf 720654015100207116) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 8523833459)) (node (node (lf 10035389090457605750796) (lf 1008919579315667022) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 103916399648923) (lf 9371873825534146887724) (lf 103916399648923) (lf 103916399648923)) (node (lf 1826971) (lf 1098966279941685268) (lf 1826971) (lf 1826971)) (lf 3473693)) (node (node (lf 1279072873654419468) (lf 7527136352371890192400) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1614019) (lf 9371873843126332932172) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 107764757299268) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3457359))) (node (node (node (lf 13221568645) (lf 1134996725959720976) (lf 13221568645) (lf 13221568645)) (node (lf 128105521160329) (lf 1135020364117164060) (lf 128105521160329) (lf 128105521160329)) (node (lf 14832738445) (lf 16376291444) (lf 14832738445) (lf 14832738445)) (node (lf 1958095) (lf 9002839868166017318962) (lf 1958095) (lf 1958095))) (node (node (lf 95117487743115) (lf 1135014320024813612) (lf 95117487743115) (lf 95117487743115)) (node (lf 16308986035) (lf 8264979106917989695528) (lf 16308986035) (lf 16308986035)) (node (lf 8117540287063797563540) (lf 10738565132) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 208915598835804)) (node (node (lf 936836693155233928) (lf 1144052852273938467) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 139101174472891) (lf 9298059835337991585850) (lf 139101174472891) (lf 139101174472891)) (node (lf 6241755165) (lf 97866467393556) (lf 6241755165) (lf 6241755165)) (lf 3309863)) (node (node (lf 106113677910161) (lf 8265096187314162008080) (lf 106113677910161) (lf 106113677910161)) (node (lf 8412670172896167502018) (lf 9372081019704308629600) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369543845) (lf 91270471270436) (lf 15369543845) (lf 15369543845)) (lf 3375457))) (node (node (node (lf 11208351879) (lf 112161125400604) (lf 11208351879) (lf 11208351879)) (node (lf 129205167038635) (lf 6862963501421172195358) (lf 129205167038635) (lf 129205167038635)) (node (lf 8781650092016033906830) (lf 103364831543304) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389566549) (lf 134152767569976) (lf 8389566549) (lf 8389566549))) (node (node (lf 43432789794823) (lf 918839888039215168) (lf 43432789794823) (lf 43432789794823)) (node (lf 1387172460663029780) (lf 9371873823335123632168) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 1827033) (lf 9002839847275296391180) (lf 1827033) (lf 1827033)) (lf 1148555360443547838)) (node (node (lf 2080563219) (lf 6198817656675055681552) (lf 2080563219) (lf 2080563219)) (node (lf 106115691405471) (lf 7600959383852160712768) (lf 106115691405471) (lf 106115691405471)) (node (lf 1826975) (lf 1044925284241702948) (lf 1826975) (lf 1826975)) (lf 3506485)) (node (node (lf 3020234789) (lf 1144001175226662940) (lf 3020234789) (lf 3020234789)) (node (lf 57729259987013) (lf 14161182740) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257865) (lf 7674674287159932289060) (lf 15638257865) (lf 15638257865)) (lf 3482023)))) (node (node (node (node (lf 1106053) (lf 3408255) (lf 1106053) (lf 1106053)) (node (lf 26940786663461) (lf 864793387331960860) (lf 26940786663461) (lf 26940786663461)) (node (lf 8560226109437932765320) (lf 122608164306980) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16980467885) (lf 1098971775351783466) (lf 16980467885) (lf 16980467885))) (node (node (lf 13490266249) (lf 954870333990141982) (lf 13490266249) (lf 13490266249)) (node (lf 846771849111306380) (lf 8265006123018195828766) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 123709085573265) (lf 846777894142672904) (lf 123709085573265) (lf 123709085573265)) (lf 2023655)) (node (node (lf 9346855575561) (lf 1144024267454660680) (lf 9346855575561) (lf 9346855575561)) (node (lf 1515689) (lf 7527172396562072010796) (lf 1515689) (lf 1515689)) (node (lf 1777865) (lf 9529851918) (lf 1777865) (lf 1777865)) (lf 3326223)) (node (node (lf 3959676955) (lf 7600833256674315042832) (lf 3959676955) (lf 3959676955)) (node (lf 1441187619047669808) (lf 7822338331533634011208) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1876163) (lf 134151156957232) (lf 1876163) (lf 1876163)) (lf 3424585))) (node (node (node (lf 1409359877) (lf 878304191582781456) (lf 1409359877) (lf 1409359877)) (node (lf 57728186064937) (lf 927851479636181020) (lf 57728186064937) (lf 57728186064937)) (node (lf 100344237589254090412032012) (lf 1099000916571226162) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1648386740300103782) (lf 12348489776) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 42332338626571) (lf 1008913530189774888) (lf 42332338626571) (lf 42332338626571)) (node (lf 35737416605737) (lf 9298167906335885885470) (lf 35737416605737) (lf 35737416605737)) (node (lf 1745107) (lf 6051198665889813790732) (lf 1745107) (lf 1745107)) (lf 16980599027)) (node (node (lf 88520417992845) (lf 1008922871206674499) (lf 88520417992845) (lf 88520417992845)) (node (lf 105015911276715) (lf 9298167914032467279916) (lf 105015911276715) (lf 105015911276715)) (node (lf 1663131) (lf 846766899831537684) (lf 1663131) (lf 1663131)) (lf 3408159)) (node (node (lf 10551960982613777399822) (lf 9298023783451228373008) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 46734412161093) (lf 9298167931624653324364) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564549) (lf 1540256) (lf 7852564549) (lf 7852564549)) (lf 3391829))) (node (node (node (lf 11074183301) (lf 89620801110044) (lf 11074183301) (lf 11074183301)) (node (lf 8560118005452542083208) (lf 1144030862041055260) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 61028197556295) (lf 630578717843881992) (lf 61028197556295) (lf 61028197556295)) (node (lf 1958097) (lf 12617924658) (lf 1958097) (lf 1958097))) (node (node (lf 112711552868493) (lf 878307492936286266) (lf 112711552868493) (lf 112711552868493)) (node (lf 3825623077) (lf 7527136365566029725736) (lf 3825623077) (lf 3825623077)) (node (lf 729159) (lf 8781388846397831544844) (lf 729159) (lf 729159)) (lf 16980549853)) (node (node (lf 10403094675) (lf 711647907975233552) (lf 10403094675) (lf 10403094675)) (node (lf 138551351550138) (lf 9298077849736501100602) (lf 138551351550138) (lf 138551351550138)) (node (lf 16980386013) (lf 101165002326036) (lf 16980386013) (lf 16980386013)) (lf 3195179)) (node (node (lf 15100813457) (lf 9371954874934276915216) (lf 15100813457) (lf 15100813457)) (node (lf 8412670172895966150788) (lf 87970326142988) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040927463) (lf 828752495148138532) (lf 16040927463) (lf 16040927463)) (lf 3490145))) (node (node (node (lf 40134926016521) (lf 116561319460892) (lf 40134926016521) (lf 40134926016521)) (node (lf 1417261) (lf 7600833264370896437278) (lf 1417261) (lf 1417261)) (node (lf 44535523155985) (lf 10738532360) (lf 44535523155985) (lf 44535523155985)) (node (lf 8389566549) (lf 1044942878306795588) (lf 8389566549) (lf 8389566549))) (node (node (lf 87420906365067) (lf 954868685058244672) (lf 87420906365067) (lf 87420906365067)) (node (lf 16577405107) (lf 9298167911833444024360) (lf 16577405107) (lf 16577405107)) (node (lf 2023635) (lf 1098981672567603212) (lf 2023635) (lf 2023635)) (lf 3162371)) (node (node (lf 14563942549) (lf 7379409277394614468624) (lf 14563942549) (lf 14563942549)) (node (lf 12953575583) (lf 9371846814931498893376) (lf 12953575583) (lf 12953575583)) (node (lf 1585320401457348688) (lf 91270202916902) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3522875)) (node (node (lf 774711505958748292) (lf 900812289282998300) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 57729796874249) (lf 14966587440) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638012073) (lf 855787294299766820) (lf 15638012073) (lf 15638012073)) (lf 3424633)))) (node (node (node (node (lf 1597573) (lf 3539327) (lf 1597573) (lf 1597573)) (node (lf 31339370061863) (lf 954865381221548060) (lf 31339370061863) (lf 31339370061863)) (node (lf 1663051) (lf 14966620196) (lf 1663051) (lf 1663051)) (node (lf 1876141) (lf 101166478721066) (lf 1876141) (lf 1876141))) (node (node (lf 2885787659) (lf 1135014319085289502) (lf 2885787659) (lf 2885787659)) (node (lf 12819193999) (lf 8265042151815214858270) (lf 12819193999) (lf 12819193999)) (node (lf 114912724066449) (lf 1044938476770623496) (lf 114912724066449) (lf 114912724066449)) (lf 1693418338862825528)) (node (node (lf 44531361898505) (lf 954875284275494988) (lf 44531361898505) (lf 44531361898505)) (node (lf 11585104751532957909018) (lf 9371846803936382615596) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1007691) (lf 7674728318260832927758) (lf 1007691) (lf 1007691)) (lf 3457297)) (node (node (lf 12550627475) (lf 9371720687753653223440) (lf 12550627475) (lf 12550627475)) (node (lf 106115557171361) (lf 9371873840927309676616) (lf 106115557171361) (lf 106115557171361)) (node (lf 1892547) (lf 1098976176351641650) (lf 1892547) (lf 1892547)) (lf 3375437))) (node (node (node (lf 2483134469) (lf 918823943845543952) (lf 2483134469) (lf 2483134469)) (node (lf 101716168335525) (lf 1144024264971190300) (lf 101716168335525) (lf 101716168335525)) (node (lf 13758980293) (lf 14966784056) (lf 13758980293) (lf 13758980293)) (node (lf 17114718443) (lf 1540144) (lf 17114718443) (lf 17114718443))) (node (node (lf 42334217707533) (lf 878304193461829676) (lf 42334217707533) (lf 42334217707533)) (node (lf 11215908654132547092496) (lf 7084324435803647606824) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1744981) (lf 738678309214519308) (lf 1744981) (lf 1744981)) (lf 17114816747)) (node (node (lf 114909770817679) (lf 1135023667417153620) (lf 114909770817679) (lf 114909770817679)) (node (lf 138001260109995) (lf 7527136375461634375738) (lf 138001260109995) (lf 138001260109995)) (node (lf 6510321749) (lf 90169885884436) (lf 6510321749) (lf 6510321749)) (lf 3178789)) (node (node (lf 105014166282383) (lf 9298059812248247402512) (lf 105014166282383) (lf 105014166282383)) (node (lf 97926681115941660810297348) (lf 9298113889528636407886) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443580645) (lf 13154648132) (lf 16443580645) (lf 16443580645)) (lf 3539285))) (node (node (node (lf 1006706695) (lf 94568939094044) (lf 1006706695) (lf 1006706695)) (node (lf 10994520700901422022666) (lf 6346436652957855711262) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 100949364644900102929432590) (lf 720654014831771656) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577896691) (lf 134152364916786) (lf 16577896691) (lf 16577896691))) (node (node (lf 918828891648401546) (lf 954865386523361338) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 7852154917) (lf 9298023796645367906344) (lf 7852154917) (lf 7852154917)) (node (lf 974931) (lf 93467883945996) (lf 974931) (lf 974931)) (lf 1139548161054572732)) (node (node (lf 1220629) (lf 864770297587531792) (lf 1220629) (lf 1220629)) (node (lf 1564735) (lf 9371873833230728282170) (lf 1564735) (lf 1564735)) (node (lf 1135030266232471756) (lf 114359142055956) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3391789)) (node (node (lf 303139) (lf 837756396002066460) (lf 303139) (lf 303139)) (node (lf 13893181639) (lf 122608164110348) (lf 13893181639) (lf 13893181639)) (node (lf 16577847527) (lf 1044925280483147812) (lf 16577847527) (lf 16577847527)) (lf 3309923))) (node (node (node (lf 9740205152083120300036) (lf 138551552344092) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 26941055082509) (lf 9371720695450234617886) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750395977) (lf 846766899026231304) (lf 53331750395977) (lf 53331750395977)) (node (lf 138554908754148) (lf 13960183888) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 9731956871) (lf 1008911876090257472) (lf 9731956871) (lf 9731956871)) (node (lf 104465954128038) (lf 7379535393577343860780) (lf 104465954128038) (lf 104465954128038)) (node (lf 1777753) (lf 107761535320076) (lf 1777753) (lf 1777753)) (lf 3178761)) (node (node (lf 14564139169) (lf 9297870661063897497616) (lf 14564139169) (lf 14564139169)) (node (lf 17114325179) (lf 9298077853035035983936) (lf 17114325179) (lf 17114325179)) (node (lf 1013431976714764496) (lf 103365502828586) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3375425)) (node (node (lf 1026915284114751620) (lf 1008898681950502940) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99135754527527676485877768) (lf 14966816928) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1958123) (lf 104464611000356) (lf 1958123) (lf 1958123)) (lf 3539321)))) (node (node (node (node (lf 1204363) (lf 107212047613968) (lf 1204363) (lf 1204363)) (node (lf 57727112241161) (lf 900825483422728220) (lf 57727112241161) (lf 57727112241161)) (node (lf 13758980235) (lf 14161362986) (lf 13758980235) (lf 13758980235)) (node (lf 16980418765) (lf 7674728333653995716650) (lf 16980418765) (lf 16980418765))) (node (node (lf 11476770955) (lf 837761900606865448) (lf 11476770955) (lf 11476770955)) (node (lf 16040583335) (lf 9298077834343338311710) (lf 16040583335) (lf 16040583335)) (node (lf 15101206729) (lf 107761266884616) (lf 15101206729) (lf 15101206729)) (lf 1693417238545760312)) (node (node (lf 44533509398541) (lf 1144026468625399884) (lf 44533509398541) (lf 44533509398541)) (node (lf 105016045559979) (lf 9371864818334892130348) (lf 105016045559979) (lf 105016045559979)) (node (lf 1827037) (lf 765699907515662356) (lf 1827037) (lf 1827037)) (lf 3195157)) (node (node (lf 10478164980977407000588) (lf 8264979093723850162192) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115624272032) (lf 9298167929425630068808) (lf 106115624272032) (lf 106115624272032)) (node (lf 1925283) (lf 936849888300892216) (lf 1925283) (lf 1925283)) (lf 3539277))) (node (node (node (lf 4630814725) (lf 954842291477438480) (lf 4630814725) (lf 4630814725)) (node (lf 128104447402121) (lf 1135019264605519900) (lf 128104447402121) (lf 128104447402121)) (node (lf 14832771277) (lf 1540191) (lf 14832771277) (lf 14832771277)) (node (lf 16040911055) (lf 15570108464) (lf 16040911055) (lf 16040911055))) (node (node (lf 81000834017446539126980612) (lf 918841537910636588) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1369129474381381648) (lf 9297933724652820332584) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 102762974726248130400632852) (lf 103364831576076) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2072701)) (node (node (lf 114909770817673) (lf 1135030259721961539) (lf 114909770817673) (lf 114909770817673)) (node (lf 9224227824150619963546) (lf 9298023806540972556346) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6241820749) (lf 6789203541226405904404) (lf 6241820749) (lf 6241820749)) (lf 3326245)) (node (node (lf 999903581552459918) (lf 9298077826646756917264) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 125908377215173) (lf 9372081009808703979598) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876165) (lf 16375873652) (lf 1876165) (lf 1876165)) (lf 3391835))) (node (node (node (lf 2617434119) (lf 105564055535644) (lf 2617434119) (lf 2617434119)) (node (lf 12550774955) (lf 7822176178857304195102) (lf 12550774955) (lf 12550774955)) (node (lf 8781650092566125297862) (lf 81372987424776) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9224480056519836713138) (lf 12617973816) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 43431850270731) (lf 1135014320964337722) (lf 43431850270731) (lf 43431850270731)) (node (lf 7852204053) (lf 8265060171711282511912) (lf 7852204053) (lf 7852204053)) (node (lf 581655) (lf 9395634188) (lf 581655) (lf 581655)) (lf 14093884496544902398014)) (node (node (lf 10182981046450943836164) (lf 954842291477118992) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 69823216705567) (lf 9298167921729048674362) (lf 69823216705567) (lf 69823216705567)) (node (lf 778271) (lf 90170691289124) (lf 778271) (lf 778271)) (lf 3244337)) (node (node (lf 1368227) (lf 927828389891653660) (lf 1368227) (lf 1368227)) (node (lf 13893165191) (lf 9395920908) (lf 13893165191) (lf 13893165191)) (node (lf 9076870068535266164902) (lf 7674647265562168016932) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3309929))) (node (node (node (lf 13490004103) (lf 878294296917508126) (lf 13490004103) (lf 13490004103)) (node (lf 95119232770189) (lf 7600896314765679738910) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396576851988690042896) (lf 747672308155727880) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 138554908639444) (lf 114361960628286) (lf 138554908639444) (lf 138554908639444))) (node (node (lf 13892722831) (lf 1144019869408149568) (lf 13892722831) (lf 13892722831)) (node (lf 135252682358950) (lf 9371783753541599313964) (lf 135252682358950) (lf 135252682358950)) (node (lf 6510288969) (lf 127552744914956) (lf 6510288969) (lf 6510288969)) (lf 3326217)) (node (node (lf 118759605141652) (lf 7822176171160722800656) (lf 118759605141652) (lf 118759605141652)) (node (lf 2089151) (lf 9298086860234290741312) (lf 2089151) (lf 2089151)) (node (lf 1013431976446263456) (lf 97867272699952) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3506497)) (node (node (lf 1384615) (lf 864785690750451740) (lf 1384615) (lf 1384615)) (node (lf 128107132035269) (lf 1310803) (lf 128107132035269) (lf 128107132035269)) (node (lf 16846282987) (lf 134151425392676) (lf 16846282987) (lf 16846282987)) (lf 3391869))))) (node (node (node (node (node (lf 90117) (lf 3539325) (lf 90117) (lf 90117)) (node (lf 1892519) (lf 1008900880973791260) (lf 1892519) (lf 1892519)) (node (lf 128107668906121) (lf 950357388916310052) (lf 128107668906121) (lf 128107668906121)) (node (lf 1925325) (lf 101166210285606) (lf 1925325) (lf 1925325))) (node (node (lf 11342585993) (lf 900827138461597726) (lf 11342585993) (lf 11342585993)) (node (lf 12684992677) (lf 7379562407478526738462) (lf 12684992677) (lf 12684992677)) (node (lf 14027448521) (lf 1044909887320358920) (lf 14027448521) (lf 14027448521)) (lf 2023667)) (node (node (lf 13892837519) (lf 1135017065582231587) (lf 13892837519) (lf 13892837519)) (node (lf 4362543145) (lf 8265006130714777223212) (lf 4362543145) (lf 4362543145)) (node (lf 1777877) (lf 90169483231246) (lf 1777877) (lf 1777877)) (lf 3162383)) (node (node (lf 1946378259) (lf 7084324422609508073488) (lf 1946378259) (lf 1946378259)) (node (lf 1441187619047669808) (lf 9298167925027583557696) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1892581) (lf 114359947362352) (lf 1892581) (lf 1892581)) (lf 3342661))) (node (node (node (lf 7158066364012550996100) (lf 774698305241579536) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57728185999397) (lf 1135012667535654940) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535388872717) (lf 1728560) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 936849882931986480) (lf 1957999) (lf 1957999))) (node (node (lf 11476885643) (lf 918841537642201128) (lf 11476885643) (lf 11476885643)) (node (lf 130853293572238) (lf 8265096195010743402526) (lf 130853293572238) (lf 130853293572238)) (node (lf 696403) (lf 639588116121894924) (lf 696403) (lf 696403)) (lf 8523833451)) (node (node (lf 10035389090457605750792) (lf 1135020368882270286) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 138001394393267) (lf 8265096202707324796972) (lf 138001394393267) (lf 138001394393267)) (node (lf 2056403) (lf 10738630676) (lf 2056403) (lf 2056403)) (lf 3490077)) (node (node (lf 1302559) (lf 7600923328666862616592) (lf 1302559) (lf 1302559)) (node (lf 1630403) (lf 8265096220299510841420) (lf 1630403) (lf 1630403)) (node (lf 7852597349) (lf 114361827065936) (lf 7852597349) (lf 7852597349)) (lf 3539279))) (node (node (node (lf 10000375941) (lf 1135014318145765392) (lf 10000375941) (lf 10000375941)) (node (lf 828755251310133384) (lf 1144027563506122780) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8117504253868195217548) (lf 16376389748) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114718443) (lf 101167015591986) (lf 17114718443) (lf 17114718443))) (node (node (lf 112709673787531) (lf 1144008874291871788) (lf 112709673787531) (lf 112709673787531)) (node (lf 16308920467) (lf 9297996775047603634216) (lf 16308920467) (lf 16308920467)) (node (lf 9003002018649834406036) (lf 846766899294666764) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16980599029)) (node (node (lf 936836693155217544) (lf 1144052854756982908) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 139100906021037) (lf 9371846811632964010042) (lf 139100906021037) (lf 139100906021037)) (node (lf 8389369885) (lf 846777894947979284) (lf 8389369885) (lf 8389369885)) (lf 3326247)) (node (node (lf 123705863954577) (lf 9298113855443775946768) (lf 123705863954577) (lf 123705863954577)) (node (lf 7822338331541218279556) (lf 1004392885984198664) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7449944167) (lf 846770199440212004) (lf 7449944167) (lf 7449944167)) (lf 3408225))) (node (node (node (lf 13355835527) (lf 112163272884252) (lf 13355835527) (lf 13355835527)) (node (lf 12550758539) (lf 7084324430306089467934) (lf 12550758539) (lf 12550758539)) (node (lf 1712209) (lf 855771899257929736) (lf 1712209) (lf 1712209)) (node (lf 1024117) (lf 1098982775300456510) (lf 1024117) (lf 1024117))) (node (node (lf 9961376916589078724614) (lf 918841539252813888) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1387172460662915092) (lf 8265096200508301541416) (lf 1387172460662915092) (lf 1387172460662915092)) (node (lf 1777863) (lf 101164465455116) (lf 1777863) (lf 1777863)) (lf 1148555359906676926)) (node (node (lf 2080563207) (lf 6346391609265000529936) (lf 2080563207) (lf 2080563207)) (node (lf 1581247) (lf 7822320312737077985344) (lf 1581247) (lf 1581247)) (node (lf 1843297) (lf 1071946882005975076) (lf 1843297) (lf 1843297)) (lf 3359035)) (node (node (lf 88255274378863047984037892) (lf 774711497837576220) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729796874309) (lf 14966489108) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257833) (lf 8560118002699601379364) (lf 15638257833) (lf 15638257833)) (lf 3252619)))) (node (node (node (node (lf 1138821) (lf 3441023) (lf 1138821) (lf 1138821)) (node (lf 31338833174565) (lf 900822184887795740) (lf 31338833174565) (lf 31338833174565)) (node (lf 8560262138234951729288) (lf 1098994318561935396) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15772262573) (lf 11408900138) (lf 15772262573) (lf 15772262573))) (node (node (lf 7379454313395251101828) (lf 1008895937332641822) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12819194023) (lf 9298023791147809767454) (lf 12819194023) (lf 12819194023)) (node (lf 14027448465) (lf 101164197019656) (lf 14027448465) (lf 14027448465)) (lf 7986913385)) (node (node (lf 26939175854093) (lf 1144024269602144328) (lf 26939175854093) (lf 26939175854093)) (node (lf 12953526441) (lf 7822320301741961707564) (lf 12953526441) (lf 12953526441)) (node (lf 761931) (lf 101164599672846) (lf 761931) (lf 761931)) (lf 3375377)) (node (node (lf 10671579283) (lf 7822194185559232315408) (lf 10671579283) (lf 10671579283)) (node (lf 175926222979120) (lf 9298077857433082495048) (lf 175926222979120) (lf 175926222979120)) (node (lf 1876131) (lf 1310768) (lf 1876131) (lf 1876131)) (lf 3457353))) (node (node (node (lf 2483101701) (lf 864780748316999696) (lf 2483101701) (lf 2483101701)) (node (lf 57727649128457) (lf 954873077803057180) (lf 57727649128457) (lf 57727649128457)) (node (lf 12249052440094493458444) (lf 14966734898) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1648378493627318350) (lf 107764756545584) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 42333143932939) (lf 1134999476013858856) (lf 42333143932939) (lf 42333143932939)) (node (lf 26941055115281) (lf 9371954882630858309662) (lf 26941055115281) (lf 26941055115281)) (node (lf 1728707) (lf 846758103201513484) (lf 1728707) (lf 1728707)) (lf 16980599019)) (node (node (lf 114908697059469) (lf 1008922877850550356) (lf 114908697059469) (lf 114908697059469)) (node (lf 105015911211163) (lf 9371954890327439704108) (lf 105015911211163) (lf 105015911211163)) (node (lf 2056347) (lf 7231862348601457147924) (lf 2056347) (lf 2056347)) (lf 3473695)) (node (node (lf 10551960982613777367054) (lf 9371810759746200797200) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 55530505183301) (lf 9371954907919625748556) (lf 55530505183301) (lf 55530505183301)) (node (lf 7852564517) (lf 1098982773421408318) (lf 7852564517) (lf 7852564517)) (lf 3424597))) (node (node (node (lf 13221666949) (lf 107212987154460) (lf 13221666949) (lf 13221666949)) (node (lf 1044936279962468488) (lf 1135030259721961500) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 100949364644900102929465414) (lf 846753704886501384) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040927441) (lf 114361155321906) (lf 16040927441) (lf 16040927441))) (node (node (lf 774698310208405636) (lf 900827140340645946) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3825623061) (lf 7600923341861002149928) (lf 3825623061) (lf 3825623061)) (node (lf 974937) (lf 90169349013516) (lf 974937) (lf 974937)) (lf 16980549821)) (node (node (lf 12013707411) (lf 756683904920027152) (lf 12013707411) (lf 12013707411)) (node (lf 1135012671898730668) (lf 9371864826031473524794) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 14832804045) (lf 855787293226024980) (lf 14832804045) (lf 14832804045)) (lf 3244331)) (node (node (lf 15101075617) (lf 9372080975723843518480) (lf 15101075617) (lf 15101075617)) (node (lf 1630279) (lf 122606285062156) (lf 1630279) (lf 1630279)) (node (lf 16577798375) (lf 103365099257892) (lf 16577798375) (lf 16577798375)) (lf 3514795))) (node (node (node (lf 79791760605864921497911300) (lf 123156241842204) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26941055131685) (lf 7822194193255813709854) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750412361) (lf 6125057697579801018376) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104664576213) (lf 1098986073835339844) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 9731956875) (lf 954870336271843392) (lf 9731956875) (lf 9731956875)) (node (lf 12819308711) (lf 9371954888128416448552) (lf 12819308711) (lf 12819308711)) (node (lf 1827015) (lf 12617613324) (lf 1827015) (lf 1827015)) (lf 3227907)) (node (node (lf 12416360585) (lf 7526983229984559317008) (lf 12416360585) (lf 12416360585)) (node (lf 17114341567) (lf 7600977398250670227520) (lf 17114341567) (lf 17114341567)) (node (lf 1585320401457315920) (lf 103365234393126) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3211583)) (node (node (lf 1026915284316102818) (lf 918826688060915740) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 99135754527527676485877828) (lf 122607493185586) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1049465172316979368) (lf 1044938478649671716) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3449251)))) (node (node (node (node (lf 1138823) (lf 107215269134371) (lf 1138823) (lf 1138823)) (node (lf 26940786663433) (lf 1008908577555300380) (lf 26940786663433) (lf 26940786663433)) (node (lf 5302231115) (lf 122606686961702) (lf 5302231115) (lf 5302231115)) (node (lf 2072781) (lf 1098981674580869162) (lf 2072781) (lf 2072781))) (node (node (lf 2885804043) (lf 1144021518340046878) (lf 2885804043) (lf 2885804043)) (node (lf 16040583339) (lf 9298059819944828796958) (lf 16040583339) (lf 16040583339)) (node (lf 15101206733) (lf 1098981672299167752) (lf 15101206733) (lf 15101206733)) (lf 1693418338862694456)) (node (node (lf 44533509398543) (lf 1008918479804039244) (lf 44533509398543) (lf 44533509398543)) (node (lf 11585104751532957843482) (lf 7822338316140471222316) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 614427) (lf 114358739402766) (lf 614427) (lf 614427)) (lf 3490065)) (node (node (lf 12550627467) (lf 7084387473004291375120) (lf 12550627467) (lf 12550627467)) (node (lf 869299194305118368) (lf 8265096218100487585864) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1892515) (lf 11946688562) (lf 1892515) (lf 1892515)) (lf 3391821))) (node (node (node (lf 4630618117) (lf 918841536031588368) (lf 4630618117) (lf 4630618117)) (node (lf 92919941079177) (lf 927853678659469340) (lf 92919941079177) (lf 92919941079177)) (node (lf 13758980237) (lf 122608298721342) (lf 13758980237) (lf 13758980237)) (node (lf 16040943823) (lf 12751192112) (lf 16040943823) (lf 16040943823))) (node (node (lf 42334217805837) (lf 864785697394393132) (lf 42334217805837) (lf 42334217805837)) (node (lf 1369129474381414440) (lf 7600833269868454576168) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 64327135043605) (lf 765699906978791436) (lf 64327135043605) (lf 64327135043605)) (lf 17114816699)) (node (node (lf 88520417976457) (lf 1144030866671910996) (lf 88520417976457) (lf 88520417976457)) (node (lf 7010609527555859234970) (lf 7600923351756606799930) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 6510321741) (lf 93468420816916) (lf 6510321741) (lf 6510321741)) (lf 3195173)) (node (node (lf 999887088878043278) (lf 9371846788543219826704) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 117111747322053) (lf 9371900865823608832078) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241477) (lf 13959954512) (lf 15638241477) (lf 15638241477)) (lf 3359063))) (node (node (node (lf 2617319431) (lf 107213926793244) (lf 2617319431) (lf 2617319431)) (node (lf 10994736881380184383522) (lf 6862945487022662680606) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 100949364644899552838074382) (lf 639585917098639368) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16846332147) (lf 855787295641944120) (lf 16846332147) (lf 16846332147))) (node (node (lf 918828891447050372) (lf 954870335869190202) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7852154901) (lf 9371810772940340330536) (lf 7852154901) (lf 7852154901)) (node (lf 679959) (lf 103363488645132) (lf 679959) (lf 679959)) (lf 2089087)) (node (node (lf 1946329107) (lf 900799095143366672) (lf 1946329107) (lf 1946329107)) (node (lf 35738356244511) (lf 8265096210403906191418) (lf 35738356244511) (lf 35738356244511)) (node (lf 794719) (lf 127553281785876) (lf 794719) (lf 794719)) (lf 3457325)) (node (node (lf 319523) (lf 864777994168942620) (lf 319523) (lf 319523)) (node (lf 15503794375) (lf 882782498349154316) (lf 15503794375) (lf 15503794375)) (node (lf 16040911047) (lf 11006246948) (lf 16040911047) (lf 16040911047)) (lf 3178857))) (node (node (node (lf 9731907719) (lf 139648916504604) (lf 9731907719) (lf 9731907719)) (node (lf 11068262641749675245580) (lf 7084387480700872769566) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 44535388905489) (lf 7231862342004387381256) (lf 44535388905489) (lf 44535388905489)) (node (lf 138554908754132) (lf 15570796648) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 113809185431687) (lf 1008913531800387648) (lf 113809185431687) (lf 113809185431687)) (node (lf 135252682408114) (lf 7822257251347178405932) (lf 135252682408114) (lf 135252682408114)) (node (lf 6510288981) (lf 8560226075896518934540) (lf 6510288981) (lf 6510288981)) (lf 3211529)) (node (node (lf 14564139145) (lf 9371657637358869921808) (lf 14564139145) (lf 14564139145)) (node (lf 12819325087) (lf 9371864829330008408128) (lf 12819325087) (lf 12819325087)) (node (lf 8302034753247350751392) (lf 882798996190953514) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3408193)) (node (node (lf 1324080283297005574) (lf 1134999473395925020) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 128106595147973) (lf 104464342736958) (lf 128106595147973) (lf 128106595147973)) (node (lf 2056427) (lf 107763145932836) (lf 2056427) (lf 2056427)) (lf 3187075)))) (node (node (node (node (lf 1335435) (lf 878288798419763216) (lf 1335435) (lf 1335435)) (node (lf 31339370061861) (lf 918839882200645660) (lf 31339370061861) (lf 31339370061861)) (node (lf 15772278987) (lf 14966669354) (lf 15772278987) (lf 15772278987)) (node (lf 16980418733) (lf 134151828045866) (lf 16980418733) (lf 16980418733))) (node (node (lf 13624254603) (lf 878304193193394216) (lf 13624254603) (lf 13624254603)) (node (lf 16040386703) (lf 9371864810638310735902) (lf 16040386703) (lf 16040386703)) (node (lf 123709085524113) (lf 114358336749576) (lf 123709085524113) (lf 123709085524113)) (lf 2056315)) (node (node (lf 44533509398537) (lf 954876376337989667) (lf 44533509398537) (lf 44533509398537)) (node (lf 105016045559963) (lf 7822347323339725979692) (lf 105016045559963) (lf 105016045559963)) (node (lf 1810635) (lf 87970862727188) (lf 1810635) (lf 1810635)) (lf 3375389)) (node (node (lf 1279072873654468628) (lf 9297996761853464100880) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 106115490054304) (lf 9371954905720602493000) (lf 106115490054304) (lf 106115490054304)) (node (lf 1990851) (lf 1098979474886524984) (lf 1990851) (lf 1990851)) (lf 3359055))) (node (node (node (lf 9463472261) (lf 954870333050617872) (lf 9463472261) (lf 9463472261)) (node (lf 101716168319113) (lf 1144026463994478620) (lf 101716168319113) (lf 101716168319113)) (node (lf 14027432077) (lf 1827004) (lf 14027432077) (lf 14027432077)) (node (lf 1958119) (lf 16375513136) (lf 1958119) (lf 1958119))) (node (node (lf 81000834017453136398098442) (lf 954870334929666092) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11215908654132547092496) (lf 9371720700947792756776) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 134704738771093) (lf 882793497290637324) (lf 134704738771093) (lf 134704738771093)) (lf 208915598884980)) (node (node (lf 720655664502898824) (lf 1135030264486920288) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 9224218816401005428890) (lf 9371810782835944980538) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8389369941) (lf 846774596413046804) (lf 8389369941) (lf 8389369941)) (lf 3162407)) (node (node (lf 10805829777) (lf 9371864802941729341456) (lf 10805829777) (lf 10805829777)) (node (lf 117111478853765) (lf 9298167936022699835476) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876133) (lf 747687701318516772) (lf 1876133) (lf 1876133)) (lf 3490139))) (node (node (node (lf 9597689991) (lf 107215269134364) (lf 9597689991) (lf 9597689991)) (node (lf 11611234443) (lf 8264898036627138740254) (lf 11611234443) (lf 11611234443)) (node (lf 8191291231262545068174) (lf 738678308946083848) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2007157) (lf 104465953177656) (lf 2007157) (lf 2007157))) (node (node (lf 43431850270727) (lf 1144021520219095098) (lf 43431850270727) (lf 43431850270727)) (node (lf 7852040213) (lf 9298077839840896450600) (lf 7852040213) (lf 7852040213)) (node (lf 974871) (lf 846774595876175884) (lf 974871) (lf 974871)) (lf 14093884496544365527102)) (node (node (lf 14295408787) (lf 1008885487810871312) (lf 14295408787) (lf 14295408787)) (node (lf 1432179870104240158) (lf 9371954898024021098554) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 1843423) (lf 801730904363253796) (lf 1843423) (lf 1843423)) (lf 3309873)) (node (node (lf 1400995) (lf 954849988058529820) (lf 1400995) (lf 1400995)) (node (lf 15503777927) (lf 14161117196) (lf 15503777927) (lf 15503777927)) (node (lf 1908841) (lf 9002812838871671652388) (lf 1908841) (lf 1908841)) (lf 3342697))) (node (node (node (lf 9731907717) (lf 837759151492251678) (lf 9731907717) (lf 9731907717)) (node (lf 11611234469) (lf 7822257243650597011486) (lf 11611234469) (lf 11611234469)) (node (lf 123709085573325) (lf 8560036922513145774088) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023543) (lf 114362363281476) (lf 2023543) (lf 2023543))) (node (node (lf 10671480971) (lf 1144021520621748288) (lf 10671480971) (lf 10671480971)) (node (lf 1515577) (lf 7379562415175108132908) (lf 1515577) (lf 1515577)) (node (lf 794713) (lf 134149814779916) (lf 794713) (lf 794713)) (lf 3178765)) (node (node (lf 118759605043336) (lf 8264898028930557345808) (lf 118759605043336) (lf 118759605043336)) (node (lf 17114325151) (lf 9371873836529263165504) (lf 17114325151) (lf 17114325151)) (node (lf 843877) (lf 101165807632432) (lf 843877) (lf 843877)) (lf 3522881)) (node (node (lf 15503532199) (lf 900814488306286620) (lf 15503532199) (lf 15503532199)) (node (lf 114912455598217) (lf 1728672) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040943819) (lf 828753594659766310) (lf 16040943819) (lf 16040943819)) (lf 3416479))))) (node (node (node (node (node (lf 90119) (lf 3359103) (lf 90119) (lf 90119)) (node (lf 15503515783) (lf 1135001672419213340) (lf 15503515783) (lf 15503515783)) (node (lf 8560262142083443769540) (lf 1004400584444756004) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1925293) (lf 12617826342) (lf 1925293) (lf 1925293))) (node (node (lf 13490069641) (lf 918841536971112478) (lf 13490069641) (lf 13490069641)) (node (lf 11611185293) (lf 7527136360068471586846) (lf 11611185293) (lf 11611185293)) (node (lf 114912858284177) (lf 9127198728) (lf 114912858284177) (lf 114912858284177)) (lf 17114783975)) (node (node (lf 7600770206283894702214) (lf 1135017065582231619) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12953526441) (lf 9298023798844391161900) (lf 12953526441) (lf 12953526441)) (node (lf 15101272265) (lf 103363622862862) (lf 15101272265) (lf 15101272265)) (lf 3244303)) (node (node (lf 1946378251) (lf 7379472327789397770256) (lf 1946378251) (lf 1946378251)) (node (lf 175926223028280) (lf 9371954901322555981888) (lf 175926223028280) (lf 175926223028280)) (node (lf 1925349) (lf 127554087092272) (lf 1925349) (lf 1925349)) (lf 3375433))) (node (node (node (lf 1089541) (lf 878296495001272336) (lf 1089541) (lf 1089541)) (node (lf 57727112224777) (lf 1144019866924613660) (lf 57727112224777) (lf 57727112224777)) (node (lf 51132458639373) (lf 1826864) (lf 51132458639373) (lf 51132458639373)) (node (lf 69826438324303) (lf 1044936275599491120) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 13624500363) (lf 1008898681950502947) (lf 13624500363) (lf 13624500363)) (node (lf 130854635782286) (lf 9298113863140357341214) (lf 130854635782286) (lf 130854635782286)) (node (lf 942163) (lf 7674485122781442850828) (lf 942163) (lf 942163)) (lf 8523833403)) (node (node (lf 10035389090457605734408) (lf 1144027568137027662) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 103916399583387) (lf 9298113870836938735660) (lf 103916399583387) (lf 103916399583387)) (node (lf 1728667) (lf 6567779561946705330196) (lf 1728667) (lf 1728667)) (lf 3522845)) (node (node (lf 10551960965571011592206) (lf 7822284257551779889168) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1663171) (lf 9298113888429124780108) (lf 1663171) (lf 1663171)) (node (lf 7047258181) (lf 127555966599272) (lf 7047258181) (lf 7047258181)) (lf 3342673))) (node (node (node (lf 11074117765) (lf 1144003925214478352) (lf 11074117765) (lf 11074117765)) (node (lf 1044936279962468516) (lf 1008922871206674460) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1695823) (lf 5239505895649074839560) (lf 1695823) (lf 1695823)) (node (lf 17114718415) (lf 855787295239290930) (lf 17114718415) (lf 17114718415))) (node (node (lf 95117487743109) (lf 1144021519279570988) (lf 95117487743109) (lf 95117487743109)) (node (lf 133603213598867) (lf 9371783751342576058408) (lf 133603213598867) (lf 133603213598867)) (node (lf 9002984002601856041108) (lf 7231862344203410636812) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 139105067245757)) (node (node (lf 1543675923) (lf 1144052852273938499) (lf 1543675923) (lf 1543675923)) (node (lf 139101174472877) (lf 7822338323837052616762) (lf 139101174472877) (lf 139101174472877)) (node (lf 15101305045) (lf 7674674278363839266836) (lf 15101305045) (lf 15101305045)) (lf 3408169)) (node (node (lf 123708011454623) (lf 9371900831738748370960) (lf 123708011454623) (lf 123708011454623)) (node (lf 8412634141899923931268) (lf 1004393985495842824) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274535) (lf 7674611236765148987428) (lf 7047274535) (lf 7047274535)) (lf 3440993))) (node (node (node (lf 891803995215036551) (lf 113262784528412) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 15772115115) (lf 7379472335485979164702) (lf 15772115115) (lf 15772115115)) (node (lf 44535523156041) (lf 936836692550746120) (lf 44535523156041) (lf 44535523156041)) (node (lf 958565) (lf 12752224318) (lf 958565) (lf 958565))) (node (node (lf 9961593089371192508422) (lf 927847087293972544) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12819308723) (lf 9298113868637915480104) (lf 12819308723) (lf 12819308723)) (node (lf 2023641) (lf 936852085981970444) (lf 2023641) (lf 2023641)) (lf 1148553160883421374)) (node (node (lf 10805747849) (lf 6862900443329807499280) (lf 10805747849) (lf 10805747849)) (node (lf 12953575583) (lf 8265042170506912530496) (lf 12953575583) (lf 12953575583)) (node (lf 12986944728738600517712) (lf 1098968479770247204) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3391803)) (node (node (lf 125905692598437) (lf 837761893560287260) (lf 125905692598437) (lf 125905692598437)) (node (lf 44535120437257) (lf 122606553661476) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241481) (lf 9002839860469435924516) (lf 15638241481) (lf 15638241481)) (lf 3375481)))) (node (node (node (node (lf 1204357) (lf 3473791) (lf 1204357) (lf 1204357)) (node (lf 22542605918217) (lf 918836583665713180) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560262142083443769480) (lf 1099000915631702052) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 2072805) (lf 97867943788586) (lf 2072805) (lf 2072805))) (node (node (lf 1138699) (lf 1008913529518686238) (lf 1138699) (lf 1138699)) (node (lf 11476983951) (lf 9371810767442782191646) (lf 11476983951) (lf 11476983951)) (node (lf 123709085556937) (lf 882808890184990728) (lf 123709085556937) (lf 123709085556937)) (lf 7852597305)) (node (node (lf 44531361898509) (lf 927853686511222860) (lf 44531361898509) (lf 44531361898509)) (node (lf 1531963) (lf 8265042159511796252716) (lf 1531963) (lf 1531963)) (node (lf 1007709) (lf 936852086116188174) (lf 1007709) (lf 1007709)) (lf 3408145)) (node (node (lf 10671579275) (lf 8264916043329066860560) (lf 10671579275) (lf 10671579275)) (node (lf 106115691421881) (lf 9371864833728054919240) (lf 106115691421881) (lf 106115691421881)) (node (lf 1925351) (lf 103366039699506) (lf 1925351) (lf 1925351)) (lf 3490121))) (node (node (node (lf 4630585349) (lf 878307490117713936) (lf 4630585349) (lf 4630585349)) (node (lf 57728185999369) (lf 1008916274136809500) (lf 57728185999369) (lf 57728185999369)) (node (lf 12249052438445024641036) (lf 1099000916973879352) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1648386740300103758) (lf 114361826410544) (lf 1648386740300103758) (lf 1648386740300103758))) (node (node (lf 24740957921293) (lf 1135014319756378152) (lf 24740957921293) (lf 24740957921293)) (node (lf 35737416605713) (lf 9372080983420424912926) (lf 35737416605713) (lf 35737416605713)) (node (lf 1990867) (lf 7231790286609372577804) (lf 1990867) (lf 1990867)) (lf 16980598971)) (node (node (lf 88520417992841) (lf 1135023662652096547) (lf 88520417992841) (lf 88520417992841)) (node (lf 138001528610987) (lf 9372080991117006307372) (lf 138001528610987) (lf 138001528610987)) (node (lf 9224371956932425629850) (lf 7674584206371291693076) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3490079)) (node (node (lf 88521357615247) (lf 7822320286348798918672) (lf 88521357615247) (lf 88521357615247)) (node (lf 42336097181701) (lf 9372081008709192351820) (lf 42336097181701) (lf 42336097181701)) (node (lf 6778560549) (lf 12751994942) (lf 6778560549) (lf 6778560549)) (lf 3473749))) (node (node (node (lf 13221798021) (lf 92369915805724) (lf 13221798021) (lf 13221798021)) (node (lf 1044936279962452104) (lf 1144037459110920220) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 100948774286038799349235726) (lf 7231754255613330292744) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1908945) (lf 127555295051826) (lf 1908945) (lf 1908945))) (node (node (lf 918813498284261508) (lf 918841538850160698) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7852204083) (lf 7822284270745919422504) (lf 7852204083) (lf 7852204083)) (node (lf 729111) (lf 846770197829599244) (lf 729111) (lf 729111)) (lf 139104664395965)) (node (node (lf 12013756563) (lf 774698303697944592) (lf 12013756563) (lf 12013756563)) (node (lf 138551150198956) (lf 7822347331036307374138) (lf 138551150198956) (lf 138551150198956)) (node (lf 16980353237) (lf 1098981673104474132) (lf 16980353237) (lf 16980353237)) (lf 3309867)) (node (node (lf 123708011454609) (lf 756691601501437980) (lf 123708011454609) (lf 123708011454609)) (node (lf 5302198343) (lf 76971384373260) (lf 5302198343) (lf 5302198343)) (node (lf 15638257863) (lf 855774093315014692) (lf 15638257863) (lf 15638257863)) (lf 3539297))) (node (node (node (lf 9740205152082650513412) (lf 123158389325852) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 26941055131661) (lf 8264916051025648255006) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535523123217) (lf 738665108900970504) (lf 44535523123217) (lf 44535523123217)) (node (lf 139104664461525) (lf 13154877508) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 113809185431691) (lf 1008911876090232867) (lf 113809185431691) (lf 113809185431691)) (node (lf 16577405095) (lf 9372080988917983051816) (lf 16577405095) (lf 16577405095)) (node (lf 2023623) (lf 104463000387596) (lf 2023623) (lf 2023623)) (lf 3252619)) (node (node (lf 12416458889) (lf 7822131135164449013776) (lf 12416458889) (lf 12416458889)) (node (lf 1564859) (lf 7822338327135587500096) (lf 1564859) (lf 1564859)) (node (lf 123709890896033) (lf 11141382182) (lf 123709890896033) (lf 123709890896033)) (lf 3244351)) (node (node (lf 8412490009117514285188) (lf 927833887449874460) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 99135164195684672269221896) (lf 122607895838776) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1925227) (lf 1098981674178215972) (lf 1925227) (lf 1925227)) (lf 3473785)))) (node (node (node (node (lf 1335431) (lf 123158389325859) (lf 1335431) (lf 1335431)) (node (lf 57727649128487) (lf 1135009369000722460) (lf 57727649128487) (lf 57727649128487)) (node (lf 13893214411) (lf 1004403883113906214) (lf 13893214411) (lf 13893214411)) (node (lf 2072749) (lf 12617859114) (lf 2072749) (lf 2072749))) (node (node (lf 9597722763) (lf 774711505823563816) (lf 9597722763) (lf 9597722763)) (node (lf 16040419471) (lf 7822338308443889827870) (lf 16040419471) (lf 16040419471)) (node (lf 123709085556881) (lf 12617580552) (lf 123709085556881) (lf 123709085556881)) (lf 13872483031964266987576)) (node (node (lf 26939175837705) (lf 1135019269370642508) (lf 26939175837705) (lf 26939175837705)) (node (lf 11585104749883086422042) (lf 8265060173910305767468) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1007643) (lf 134149948997646) (lf 1007643) (lf 1007643)) (lf 3522833)) (node (node (lf 837756402512576650) (lf 7379535378184181071888) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 106115624304824) (lf 9298113886230101524552) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990891) (lf 103366442352696) (lf 1990891) (lf 1990891)) (lf 3457357))) (node (node (node (lf 2483200005) (lf 954842291477176336) (lf 2483200005) (lf 2483200005)) (node (lf 128104447402149) (lf 954875276826345500) (lf 128104447402149) (lf 128104447402149)) (node (lf 14027432133) (lf 1540179) (lf 14027432133) (lf 14027432133)) (node (lf 1958123) (lf 13153894448) (lf 1958123) (lf 1958123))) (node (node (lf 80999653353768227677749252) (lf 878307491996762156) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1369121227708629008) (lf 7822194198753371848744) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 102762974726248130400632900) (lf 87970325856268) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16846315707)) (node (node (lf 114908697043081) (lf 1135030259721961507) (lf 114908697043081) (lf 114908697043081)) (node (lf 9224227824150620029098) (lf 7822284280641524072506) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8389402717) (lf 936830091722620948) (lf 8389402717) (lf 8389402717)) (lf 3227941)) (node (node (lf 999903581619609754) (lf 7822338300747308433424) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 125907840344261) (lf 9298167932724164952142) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241445) (lf 15570567272) (lf 15638241445) (lf 15638241445)) (lf 3424599))) (node (node (node (lf 4764803079) (lf 102265520603164) (lf 4764803079) (lf 4764803079)) (node (lf 10994736873683535806474) (lf 7084306415907579953182) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 114912858267791) (lf 846754804398145544) (lf 114912858267791) (lf 114912858267791)) (node (lf 16443662515) (lf 936852088934760504) (lf 16443662515) (lf 16443662515))) (node (node (lf 918828891648401540) (lf 1008908582051905594) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3825508373) (lf 9371846801737359360040) (lf 3825508373) (lf 3825508373)) (node (lf 778263) (lf 936825693676109836) (lf 778263) (lf 778263)) (lf 69827243663423)) (node (node (lf 1946329093) (lf 918813493921284112) (lf 1946329093) (lf 1946329093)) (node (lf 69823350956091) (lf 9298113878533520130106) (lf 69823350956091) (lf 69823350956091)) (node (lf 778319) (lf 134150351650836) (lf 778319) (lf 778319)) (lf 3178801)) (node (node (lf 352291) (lf 900806791724777500) (lf 352291) (lf 352291)) (node (lf 13490512007) (lf 1098994316951322636) (lf 13490512007) (lf 13490512007)) (node (lf 16577781927) (lf 6789203550022498926628) (lf 16577781927) (lf 16577781927)) (lf 3211625))) (node (node (node (lf 110510650499207) (lf 139651063988252) (lf 110510650499207) (lf 110510650499207)) (node (lf 1351106279510409228) (lf 7379535385880762466334) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 53331750395921) (lf 8560027915313891016712) (lf 53331750395921) (lf 53331750395921)) (node (lf 134706416615636) (lf 15973449838) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 10671497359) (lf 1135012670153392192) (lf 10671497359) (lf 10671497359)) (node (lf 135252279705766) (lf 8264979109117012951084) (lf 135252279705766) (lf 135252279705766)) (node (lf 5973385289) (lf 9002947933666353479692) (lf 5973385289) (lf 5973385289)) (lf 3227913)) (node (node (lf 101165808386184) (lf 6346436645261274316816) (lf 101165808386184) (lf 101165808386184)) (node (lf 140200551866527) (lf 7822347334334842257472) (lf 140200551866527) (lf 140200551866527)) (node (lf 1013431976714764448) (lf 1098971778305130538) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3440961)) (node (node (lf 1324114368224616482) (lf 1144006672784883740) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 110514274869385) (lf 134151156957267) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925323) (lf 114360215797796) (lf 1925323) (lf 1925323)) (lf 3219847)))) (node (node (node (node (lf 1597579) (lf 878294295977984016) (lf 1597579) (lf 1597579)) (node (lf 26940786647049) (lf 927847081589604380) (lf 26940786647049) (lf 26940786647049)) (node (lf 13893197963) (lf 122607894986800) (lf 13893197963) (lf 13893197963)) (node (lf 15369609389) (lf 936846584397054000) (lf 15369609389) (lf 15369609389))) (node (node (lf 10403045515) (lf 864783498371137576) (lf 10403045515) (lf 10403045515)) (node (lf 16040583311) (lf 7822347315643144585246) (lf 16040583311) (lf 16040583311)) (node (lf 14027399313) (lf 127552476479496) (lf 14027399313) (lf 14027399313)) (lf 8523849851)) (node (node (lf 10035244958226898321416) (lf 954876376337989699) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 138001528627387) (lf 8265069181109560524844) (lf 138001528627387) (lf 138001528627387)) (node (lf 2056413) (lf 801728704534691860) (lf 2056413) (lf 2056413)) (lf 3391773)) (node (node (lf 1279072873654468620) (lf 9371783738148436525072) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1597507) (lf 9372081006510169096264) (lf 1597507) (lf 1597507)) (node (lf 1990819) (lf 12349341752) (lf 1990819) (lf 1990819)) (lf 3408207))) (node (node (node (lf 10000343173) (lf 1008895936393117712) (lf 10000343173) (lf 10000343173)) (node (lf 128105521160357) (lf 954876376337989660) (lf 128105521160357) (lf 128105521160357)) (node (lf 14832738501) (lf 14161576004) (lf 14832738501) (lf 14832738501)) (node (lf 17114718415) (lf 846777896961245234) (lf 17114718415) (lf 17114718415))) (node (node (lf 81000834017453136196747268) (lf 1008913530458210348) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1466419) (lf 7084387486198430908456) (lf 1466419) (lf 1466419)) (node (lf 134704470204565) (lf 936836692819181580) (lf 134704470204565) (lf 134704470204565)) (lf 1711436586065756252)) (node (node (lf 936828446616682632) (lf 1144037461594194016) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9224227823600260169882) (lf 7822320309438543102010) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6241820701) (lf 7674647256766074994708) (lf 6241820701) (lf 6241820701)) (lf 3211559)) (node (node (lf 12953329823) (lf 7822347307946563190800) (lf 12953329823) (lf 12953329823)) (node (lf 125908377247941) (lf 9371954912317672259668) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443547845) (lf 6789149506826970382372) (lf 16443547845) (lf 16443547845)) (lf 3539291))) (node (node (node (lf 11208302727) (lf 109962102112284) (lf 11208302727) (lf 11208302727)) (node (lf 15772000427) (lf 9297915704756752678942) (lf 15772000427) (lf 15772000427)) (node (lf 8781650092566125297806) (lf 765699906710355976) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7852679253) (lf 114361557975096) (lf 7852679253) (lf 7852679253))) (node (node (lf 43432789811215) (lf 900825489529700416) (lf 43432789811215) (lf 43432789811215)) (node (lf 1387139474911428628) (lf 9371864816135868874792) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 103367511432038938879508502) (lf 97865930522636) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 14093884494345342271550)) (node (node (lf 14295408773) (lf 1134986279256293392) (lf 14295408773) (lf 14295408773)) (node (lf 12953575611) (lf 9372080998813587701818) (lf 12953575611) (lf 12953575611)) (node (lf 1827023) (lf 103365100175396) (lf 1827023) (lf 1827023)) (lf 3391797)) (node (node (lf 1466531) (lf 1008893184392282140) (lf 1466531) (lf 1466531)) (node (lf 8486430125394151096454) (lf 14966423564) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047028777) (lf 97867541135396) (lf 7047028777) (lf 7047028777)) (lf 3162479))) (node (node (node (lf 110510650499205) (lf 878304192522305566) (lf 110510650499205) (lf 110510650499205)) (node (lf 12684992683) (lf 8264979101420431556638) (lf 12684992683) (lf 12684992683)) (node (lf 14027448525) (lf 91268592222216) (lf 14027448525) (lf 14027448525)) (node (lf 1040503) (lf 127556503011396) (lf 1040503) (lf 1040503))) (node (node (lf 13892706443) (lf 918844288233209928) (lf 13892706443) (lf 13892706443)) (node (lf 4362543145) (lf 7527136367765052981292) (lf 4362543145) (lf 4362543145)) (node (lf 729161) (lf 87970460073998) (lf 729161) (lf 729161)) (lf 3195149)) (node (node (lf 118759605141640) (lf 9297915697060171284496) (lf 118759605141640) (lf 118759605141640)) (node (lf 17114325151) (lf 8265096213702441074752) (lf 17114325151) (lf 17114325151)) (node (lf 876645) (lf 12617777200) (lf 876645) (lf 876645)) (lf 3547567)) (node (node (lf 11342766215) (lf 918828887084204060) (lf 11342766215) (lf 11342766215)) (node (lf 128107668906181) (lf 1826976) (lf 128107668906181) (lf 128107668906181)) (node (lf 16846250155) (lf 1044926379994775590) (lf 16846250155) (lf 16846250155)) (lf 3441021))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 1144008871808172060) (lf 1384489) (lf 1384489)) (node (lf 7969930299079227113608) (lf 1004403882979688484) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16980467917) (lf 103365501911082) (lf 16980467917) (lf 16980467917))) (node (node (lf 110512261177481) (lf 927848736225869854) (lf 110512261177481) (lf 110512261177481)) (node (lf 12684992653) (lf 7822284265248361283614) (lf 12684992653) (lf 12684992653)) (node (lf 15101206735) (lf 97865662087176) (lf 15101206735) (lf 15101206735)) (lf 2089207)) (node (node (lf 1187857) (lf 1135017070347386952) (lf 1187857) (lf 1187857)) (node (lf 1581241) (lf 9371810775139363586092) (lf 1581241) (lf 1581241)) (node (lf 1843417) (lf 936826793187737614) (lf 1843417) (lf 1843417)) (lf 3293455)) (node (node (lf 3959660571) (lf 7527046280379342618640) (lf 3959660571) (lf 3959660571)) (node (lf 175926223028272) (lf 9372081002112122585152) (lf 175926223028272) (lf 175926223028272)) (node (lf 1990885) (lf 130852622024752) (lf 1990885) (lf 1990885)) (lf 3408201))) (node (node (node (lf 872488965) (lf 837759150552727568) (lf 872488965) (lf 872488965)) (node (lf 31339370061833) (lf 918844280247222300) (lf 31339370061833) (lf 31339370061833)) (node (lf 12249052440094493458500) (lf 1004403883919212594) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 69826438291535) (lf 1098979471933243440) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1155085) (lf 1008898681950724136) (lf 1155085) (lf 1155085)) (node (lf 130854635749518) (lf 9371900839435329765406) (lf 130854635749518) (lf 130854635749518)) (node (lf 679955) (lf 78074720927756) (lf 679955) (lf 679955)) (lf 17114833147)) (node (node (lf 79724190736521) (lf 1008922871206674467) (lf 79724190736521) (lf 79724190736521)) (node (lf 138001394393259) (lf 9371900847131911159852) (lf 138001394393259) (lf 138001394393259)) (node (lf 2056395) (lf 6789140490831622602772) (lf 2056395) (lf 2056395)) (lf 3359007)) (node (node (lf 10551960982613777399830) (lf 8265006115321614434320) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1613893) (lf 9371900864724097204300) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 134153036365940) (lf 7047258149) (lf 7047258149)) (lf 3375445))) (node (node (node (lf 13221601413) (lf 1144021517400522768) (lf 13221601413) (lf 13221601413)) (node (lf 1044928033423917192) (lf 1135023662652096540) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 61028331806735) (lf 720652915320127496) (lf 61028331806735) (lf 61028331806735)) (node (lf 1958121) (lf 1098981675117740082) (lf 1958121) (lf 1958121))) (node (node (lf 112709673787525) (lf 864793393975787578) (lf 112709673787525) (lf 112709673787525)) (node (lf 1089973376418857106) (lf 7379562412976084877352) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9003002017000365523092) (lf 7674584201973245181964) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16980598973)) (node (node (lf 3422724115) (lf 1144052856904466556) (lf 3422724115) (lf 3422724115)) (node (lf 105565801365676) (lf 8265060181606887161914) (lf 105565801365676) (lf 105565801365676)) (node (lf 15101305037) (lf 9002839851673342902292) (lf 15101305037) (lf 15101305037)) (lf 3162411)) (node (node (lf 12953329809) (lf 9298167898639304491024) (lf 12953329809) (lf 12953329809)) (node (lf 8412670170696942895236) (lf 122604673695752) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449927719) (lf 93469494558756) (lf 7449927719) (lf 7449927719)) (lf 3473761))) (node (node (node (lf 1122313) (lf 116559171977244) (lf 1122313) (lf 1122313)) (node (lf 8633913990596238000266) (lf 7527046288075924013086) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 53331750412365) (lf 1044923083607834632) (lf 53331750412365) (lf 53331750412365)) (node (lf 958549) (lf 936856487249707076) (lf 958549) (lf 958549))) (node (node (lf 9961593097067841052682) (lf 927848738507571264) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 12416606375) (lf 9371900844932887904296) (lf 12416606375) (lf 12416606375)) (node (lf 1728711) (lf 1044938477039058956) (lf 1728711) (lf 1728711)) (lf 9408965512754617893054)) (node (node (lf 12416458901) (lf 7084261372214724771856) (lf 12416458901) (lf 12416458901)) (node (lf 17114341567) (lf 9298059838636526469184) (lf 17114341567) (lf 17114341567)) (node (lf 1585320401457348696) (lf 11007164452) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3506491)) (node (node (lf 125905424130181) (lf 864783491727163420) (lf 125905424130181) (lf 125905424130181)) (node (lf 57729259970569) (lf 122606956314666) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241449) (lf 101166076067876) (lf 15638241449) (lf 15638241449)) (lf 3408249)))) (node (node (node (node (lf 1335429) (lf 3506559) (lf 1335429) (lf 1335429)) (node (lf 57727112241189) (lf 927843783054671900) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560262142083443753096) (lf 14161313828) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1876173) (lf 846777896424374314) (lf 1876173) (lf 1876173))) (node (node (lf 1006739467) (lf 1134996726899245086) (lf 1006739467) (lf 1006739467)) (node (lf 16040419495) (lf 7822320294045380313118) (lf 16040419495) (lf 16040419495)) (node (lf 14027432137) (lf 936852085713534984) (lf 14027432137) (lf 14027432137)) (lf 1693418338862825560)) (node (node (lf 26939175854089) (lf 954875282128011340) (lf 26939175854089) (lf 26939175854089)) (node (lf 34638576115755) (lf 9298059827641410191404) (lf 34638576115755) (lf 34638576115755)) (node (lf 761883) (lf 12617629710) (lf 761883) (lf 761883)) (lf 3440913)) (node (node (lf 12550660251) (lf 9297933711458680799248) (lf 12550660251) (lf 12550660251)) (node (lf 106115691421857) (lf 7822347338732888768584) (lf 106115691421857) (lf 106115691421857)) (node (lf 1990887) (lf 936846589766008882) (lf 1990887) (lf 1990887)) (lf 3539273))) (node (node (node (lf 1409392645) (lf 900827137522073616) (lf 1409392645) (lf 1409392645)) (node (lf 89464347826477860678565896) (lf 1135017065582231580) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 14027432139) (lf 14161477688) (lf 14027432139) (lf 14027432139)) (node (lf 1648386740300070990) (lf 127555966140464) (lf 1648386740300070990) (lf 1648386740300070990))) (node (node (lf 42333143965709) (lf 1144021519011135528) (lf 42333143965709) (lf 42333143965709)) (node (lf 35737416572945) (lf 6862963506918730334248) (lf 35737416572945) (lf 35737416572945)) (node (lf 1728659) (lf 81373255860236) (lf 1728659) (lf 1728659)) (lf 17114816755)) (node (node (lf 114908697059465) (lf 1135023662652096579) (lf 114908697059465) (lf 114908697059465)) (node (lf 102816351084699) (lf 7379562422871689527354) (lf 102816351084699) (lf 102816351084699)) (node (lf 1810525) (lf 9002749779680795328532) (lf 1810525) (lf 1810525)) (lf 3522847)) (node (node (lf 105014166282395) (lf 8265042144118633463824) (lf 105014166282395) (lf 105014166282395)) (node (lf 97926681079912863791333380) (lf 8265096221399022469198) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1908965) (lf 936856485370658884) (lf 1908965) (lf 1908965)) (lf 3490133))) (node (node (node (lf 7231862348606289805445) (lf 107213658325020) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1400875) (lf 1144052852273938460) (lf 1400875) (lf 1400875)) (node (lf 100949364644900102929465358) (lf 76974940848136) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15973810384) (lf 130853829984306) (lf 15973810384) (lf 15973810384))) (node (node (lf 7527046280383705464964) (lf 927848738104918074) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3422855189) (lf 8265006128515753967656) (lf 3422855189) (lf 3422855189)) (node (lf 680007) (lf 9002776796880513089548) (lf 680007) (lf 680007)) (lf 16980353213)) (node (node (lf 945853788618653843) (lf 837748699420655632) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 138551351550124) (lf 8265069188806141919290) (lf 138551351550124) (lf 138551351550124)) (node (lf 16980353229) (lf 12617678868) (lf 16980353229) (lf 16980353229)) (lf 3326251)) (node (node (lf 1008911880453079184) (lf 774706000279355420) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 4899528711) (lf 103363488931852) (lf 4899528711) (lf 4899528711)) (node (lf 15638257831) (lf 936838887815643172) (lf 15638257831) (lf 15638257831)) (lf 3228003))) (node (node (node (lf 9740205152083120300038) (lf 138549404860444) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 24741897609229) (lf 9297933719155262193694) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750412305) (lf 6789140484234552836104) (lf 53331750412305) (lf 53331750412305)) (node (lf 1135041812513980628) (lf 1044949475376562256) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 87420906365063) (lf 1008911880586788928) (lf 87420906365063) (lf 87420906365063)) (node (lf 12819259559) (lf 7084387488397454164012) (lf 12819259559) (lf 12819259559)) (node (lf 1108007568621060294) (lf 7674728317161321299980) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 3293443)) (node (node (lf 14563942537) (lf 8264852992934283558928) (lf 14563942537) (lf 14563942537)) (node (lf 12819325087) (lf 8265060184905422045248) (lf 12819325087) (lf 12819325087)) (node (lf 123709622460577) (lf 93469226172458) (lf 123709622460577) (lf 123709622460577)) (lf 3350935)) (node (node (lf 1026913085091496068) (lf 954855485616750620) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 99135754527523827993837576) (lf 14161510560) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7449960491) (lf 12617809956) (lf 7449960491) (lf 7449960491)) (lf 3506553)))) (node (node (node (node (lf 1597575) (lf 89619861569552) (lf 1597575) (lf 1597575)) (node (lf 57728185999399) (lf 1144016568389681180) (lf 57728185999399) (lf 57728185999399)) (node (lf 15772262603) (lf 122608164356138) (lf 15772262603) (lf 15772262603)) (node (lf 1679533) (lf 104465013653546) (lf 1679533) (lf 1679533))) (node (node (lf 10403029131) (lf 878296496611885096) (lf 10403029131) (lf 10403029131)) (node (lf 12819161231) (lf 8265060166213724373022) (lf 12819161231) (lf 12819161231)) (node (lf 14027432081) (lf 104462731952136) (lf 14027432081) (lf 14027432081)) (lf 1693418338057388088)) (node (node (lf 44531361882121) (lf 1144026466477916236) (lf 44531361882121) (lf 44531361882121)) (node (lf 105016045559987) (lf 9298077842039919706156) (lf 105016045559987) (lf 105016045559987)) (node (lf 104576584825608356753915930) (lf 738678309751390228) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3178773)) (node (node (lf 1279038238836817932) (lf 7822257235954015617040) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 869299194305118368) (lf 9371900862525073948744) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1925315) (lf 855785095008075832) (lf 1925315) (lf 1925315)) (lf 3490125))) (node (node (node (lf 4630683653) (lf 954852740864573456) (lf 4630683653) (lf 4630683653)) (node (lf 128105521160359) (lf 1008918473160097820) (lf 128105521160359) (lf 128105521160359)) (node (lf 114912724033677) (lf 1728700) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114718439) (lf 13959299120) (lf 17114718439) (lf 17114718439))) (node (node (lf 81000833945388945089052676) (lf 900827139401121836) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1369129474381414416) (lf 8264916056523206393896) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 102762089264516544363790356) (lf 801728703997820940) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16846250171)) (node (node (lf 114909770817677) (lf 1135030262339436640) (lf 114909770817677) (lf 114909770817677)) (node (lf 9224227824150620029082) (lf 8265006138411358617658) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510321693) (lf 9932505108) (lf 6510321693) (lf 6510321693)) (lf 3309861)) (node (node (lf 999903581619609742) (lf 8265060158517142978576) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 112713432342661) (lf 9371954909019137376334) (lf 112713432342661) (lf 112713432342661)) (node (lf 2007269) (lf 15973220462) (lf 2007269) (lf 2007269)) (lf 3359067))) (node (node (node (lf 2617368583) (lf 107214866432028) (lf 2617368583) (lf 2617368583)) (node (lf 10994736881380117200906) (lf 7527028273677414498334) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 131405532717199) (lf 78074452492296) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846315699) (lf 1098981675520393272) (lf 16846315699) (lf 16846315699))) (node (node (lf 1171471) (lf 1008913531397734458) (lf 1171471) (lf 1171471)) (node (lf 7852204069) (lf 7822338313941447966760) (lf 7852204069) (lf 7852204069)) (node (lf 974919) (lf 1098955282677366796) (lf 974919) (lf 974919)) (lf 14093884496544902529118)) (node (node (lf 5704491029) (lf 927820693310242832) (lf 5704491029) (lf 5704491029)) (node (lf 69823350956063) (lf 9371900854828492554298) (lf 69823350956063) (lf 69823350956063)) (node (lf 1040479) (lf 765702107344224292) (lf 1040479) (lf 1040479)) (lf 3211569)) (node (node (lf 1351843) (lf 918821190502694940) (lf 1351843) (lf 1351843)) (node (lf 15503843527) (lf 1099000914021089292) (lf 15503843527) (lf 15503843527)) (node (lf 15503777959) (lf 846774597486788644) (lf 15503777959) (lf 15503777959)) (lf 3228009))) (node (node (node (lf 11342520455) (lf 756694358199435294) (lf 11342520455) (lf 11342520455)) (node (lf 103915460059301) (lf 7527109338470707314718) (lf 103915460059301) (lf 103915460059301)) (node (lf 53331750363153) (lf 90169080578056) (lf 53331750363153) (lf 53331750363153)) (node (lf 1135041812513980628) (lf 16376103028) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 113810124972175) (lf 1135014321366990912) (lf 113810124972175) (lf 113810124972175)) (node (lf 135252682408102) (lf 9297996777246626889772) (lf 135252682408102) (lf 135252682408102)) (node (lf 729173) (lf 114358605185036) (lf 729173) (lf 729173)) (lf 3293449)) (node (node (lf 118757994430600) (lf 7084306408210998558736) (lf 118757994430600) (lf 118757994430600)) (node (lf 1564831) (lf 8265069192104676802624) (lf 1564831) (lf 1564831)) (node (lf 1013431976714698912) (lf 11409817642) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3473729)) (node (node (lf 10847144904496058220550) (lf 837764092583575580) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 128106595147913) (lf 134155385176180) (lf 128106595147913) (lf 128106595147913)) (node (lf 1925291) (lf 127554355527716) (lf 1925291) (lf 1925291)) (lf 3375485)))) (node (node (node (node (lf 1335443) (lf 774698303698001936) (lf 1335443) (lf 1335443)) (node (lf 57727649128485) (lf 954868679756480540) (lf 57727649128485) (lf 57727649128485)) (node (lf 8634004080183119200394) (lf 14966816816) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16980222125) (lf 11945787440) (lf 16980222125) (lf 16980222125))) (node (node (lf 11476787339) (lf 878307491728326696) (lf 11476787339) (lf 11476787339)) (node (lf 104465014505614) (lf 8265069173412979130398) (lf 104465014505614) (lf 104465014505614)) (node (lf 15101206673) (lf 134149546344456) (lf 15101206673) (lf 15101206673)) (lf 8389615675)) (node (node (lf 10035389073414974177288) (lf 954876383787122766) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 103916399648939) (lf 9298086849239174463532) (lf 103916399648939) (lf 103916399648939)) (node (lf 1810587) (lf 103364831641620) (lf 1810587) (lf 1810587)) (lf 3440925)) (node (node (lf 10478164980977407000588) (lf 7379562399781945344016) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 565315) (lf 7822347340931912024140) (lf 565315) (lf 565315)) (node (lf 1597603) (lf 104466222415934) (lf 1597603) (lf 1597603)) (lf 3440975))) (node (node (node (lf 11074084997) (lf 1008913528579162128) (lf 11074084997) (lf 11074084997)) (node (lf 128104447385737) (lf 1008919572671741980) (lf 128104447385737) (lf 128104447385737)) (node (lf 13758931085) (lf 15570108499) (lf 13758931085) (lf 13758931085)) (node (lf 2089199) (lf 7674674294856513683506) (lf 2089199) (lf 2089199))) (node (node (lf 81000834017453136398098436) (lf 1135001675037114412) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 12550824083) (lf 7822257249148155150376) (lf 12550824083) (lf 12550824083)) (node (lf 9003002018649834406084) (lf 1098966279404814348) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 208915598884956)) (node (node (lf 936836693155233932) (lf 1144037463741677664) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 106115557187757) (lf 8265042167208377647162) (lf 106115557187757) (lf 106115557187757)) (node (lf 8389369933) (lf 9002812830075578630164) (lf 8389369933) (lf 8389369933)) (lf 3227943)) (node (node (lf 15100813471) (lf 9371873810140984098832) (lf 15100813471) (lf 15100813471)) (node (lf 117111747289221) (lf 9372081013107238862932) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547813) (lf 8560036937906308562980) (lf 16443547813) (lf 16443547813)) (lf 3318163))) (node (node (node (lf 13355786375) (lf 109964249595932) (lf 13355786375) (lf 13355786375)) (node (lf 102815948431499) (lf 9371702681051725103134) (lf 102815948431499) (lf 102815948431499)) (node (lf 8781650092566125265038) (lf 87970057420808) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 958579) (lf 127555697705016) (lf 958579) (lf 958579))) (node (node (lf 43432789794827) (lf 900827140743299136) (lf 43432789794827) (lf 43432789794827)) (node (lf 1387172460663029796) (lf 8265069178910537269288) (lf 1387172460663029796) (lf 1387172460663029796)) (node (lf 1777875) (lf 846777894411108364) (lf 1777875) (lf 1777875)) (lf 1148555360443678942)) (node (node (lf 116558232961156) (lf 1143993478645252112) (lf 116558232961156) (lf 116558232961156)) (node (lf 12953575611) (lf 7527172407557188288576) (lf 12953575611) (lf 12953575611)) (node (lf 2089183) (lf 936838893184614436) (lf 2089183) (lf 2089183)) (lf 3424565)) (node (node (lf 1351717) (lf 1134993975837704220) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 122606285127700) (lf 1646665) (lf 1646665)) (node (lf 13282128667113555558440) (lf 846777896021721124) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3342703))) (node (node (node (lf 11342520453) (lf 864780749256523806) (lf 11342520453) (lf 11342520453)) (node (lf 11611234445) (lf 9297996769550045495326) (lf 11611234445) (lf 11611234445)) (node (lf 114912858316945) (lf 828737101985349640) (lf 114912858316945) (lf 114912858316945)) (node (lf 8523800691) (lf 134153572876356) (lf 8523800691) (lf 8523800691))) (node (node (lf 10671480967) (lf 927851487487967304) (lf 10671480967) (lf 10671480967)) (node (lf 532537) (lf 7600923344060025405484) (lf 532537) (lf 532537)) (node (lf 15101272277) (lf 936836692953399310) (lf 15101272277) (lf 15101272277)) (lf 3244301)) (node (node (lf 1269787) (lf 9371702673355143708688) (lf 1269787) (lf 1269787)) (node (lf 1581121) (lf 9298113881832055013440) (lf 1581121) (lf 1581121)) (node (lf 876647) (lf 104464342564912) (lf 876647) (lf 876647)) (lf 3195205)) (node (node (lf 15503532199) (lf 927836086473162780) (lf 15503532199) (lf 15503532199)) (node (lf 128106595131529) (lf 1004393987374891044) (lf 128106595131529) (lf 128106595131529)) (node (lf 15772246187) (lf 11140464678) (lf 15772246187) (lf 15772246187)) (lf 3473789))))))
set_option maxRecDepth 524288 in
private def p33719 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x156c7ea50039d6a1f9a800c07b00e6008a7ffc2ff1ffb199c3494fb9860e3ee27fdc5610a3e14bc2a28549036a2ad455c835106f6198455d8ff98cfa3d827fbc55309f614d47a847658ff61d927fac03b019d190e3218ff09fe73dec3f247b3900e1ecc26e4ff18d021a142d04fef9f020e227f6c50309853fae32d86929fd31fa42998fe58fd63f927f3c55b093214142b84fe58f8a159a3bdc77d0ef51e863f087a09fc73a1c7f0c51303393f7e35386e09fbb03440578cc09fb7198c3494fd989f614dc2b34fd78db23df42b34fd5893e15da7e9c56106ea3a327e8c5490ae93f3675f8fcc9eb30d640c48f589f9f12b42964fcd86da0cdc19c82c11eed3f2e74280229f930d8c1cb4fc78916117a7e2c4d707e13f0e1bb81b49f83151c24985709f7f0ea46d74fbd8b6a07aa7ddc1810d3a0d6479bc19b1e6e3d627dcc17902fa00f47da4fb79e6e20121b0c56106c13ed62b083651f6a016c0db4fb58ac20d947c58f350316008a7d9c4f908ee15921b0c3611d193e5e3b88779100e1f2c39387c91f2e069a78ac4a91e291cbe3be872e9f6336546d382d71ab912562a384950ae53ebe3b88779100e1f2c39387c9034e143c2b34f419e82069a79ecf3d10093e361b98e8c8d633e3439346af8d621abc2d04fad8aa611c42b24fab8952152c2614fa98952130a7d3c3b3097d3e960ce80a702753e8e25484be9f431f2c3e44f9f830e066a7cec55f0c7e0df43724f9b8e4e201c3b883869f3302bc6754f97899a159a7cace491bde353c16481671cb13e4e1bc8aba9f2318fc36f4f5389463d4a7c7c69f0d7918c631886370b413e262ab8f889f1b201c3e04f598aae3d627c5c56106ca06d27c4c5670f82201c7acc727100a3d627adc5431eb53e1e3e5872303353e160c680e903653e0e1c28f818f921f2c3bc4f5d9eba1ea27bfc35f072d3df63e08f7b900e20127b2c1571ec93de61b785611d193dde13285a09eb70d5c7ad4f7584060be27b9c6d9100a201c3b883849ee30d5c2ac85351e763d843fc84cb0ff61f0c2b34f6f87a210327b6c7fb0ff13dae2ac83530312069a7b4c7fd0f5612e27b3c7af0f96200435e47878ff61e1a3d5c7eb0f553d9629e8f63894613cc25c8eb71d113d862ab869d1e761b647afc7f91ebb1fec4044f5b8aae1a7479d87f90ff61ca44048f59834e136c36c4f5786e21b827aac7c10acd3d4e25c87ab0fd61c7c0cd45c98b921b7a7a8c6bd0ace3aae75587f89e9f145435e4f4d8cb61af2396c7cb0e593d2e1a881a69e933ab40cd4f478ff61c727a2c6931e871f243e587ee9e830e1479fc7271e7b201c3b84f3b8d3a1af279cc19b0e4e3cde403871a9da7156c7694f35831a06d20f1c03903c53cce2a583b309811cee035873b0fe61bc2798c5d70baa13ba797c6b31e5b1a1c3704f2b8b2a16640a682c69e53010c0694f278132032a792c259069d1d263a487f50eae0ada791c5bd097a19e2790c75705693c4e1438f129e3f17dc04c827f04cd3bd61588ef50e653c7636585b70c410356051852c81a3034400580d49e33077478c4f1b8b7a19c278bc5ef1e2d149e27184e50a4d3c660a58edc9e2f024c12a4f158a8a130a789c04301a63be41a74f11886611042964f0f8d960d3a786c5cb0b413c2e1ea80229e130e7c25983b09e0f023c08580b49e0b14042774f038c0a16822fdc04b0bf51f5e3f187d69e03064c0c880228dfb1fd437e46e98dd2001a0fac1d30b8e07d277fc1f904953bf639d87f30eaa0ac277dc04503e3075c0f84ef98d9e1b1c7424e839dda0ae21e4c3a1087e0f2221ec1d71d0510c621e84310a59018e03184ee85030e841e441e983ae011414081e89def1bf477ac7f50ead3bce3f9873a8e7f075c02685c103dd1bb6376873e9de317cc2fa852c9ddf0acc776c73b0fe61d52102c5a1004608142d0868905ed3bae32a86709dd3024413682509dcf1cf4772c7f50e913b8e3a386fa9dc30e8402685c107891d1e3f987468e031efc3804edf8dfe1e063f187809dbb19541634edb83ae07a276cc1d7009a17040f647358fc61cd276bc5ff014a099a76ac2950c9d1f3e37687cf0b013b4e2a284ff0ae53b464038726881f014c2074ecf8caa16c43374ecd8cfa1a5c1c4856f8fd21fac3ba45278ab615bc36f852708b13b2e3f6878b8fc21e2a764c55b0a0a126c2b94ec78ab612a427f84ee98eb08541048c749d8b157474f4ec387fa0fcc2774ec186763afe35b86b50b41186e30d81b91d7b0634011440f8b8a07da204c40f09c610222fdc3a1097a16f41e445f98bf617e42964ebb8a1205ea75cc50902f93ade3e18eb58ff61ea2759c1991d631eac3f5871e9d5f14dc0cc85651d5b1c74755c7fb0f853aa620984289d4f072c4e944d589b6135436c4ea584b20a92751c6ad04b20d0c19c4ea18ab6120474fc3d108bd3a761e8855b0902116a74dc6b30dc512362ad848d0a8e15c274cc55f0d0e1acc373829506713a5e2ac81890d4a06a474ac6d90e5a1f2c4074e938d121682748c18706210cd619280a304cd0cce19a852b06653a3e2e185ef0c55186e0c581b88c330bfc1c246078c0e18642d046098c12186c2d04e8d831e06d2745c08908153a262a984f30a62159a743c53308ea10a2742c097013614b2741c04903e131ce0e881e2989b31cc018802b189931ce662802718e5) (ReplayFast.packedGroup 6 0x11c482bc61315f9415627d8537097e414e2ac854d160241462b387c30ff61ea43c7c4a302ae1e3a558c509010a050c0a0809501a6010c0bb4a6982ce38a2532c7e90fd62ac225fc4bf13c6152409247af8f961eba3c7c66709710496531855b013e141c2ba85710392258c15784631fce121c2498a6514d2299c0348feb015e1e3c09287158efa1c527c6c79b089931be403879a93c7156c0df8f8c897f1ab44f18a6d013e298c17e855309f63f0c7ec83510f921f2c3bc87ef07160abc4b1904f14e219f481c86930d2e29ac32d85dd0456087c2a68a650952140c25f84c31db20214637816718b5413e2af8f2c9e5f1454286819a963b0b4c0cd49e39e5e0dbc04f89e305fa3de482080d703762634157838b0eee1f843888103163a40d43098b14a08b128c27b81570cce14f425c4fa789523e9a81ac0af08d204827f7c4a91e653fae2ee84fd00d20f3423683f093c7154c17e8fd90f921f2c3bc838b055e154c7bc836f2082063c2b086ad0376208479680fb132219f44f19039095e0afc4c5815b029d3f0e2a990349e5f15847e183751e5d3f0e5818b071ef2027c0dd89831e8314dc2a984fb060219f481c856716021f0c3e484a90a9a140c3fd87cb0e3a1fbc34b86930bba196c57d84bf09860ecc0a88afd015e068255dc52d0c02184c20f4ab782ba008a4bac55312e92ace1dc84be95631dd41c54aaf8f921f2c3bc838a93c7263441284fb1fb203fc81c87c90046262c3e5815d0952153428187ef1fd6130a4bacfef1fb1027e7e1809f0396278c5588ab7013e156c4ba8aaf06962acc55d8687156929462ac8f4092eb2ac41b682ff013e156c8228a51030215647e18f2f157619f41ab8e5b070a2ae40b687710ee614340e48c97100e1fec4ba87270e3a06a4084819ca09b3cec825c693206740cc3fc5045813e06fc7e14ab7813e3f0c0e58ab69f3b1a1c7ce4ab7956241145578ab71576027c7e181bf14a20d4c1bc8e64a09318648148f6d0ee5411655b8abb013e40ee2ad901c9d330dc40c78e9920812ade04f8fc303962ada7b9c3591d2b155c74a4ab795622adc55789e3156719f42ab83550d4a1b6440288070e361dc404f855b1f86061c1c381bf0392141c52889751d2e03740858ab3033a121c29785709eb3400c3494ab98aae3dca55bc36d1562027c7e181bf14a20d5c732409f9f862adc2a984fb013e40ec1c78f591576157c34390250dc22ae434d85350ace1f0c81ec7fb0ff21afa7acc9e3207a2abc04f8fc3156e13ec2a985370ace1f044038f58a07b40ec55b809f0682411281dc09f156e40f455d8367204a2ae429a84fb0aa6159c3e187fb0ff240ec8148aaea08f0d9c80b50459572410e34e903ea08315840c781b8a07f198c7fb503d956e027c27d855313c614dc2b387c1100e3f0c81d8aaf1eb33d640de8a50a077027c815c35d060e0e52810c0af0331404e2af9012912b1054296409f912a2aec343855f013e40841a5901386e2404a810c89515763f7e343855f156b1a9c7c848978abe407244ac09f069e2adc2a98ab113c63f643e487cb0fde1de433e84fb112a225c30c835106ae0d545288aaf0ac2063c0dc80ff01f60bfc81c8693156a196c254854d0a06130c0ae8f9382b6008a04fd021155e2adc2a989e30a6e3f643e187fb0ff240ac04f86870abe3e4c7ef5021813e1a1c2af8f932025027e55b8ab10aa62aec33e809f155e1a941aa9020a07313ec74486671e89027e55d8ab70aa6278c29b8fd90f861fec3fc809f157240de3318f3a813f2adc2a98ab113c63f643e487cb0fde19f47c984fb112a225c356903706ae29442b0818f03720cdc19c809f01fe0afc01182ff0d26196c3338ab509521534281815d098540de55b85531562278c81acfd9205b1f243e587790c313e4e7c98351156e154c33e836d155e1a94810c6d9100a201c3e08fd913c53f5e2a985350d3a3f5a7e1d02d13c63f0c1a68da8a013055c29e86671ea53f0e8108fc31ef229440c0902d1572150c3319035206e2aec34e86bd10021f2c3919008a06f0d742ad8f2ea06b0c1c7e150338ff61f9a818c7230f962002816d0210ab6141c7e85021a042278a74ace95034d4096343902ca0432adc8109025155d40be2818178a05b157c7ef4f598d4a3d62815cab920531a7c813c6630d7940960c384fb0aa614dc2b387c30ff61c747e183072013066c0a89008a0432adc27d85530a6e159c3e187fb0f521c748108ab91ef229440c08fc3060e40440bc8503156a128c33081570971408e2518661097140867e1901f86820e5e1ae8307072d40761b88f2ea03719f41aa8f729e7f069c79f83889ff7156c80d4fc39ff6156c7e1901b8a0e15d279ecf3d070d405e2af8f2ea0271acc8094ffb93c62adc5588ffb14a2405c80cc2ff1b39405e2a98fd90f921f2c3bc82fb070a0d441ab8abb202b18fc2af86870dc9404e31f86e6a02305440cd500f8a063eaa7fdc5611f1a0d1c6d44fc38a5e278c7e18ffb0a8a15245288ab51572060427b8661201b055c7a9500b815e0672803c51f0a3206d27e1c9e3156e154c7ec87c30ff61c742978fc314a206040cd8151200e40260bc850302ae2ad2803c9e315622adc2a98fd91f8629443e487cb0ef2147428c82fb070a0d441ab8f2d15753d262a98f491fb140160428eb89f87147c28c8fc29fab)) (q (ReplayFast.packedGroup 6 0x150c27b866120cb1a4c3f38fbd8ff61fe435e4f3f824a2c148218b06962311ac8364b0d8f921f2c3bc8ab586060e2a402c1d71f791e260a881788d571aac35485a089c31fac3c4422d8c1a4192092cf3f045a027c09284e109ca2ad4284880495e31f347cf87258efa1c92402c4f10a0e140c57885530a6e201483e88c511862c4459383031fb217743e187c90f8a1fec3e587eb0e3a1de43f787891f3e422c1c586970d3212cc15784d713220fac2318ebc95e341fc5864805a0f62bc2092cf3f045a04947ef8804a0cb18042d04af9810a05da402c805013d26063208e9e900b20144bac5491fcd20161819065210e0c0c2a984fb1fb21f043e488070f9620143bc87ef21162be4530835712ea0c0c1578981093a4222845d07d070a0d4c538508995f229841ab867d0dba1a5c31185db0c9d41961819065210f2bd480d8b2aa0cb0c0c2a984fb1fb21f243e5877907160abc832899120fa2602832c1bb010a127407a8140824b3f7c04f822d1e7e41940928b1115e20c0c80dc557203541fe8438af4824b027c1168f3f20fe421c2ad85490ae23d54231849f090e04942ac83032112406e352901aa113264459082af01ba1c3a83fcaf915ea41fc18185dd09fa156c2a4857106ae3b3424f82af1301421e59585dd09fa0c0c33e86a506aa421634b87e52107201c2ab88050db142062ad8fd0a0ff2bd47aa8a60a0cb3f7c8328b1115e213ec83e50658aa613e483d907d118a230c1818fd90f921f2c3bc838507160d4c1578a711322419475e507d8a6e154c1aa85670f921f2c3bc9062a0f713e42a98af906063f642ee867d20f33d0c34b50778a6e1a940c383591f133e2426684cb1d2941d60578cbca0cb125c0dd856101ea06cc0c5818d200205dc794813a9d7b06ec2b080f5028206cc039807b03163af279fcf3f14c608b404f907520ca2c0a387c0690e1d41d65318aef030e14dc8378fdf160d41ce2af863d07a2120c36f845908363fc42f2864e9f23157c3438f90a0e3157c31e86df09da03e47e3506f89f61a941ac8f88a03b158480e4f3f9e7e2c1c796c6a70ac20dec79650698ac2147c80ec37d0369402e63787849d3f15840818e9e896f128c25b4f3f9eaa3cfc5814fe59fca1fa27aac5610a92141c0df85749e7f08b4577809f060219f427d85370d4a155c0c38f55100e201436c87a91306159c3e187c90ff61f2c38e87ef0d2e177457d8f3f091e402c57e4f3f9e7e260a7aac4fb0a6e155c7aa4f3f8c262bf406880af08ea33da3d4c1bb0ac20d4407a81b68f1f156479f472789b61a5a25fcf470ee508b611685070a92156c25f818120d215d40e4878f0e4e13f48374727899a156404f8357034e1c9c40387710f512c2e18183888f530d5c7f3830309fa0e2415789848f1f08b4283855b0a9215d40e485710f1e118c1168487045a15247f384bf20d2156c04f87a9203a0abc0348b0b01ba1c3e7f581230f121fac387506f845a15247f3901d912e2c42585d01d16411ea644b89908f1f12fc834822d013e15247f3835703020bf433e861915721dcc3ba850d0ff61fac38e87a90fd2066c3c786970d2605442ee865b1f522c2a836c3cd07e141ae637870aa0d3027c25f90650459419e28384a9098605447d38ec915fa260c810c5412041419628385490ab615d42b881c91f1b260c23185591fce121c249906515f62bfc57e878501ba0f3420988071f1941967f3848715f63fac57f4ec983923b223c7c53d0f1d3d4e29e8f52897b055c0cd422d912e027c25f822d097a0c0c59583570cfa060430c8ab914a21dcc3ba850d099a1fec3f5871d0f521fa40cd878f0d260544591865b1fd91bbe00387bf0ddd418e17e83849fdb12a42a68fec9e9715647a5506186ae0e1282dc08509cf12740a044bd897e08b404f81a3097a073c44b84e69e9719ec26d8f4b05e5139e2ac8fd90f921f2c3f787c30ff61c743e088070e4e0c0c27d85370302139c254850320c2196c34c86930bba136c33e8b11034a021424e80d7033a029c09e44e78ab23f643e187fb0f5213ec29b84e720a70d5c7e1479b893a193a25ec4bf0ab23f643e487cb0fde1de43e187fb0f521c743e088070e4e13ec29b84bf013e0c0c5fe84bd07160e141578357203a264225ecbfb17fa12fc0c086ad013e1e6c28190530bb61774830865b0d2619f480e8b11010a127482d84bd081141862a69060a0a7140c2a68d9d17f615646da86970d32136c32d81a50986035c326816b02811e6e5fe809f0f361a5c2ed85dd20a6021424e8c690812089476c8d66a0a71e3c585479b8302156433d84db0cfa069c1a886e109cf1e3c593422d897e068c581879b039e13ec29b84bf0302156404f9053112e2c1c33e85670f861f243fd87cb0e3a1ea43f790590bb6177457d8085093a1424206840909ce3b648318223045a31da831c6930cb61e3c580906183360544261505389f614dc8294f419d3e2bfa3cdcb030f36027c5fe8983203a3d04583505f8f8641763fd871d03391e6e3cd8b02a0b30c0434b479ba0b21e6a82dc0850a1205da82cc61320ab1274558479b897e415427d85370302156404f8afb0bba4164231848b092e159457f8afd0f821f0c3e283cd0826201c3fd87eb0f361c743c4844d07e20fac06b8067074e0ea458084a90a06130409d8151014e066282ccdb315f6) (ReplayFast.packedGroup 6 0x1f727accf59097143ee02383c4a1f3190422c50f7812a033a87aceb5097143ce27083eca1e30e9c0a884c08bb307fc34485d8a1df1a1c1bd86e6a1db10ac875c7950e4143a63d0872aa1cf1aac29650e589b61a4a871c5411e8e1e4c0cc90e18a2610a286fc0430195437682286671eb1436e28886d6a1b314542ab46338b42106c3198458a1af1a7433e86d6a1ab1a94869c67d0aad115e2fc8457083d434620c8442a19f19f47eb50cd879a1132865c0410785432604a80d2a18f03e422e50c581f20502861c64108b93ade75b84b4a1831b1c29650bf8a6e159c0c087c11da2069285ecf7d0acd42ee75a87c30acd42e61d484b7084e42de3ca87aca16b035c22750b38f8615923c3c3eb0f0e109a858c67d215f1a742ab50ad8a521182855cf2f0d7942a62de83c4a007400c25a4679882a1162339c6790b0e19ca853cef518e542961e690a388261132850c5130899427e29886610aca3adc25c509d86a206e22c0c6ef0b01201e27f8806a13716cc1e250998f86425e75a9044a12b150c7c7509383f20a9a848c1f905ed41be04c80d28e2f41bc34746e98dd21c5a847c04d211b17040f8506f89ae0faa806ced10f8215aa800c6a70dbd3f6683386de9f8f104c2254fbb884e144435f4fb380960f127d7c0f520f93e5e0fc82f09ec710bc2964ee98e6e1c0405f471d8e3a27e2757c3d108093a9e01e804109813a5e02f84ee98eb054426248078a8a15c23fdc04909891fd628190008e1f11b438747f38a7a40323f5c5431f75154e2a98fae8fd3154c7cb461b8ac2186a3f1c5531d5d1f860c4906e8fbf14c47b147dd86b23a5a3edc55d1f8d1f462a98fb283c716b40f147cb8aa63f623dfc21318e9103e10c840e8efb075477446d9837e3a9a0d4c559035107ce0e981f28ad7154c2b5425583aa0952128c1d504a1094e0ea825284af075412b43af873e0eba1d8c39f076111362aa844c8973128c25c44b5894612d22b4c5530ad1155e2ab86d8834b15640d241ab8ab206aa36dc5570db51b5e2ab86d688a7155422944518aaa1142225c5550895113e2aa844e8ed31df43b447b78f961eda389c7cb0e251c8e3e587228f1b1f2c3c640078fc6001a37ac7e30de91dfe3fa877e8e331fd438c47338fea1cca3cac7e10f291d4e3f087528e231f8438844dd8fd613723dec7eb0fd11d7e3f5875e8dd71fec37547938ff61e4a3aec7fb0eb91d463fd87508f6b201c3da4763900e1d8a3b7c76f0fbd1eee3b787da8f4b1dbc3d247838ede1e0a383c7bf0e0d1bde3df86f68dd31fcc37447b98fe61f72381c7f30e0516063e885808a2f1ef428b47b78f76145a3dac7b70a2d1bae3dc851689bb1ed426e40078dd6001a845c67d1ee71a940c48f72a11317140fbc1d303ed069e2ac81a68acb154c2b2508780320b1a7d3c5010a963e9a36ec5570db92ace2a68ab28b93157c2e444958ab612524c0c48313013cd62b08f34a0ff07347ea4fd18abe3f4278bc1d51e2d3b760ee8edc9d37157c74d41ef83ae07ba1e0c3a107810f1e1d083c68cb312b432c433583b60cd20a7c4af029d07ae0eb81ea83db075c0f645778ab615da2bac55b0ae915ce2ad85728ae3156c2b844c78952131a260c4a90981131625484c4883f0e9420f43c387420f0a1e2c3a10789116e2ae845a8af3156c2bc43dd87460f72133c1db04cd11762ae845c88b3157422c445f8aba117a230c55d08c11b9e2af86e68dbf157c36f46e38abe1b8a163c1dd058d06de2b081b6836715840d941b58ac206d2370c55f0dc11b962af86e4a0fb0dbc820502586ce409278fc1db1e3d3b5e0ed8ed6891b14142465073801604127f9c377037315840dc4fe987a613ba7f2cff30d253cce29a869d0cfa3f92559c4a90cda2aca2e4c6850b91130e33e84a90aa63ccc261865b15fa3fa434950678cda19ac31846018c023fc2832c55d07a213ba828c2d905b6377a800c17902fa056c8004f858ac23e127e0c36f05e503be33480ee9f1b150c7cf47f98cd21fe27b4c8010f2f1f2c3cb40ef8946150c0774f578f5e20027a8c55b1f811e1e3c387929e8306040cd4cf38d3a150c35e47c98aa63d42077c6bd02ae3da2074c0e901de008a3c2c6630d311c76092871d09e2141c2818b0316023d04582471d8f921c742af8125160a150c45988b5013e3e3428e85450a8e2c0457e84a31eae0d2c57781870d3e1e142bc81c9130603440578ce519e611a48398afe8f0b127c243849913062bfc57d855508263fac28b8785100e1eda7abc7c920761c72679cafd160222d457d85dd075211cc6798cef0b660f023fcc54320191f263e48b028acf154c2b347c9813e0494582871d09f6154c2a185670f861fec3fc87c920522bba3e4c301160a198c3598b0509f6150c2a985670f921f2c3f7855f0d2619ec7ab4fe589f641927a0c5530a86414279fc69f1fed1c76583867d024a2c142ab8543013e1c7427885070a0614245818b0115f619842ee8fe50d1d1c765838f3f0e3a2c0a764c1bf02f11c7604f8301024a2c142ad867d0d3a150c8368b010a8a41f426684fd15f612647648573130606fc53181811e821fec38e87f91e9a419a7a0c5570e5220240d286d701ae03743118f40a0fb049483d8b049d1b156c0df8e8ca0f719f434e85430cc641927c6c55b0aea15c40df81c91f1a298a836c67d0d3a))) (q (q (ReplayFast.packedGroup 6 0x3cce0438f32a35719f48d551d9831606d289fd13f075d475e24e8142a3ab062c0a751d38d2640cc36051d18bbe01ac8e7c6f70fb1437627b90dca01313dc80451cd84b20cca8e5c369239303d40db51c786d206da8c8c5472321126e282849b0af147163308db8a3330cfc8cc51c38f7a1a5a8e0c0af0a8206728dfc3a91cfd46f61d486611cfd46ee1b586e49ecf198c79f4e078a6a381a704c53b19af19847b384b8999f333c66b826f1c11412e7408e4b05a237d2799c5e9093a1022703c6632095370e3318f32999b370c66691bb1c0d33361358271199946ee1378cd29b87372c6e1826d1985333e1358271199d46e602491b78b7e07c28dac50d0acd173636e8f7d0ac9172e2e685cb09dd46ce0ea826b03c546c673b8e4905a237ba8d7c6672355460e8c18564a35b16ec14281f0a35714c47ac51a98cce14e47ac44b7875212da8d3cf571e7546963318fe58d3a3f942ab51a38d2646867a18564a33f0ea485b519d812609428cdc4870aed46661af919784b20ce28cac2590511098613085a0a32713dc330853b1eb146462498576a097412c814518f9dca1d5a8c6c1870a860672628cca118a2045467e518b87a2120c20647e389f61f8a8a0c4fb22813d0629b8f40a2e714dc8b987caa313061c0ce51878682457a7afc69d06b242547af8556a30b45ac5965183a1061f028c0c475015e1f8a8bfc53d22e63a228bed0991d1145ee24b813ca17313d485c5179808a032a8bbc10308c145d634e80eea2e71f0c7a38f40a2e3121c8b7c6410c9d45b6503916b86ce40528b4c51b0ae1459e1d2852ca2cb0c141ca51638c7e1b928b0cf431d11048e0348122a2bf0d7c1ca515d8a6215928adc63d08b145661008022a2af1abc36f51558cfa1a4a8a9c1f90489454676f83aea20f0374883844ea29f099419c514d81ba06928a5cf6d0a761af28a4c3630729451610e8e28a27f1e0c39c4e359c6a12cc69b513d9f523e8c0ae8afd8b720f124fcd0ab0fcd260e0c081a68e3b0f7427744c389861c742838579093e130c38e85070aea151c57e89f91fba260a89ac0dd219942de29c8ea9216e12d2580c0af075232ea57fc7b50f212bee2a384930ae5298e17d91348e3b130c0e481bf1306298c4fc81811602201c231913f15fa1504057871d15f6121c89e8afe8e3b130c0e4898313f244fc57e80af0a822c0440384630e3a15240df8a630302141c2408aff01ba104c8a281510332451e38d8ed118de444688881a4a28b150426083a708521e64392819ca27f2c0426190738926201a582ce8501952c06261871d0a9227e40df8a630392260c2838b0112ea2bec7a8857115fa034424380af07522bfc67880dd0786329c00490728e3b130c38e854513f22c142a181bf14c606040e489830a0e201c7a88fe708c6121c57e8afb15fe02bc89ec41301ba0f34226911fa0ba1e7288ec6631ced44562c78670a0af022424c85e90a0e415c20485fb222944261d48cf10b7a0f0282bc5e90932103238ec4c313f22c0438e8b04960702bc67d471d837e298c0c084f70ff1130e88e85031606130c89e871d09f644fc57d89f90a6e447c0a8914502fa019c041898308ee159c3e6871520ae1f8c08f817f0302035c8845057815e415a8a2c3090e39447e89f8afb1606447489e84fb0a9a130c2818fa90cb6451488f902ea28b2c0c4fc853709f644c289ec4c3223a140c5818b050a6a1c7489f8afb09f227e418485670f863d1c89e8178a2873d048a0cead0acd44fe38e84c3226f02241848eb8a2631fbc833cfa10acd22d632986708ba3037467f44c3898627e45818537116a2bec27c85670f863d1c0a885d1226e2bf22e8c6130ba12c1e2d9824c916b130c0b38165223a05742e889f9024a140c55985e903e20932261c9f90ba2049488e854d0a0613047d485bd0612130c0bd89f9024a01fc30983c49167025406544c38ba227e4092808922622c0c2e8911d09f615342818fa90cb622cc45a8fef09862bf458385330d4e419c2b386df0f8a19ec89dc7bd0d2517465818b050a6a44ec57d84f90ace1f0c7a389f90ba244f60a88fe19e5e40fa577c6b30dcd1746582871d22762bec58184f90a6a159c3e287bd227a27e43e6871509c21f0c7b687931e8e4474281817b00ce020c4c181cf08ee15847f0909515de063c83e80d7023e02bc57e854b0ba20ef426045d1960613e488e8503095222cc45a854b09820e9c1f683cb079a13bc57f847d082a116429685d11d7d3f86281865b1f56131457e83a7015e3f84214513d8cc6447a89dc71d160614d488e8503011213ec2b387c31e8e27e481f83091e5e44e60a8817aa26f3d040d08a63015e06ec4c1513580ce05f2899c3d108b13aee04483091d7544c617d8ebaa1573d1c7b690aaa25f144421546018c1a1802896c4130f6944ae02383c2a25303740d45127879a3f1a85dd0bb097144962dc83c6a24706e407fc0fb01fe008a890c47d082a430a88ed11d16053ef634e8fbca23f0bec34c85dd0612027a88ecb011d121f0c75a904513f1446e32087da8d631ac42b25119810605d288bc08302f919661608658a22b138c0bd51138b820a02888c4d90899443e2338fc6a21b135c226510b874e102a884c1b314c5441e28981a4a20b13fc2a28574a207141424c8578a2030e9c32d8fa2a1ff0e9c21450fd81ba) (ReplayFast.packedGroup 6 0x5da956c4e502f1431624590c49cfb0ea42ee8e7c89d313a425682c705e94aae956817c80cb0f54032529b810a4aac94d52c780b600ec0454ffd89ee3ff2962c4990ae54b0e25185390dd501c64338869004501be037800100e11a4634884cb0d314b063209132a57f19f429f8f618cc63d82801d0030d314af6041830902f94aee1bc868721230c2484852b586aa4ad295cc67d06ae3d8295bc6411d89190e370864309ca489a95ac67d0a7219847b052998a0a12042b9525b86ee06da244c4890ae6138c22d8529036512de29c84b6a497085492551ab89f646aa63fc22318fd48be16c925a9eb706047ad51e18a8e48ba0f1c09923c107460e881e2a50713fc941522d8a0e48b2559c50115654846352835521a547d61839210a2ff13dc3fc4f8982ae45fa782c69d06ae3e223b3c3110ece1d94396880925311abe22f845d07b247d2342c1cb22090d860de83608d031a1434086af0c621b8a22bc4a91e09112e23583cd0895028629680a108ad413633e904c87eb017c1fa83dc8ff31fe428a80eea567063c2b086ad0a9e14b2958c18f03654abe2099242a55b139417a52ab8b2216243df85eaa553199c3318930a54f125c22152a589e63822951c4ff0a8a3e8a950c0b310650dae1b583989a3b124468e529f8742166c2c485030ce23e8a94ec6a50d3a2362641c67d23bd31ee6928d47059234ba3dfc49d1a39086610c8c830f7e36fc10e8c7aa5370e841d1850908154a660c4929786b24a562ab929389b6069a948c011003a184c069432b865614b2745c50907420e8c2f48e8aa51f157c25583a3251b1a1c277528b8d5a14b2894c35922514a260a892878a06130268ec3a1074602142848406990708646418dd1041a37f268bcd1d05a2345a942c8e3075223aa20ec91912160ea449940ed81da107422d4eaf89063aba941c5450981427e05680af14cd1b060fc836d05ed1aee35d850d0d813f462838fd0983f13ec84f4c1783023e22604cc1f1812305a1e4c0470b720f22940c47316c949fe31d86350b4149f60fc82f4a4f70a64125524980ae4922207c1d3081d30261358c08a4f3003c0695277808a3b6a5f3cbe517d209ac5f352558b6a01140f651598266073a635c5ef04a52f465e88c0904e2307a60dcc2517ba09b460d4c1d8b6217aa60ac4fd18d5304e2da823f180300fc0f64bff8dee1cda5e3c26d24a9096e12d9158978b2f1460e8c010416304a5e2cbc517fe086c60a4bc5842208246034bc39786304c5e3820d18012f0e5e2820904262f0a5e2cbc5043a2ffa93ac1f9048549ce38080b4a4e3014c934526f8bde0952936c5c30bbd49ae1ab8ac4a4d3171c0fb52678126493a158c5ef0561499604a8104a113015c8444199830214dc0cc52638ad215ac28584c90899498633e87dca4bf13ec2b5515d89e6457282fd05f0ad12b2e5678acb08ce2b2292ec06b0dea1d62926c1f70bbe1eec3a142b1a49a0ac292dc2d51bd931fe10f822518fd49661b49230a4af00cc1d78edf016d478e2e191e2a4ab024492751e38b4e478c929c03118e549461fd8ee0a49f17bc15a924da31e0952925c057249502e615a8ef70171492e2e29249856a3bb40fb52478f061be2922c09104a9125628381c90929403606e846f201a06a2921c3cd08d61132908c507039605e271fc10320f935160e383929a7b34f46a28de1059e38fa6ecc03b024e484269ed2431a7a0b546ec524385920b2c69652419aa237d416a8e5ca47f18e41eb8458a1cf153c873523d89f211ac2b2409d82920274011520789f2481a91dc4f90ad548e6281807b02ba05da7c1c5371f06159a1ffc0410b660ffc1e251e184f201140694c79801e006c2a780d298d711c48f042198432087c10a822b18d5086610c8225041e31e2636d2391c61086610c8c6ca47337bc1388cea99cf37ac67382711c5d48de1ef83ae995b007400880d2806b00d401c8031195948d61878e14a4671c543e65231837a06d2917c47b0ae148b60e5908083d716fc0f546b18216046435881a4a4573a1486f52299c3e38a416682cb059238ec69b91b91ba5489e2a6866d0b723e8a912c1870fe5488e82f8564a1673d1c85951a185a2355283cc30f1aed38ce1648d669c2f371c16886cb1c3537c670b8e3304d609b46f891ad19d939068d08696843308646dd4ddba0f2159a3b0cf870ec1375600c815e9a733a148f780ca9a4b34e46ea8ddb05b234926eac2d705aa34fa69cce411a720b6c6ea52218b7607aa90fc04302bd48762a080b3033d068657a80ad1331065e0cb850f0341486e27d8566a433113c2858564a31717a48c552178a66159290ac0d11981484e0239211812a03327f1c7c30f263d1c29b8fe2a41f0344675520d8092131a905c049009a13028f6d1ed0da148262f1863b0c9d481e29a8564a40b1954901c5b70ce148062a584c6a3ff19c42de84c0a3fb147428f8338a3f712742f4840ca3f31aac45a51f7801203328fac41d004547ce22e852903713fbe2808fee8beb17d420f51f18a0210328f7c043008e1302074d1d901d147b635386011fb147ae2d7824681d303a40db51e981d603c401151ad808a46b2321c6e10c861b8a8f3ce3723cb045467b51e38bbe1eec39c51cb8382472a8f0c3a90a623aa43c990b2a3bf1a948c151dd89221022079c3d901e6116a8edc6671b71)) (q (ReplayFast.packedGroup 6 0x3c6e1bf8c1c9d43130478d8fa881bf0dfc06f8c1d869236a24a2c53f1f75054e818819c81bf054c29f866301be13ec2b38905a6be1f0a06fc153112e14fc33192b905fe037c8828d9d1b720c2488a8aeb120a25149c08bb9855e362a4a2d239010a4c044a0cd8b18d208746b34905a6fe177460e8db492070374209914703390f3e1e5910a82ab1dd4266936482a7241429984fb0ace1f1427087c31e8e0c3406f82ff177206047e19173033a0d5c0a8815502a602cc05780ab112e25144a08b2d1396367412c8503061235dc0bb8aed04a2019c042874b1206001c23885dd079e0fc25dcc9050a6613ec2b382ff0f9a1dec44b9061149d241606f8ea126aa40ec482492d897e0e2a482c5410302151427f8ed30e764b14243890309fa24141ab89cb177202bc88f9134920b060427f82ff0c3229443b9877509b63d1c3de8693269a066a481c2ff120a240c4968b9ca6ab037c2a284ff05fe40ec39d8a4f258a25741ab8a2f272627cc80bc36d0612365a750c2ff149624d449c8897178224b632f84cd26a9037e49680df0ce60dfc5cac349125f198c6d3492d81be24b45aa82ff06a606241bf8349148e15049cf93791b3e36543b982e51e8e2c746c6492d81be19cc1bf8349125a19846d3492d81be13dc33393770fe6285206fd3a3274a037c29984fb0ace1f343bd892f125a291c32f8619177e0d4480b466586da36b206fc67327424e9406f8bbb172a24bc4968a4709fa3a8432fc54103020bfc33e835722764d5430c8ab90cbe19940b081630ee21dcc3ba86a31ef63d1c3de86dd0336067434b85c302aa4ea29d5c49f0af14ea605585808fe713dc33387f2a74f19f41ab869d1571037e9d193a51776291c2a080df1d4340ec5df40df83020bfc496892f0cfa0d5c89d92d9070a2ae432f866502c2058c3b887730d463dec75092d51e8e1b745d8819b0c4e037c0aa8580a74b19cc8ed4dab86da36aa3f9c1810fe54e8e33993a18cc636e29cfcb55273b0d4c30c539b86060abc1c450a388ce428a9cbc30115a52b1e1808ac6a67f4cfc9cb539987524e5a9b0c41326c14e5e27b853909694e563f8877b0709342666c8c8502123422849c36d21254e4e15785dd0f1d3fa63448fe8a7233a9c0bd538f8d0e4e361b88aeea717087c34853898b720f0238bc4fd0e2d400e3309002a70f0c240bd513b86ae19f496c8385099a44ec3ba5385861244629c1c53f0d7d4e064e3937d13914dfe5cc8b9b26fb0d5c95f537b8cc6199c5dd43eb89fa14e41d484b50d1a0faa9bcc2ff03120d4c9bb84cd14a14dde1a9818905fe186452893650ee94dd640687a122694dce33e90fca6e3121c403536f85fe406a9b6c1f9048d3a8633e8f7b25aa3a8436e47ad8a0a12042b84717896a1eb475a878b0fce1c5a2ffc5ff083d4dae2348ea8a6d33afc296536786ae42c296ec0dd082614fc2ac818906a61a7c0d492dd0e52134c37553658f7a43929b1c2ff0d2510b67b4842ca6c311a4226534ba69610b289ac473082644d278ac4ff1e293c2e1d18f0aa6bf3db435d535d8cfa3f6a9adc15125054d6627f91ef26494d5e18f82a0a6831aac9a053558cfa4b629a9c6fd0de544063de84e10d3244041f551638d0e0de48b15351a07a1f9a750c0d70c463a82293c63d090e466c2938570a5a707e496952dd8ab24b729a7c6870dbd4b7620980dd08d24b740d284cf0dd61ca29a6c1510cb63c529a5c3a72693196c9514427874e109a9a3c68706f21b929a2c26b1bdd1cee24f8ed2881f103c029873aa68719b47d453418da219ac304533f8f421eb27e3c41318de1ed42678fc6a67b4cf459b835716b54cf61a9835917094bfe31e92fea677162c99cc59d0ce144562c19114a66f377c71e82cf1a854cd62c4859b0ce14cce0fc933185ee0bc434182c6a3af02148eb5113809a444a583c3c307823b840208b06a65f19f4352835921094cb602481eea6570124982532982960b1a993c6890d061822992c4ff1e2a42a4941532387aa115a990ced70a594c7e2fb8266a63b075c0ed8288a6373dec869431585420bc412782bd0629426e1fc909aa63313dc811531785ce0a7a98ac23105414c4e2dd81eea623139417945858b0a1654338530f81ba1132827c367209d4c3632a92e8a61716dc2dc84c6a61313dc27e8b92a60f119c90b53058b7607c2981c099019d4c062df81eea34b19f48d252ff89161172863c48b0c82431a97ec55d07a2115a97dc1f925f3096415052f79cc20e446dc50038bba14e41d49002a5eb040401152f386021a4a978c4fb0a66199c75b4eab9d563e3a95bc483256d1a063409162a5df139417b50d586b2435212dc2a704b60a92960c483258103b61e880eca5db03e415352eb875239ea75bc47107523adc2b252e98b7e19c2973c475242d4b9633384b89dff0c1477f52e38bb6092a102c26504c608128efc35923bd4b8627286c0a5bf3a9c0bb4ecd870a29443b9851520791e3e1ab878f099a3b3296ec41301ba0694874844ca5b70ab41c552d986ae294428a8ab8a25f143489752d7858e0be23c7c67d06ae0e243c787710a2a420a96aced11ef606a428a90d2a5a718fc1bc82a6a5a3198c3338b7ea59f0e8c25584eea59b4b242338a28818303040628022a597140c0ad8176a59311942388a3ea00713dc801406581e2080403244df89be) (q (ReplayFast.packedGroup 6 0x1cec06f80c91706032406f8a230a6e13ec2b387c50f7a1f0c7a38503257a2b44180869916ce177434b867d170e225c60e40c9819245fc07940c98f0a12549e980f30cc212c406f8497076a286433986310bba279c0419385028605440648c1f069e0fa4649463189ee19843188a0915f219f49e74af9a2c21a3a318c4f70cc214ec31887e70f861a3c91e8a1d082a03e433e92ff144918c634f914a876b1e1424b849527a6037c42d885901e613dc330853b09620214284900502ee19cc17d81512326408c8d5867b1d6a1eac51287e70ffa1a447c785db141210243598659076a18c2079c0f301be1e1424a8b7d143e13ec9a687c31e8e2be45b187c50f7a4b4480b8f4127b62b3257cc7c31e8e142434cd3cb15f103ce3c284970a06125406f92bd247203cc2a18dab278213f43318699159e0c0480b904d0fce2e147b686871f1e404c59b469981be1e1428192bd01e6125c91c8dab278213f43318543269a1f0c3e28f6d0f7a1a6499c85dd1e762b4a99cc6910d1e19f49cb46998f0a125c91c8dab278213f4079934d0f863d1c34c82fb27b136ae7d38dab26ca16c499c53c181e6140c95e8785092a037c5b28ac709f61a649e340f3a472140c95e8785092e152c94f84a9092a037c9e9885913ce14d433193651432405c3f387ef1eda3e847c7923d141228742ae84150c1e48fc75f852d01e63c029b2c5030a9612a47f783b3010a4d940ad840709d63c2c742841927814f963e18f471e811e163c293e38a0e4eaa9f0c30120f54f7e05391d6a7bb0f3423283ec8f0b1e1406f867325a236e29edc15127092bbe2dc85b71f451e163c280df15de140c18092bd159d2bbe3c282fb15de13ec9a687c31e8e4f6681793cb82a23d023c2caef0a86037c3c285030cc64af491c8acf2796225c5c28db91e764c043fe8d670f7a4e2c6c553cb959e198c2a18349166e369c81493010ffa35743de8691043e35f23c2caef01be13ec9a687c50f7a140c95e86990f0a176c9e585dd278e12740428c690812089439f8d66a79741ec56953c7a0f62da234cc503257a12a406f855f0d0e13bc1e590130a0613ec9a687c509c21ef43e18f6d1e8e150c7a0815115f205dc9e380670d3217748148abc8d331a649e583eea78f40a45974aef81be4f4c50d84fb269a1f043e187c518de3db43de85030a6a13ec331902914124af44f392f3278e135c33d837115de188c31e910f14394f5e3d1872f03490eb61d68580a7ab150c9db90310d7d4f4e06f8a20a7a309a41a553cf912e28929e6c51d1f214f2e1d393c98cb613129e3c67d144918c634383710c6143fe20990fe8c6318c457751938a12464c0a88176a02f0c0480b53c58bee0cd27aed0b11eba2e2a9e1c6611e7d4f0624883b3088512fe1c384bf03394efe1ab8f3d9e7a48429ded1b521a54eee2e785eaa24b449422153b98a1606729dbc541276d3a7628d8e9ca76f02cc0ce53b586a63e0a9d9c52b1f214ec60c4876682ab05541c253af877a131a9d6c69b1f2144a60c49128a74f0ab41c353938a764cfe33092b8a63302b40ce52c59d0a107a8eec3a9267e447a8edd1ef0199013e1dd8ea723de482c0274f9b9f36069a293c5270c7a121c28d851d08b213b436f5127833a035c053813ea23f119489350eb882643ac2144bb989f64d325c5c53b2631037e5c580df06ae36b417f901b1772447c7e1836d1429447e1ab8dad05fe406c33e8b591496060430c8da922762ae43b983170a1a3d1c58e8d9281bf0bfc88f8b8b1b3a2ee406f8bad1782477433991db177d477617f8503149e1f2c8b987c502a20c243de8fef1f562bb45ce865b202f17743484dab876602148ee4bb98cc6447c5c58dab177213ec482934c97730bfc6ce93a713920c245dc8aea9b57037c88f82ff17160dfc33193a71b7219cc6d58da90c2e0d3a6d5cdb91b3a2eac27d934d06121f143e6923926022b743de877b1ace1a4410f838a971746449d693af05fe447c06f89b9175a0d5c80d8b49171619cc5d286671b552e2e28380df223e2eb41ab8545258a2e2c9c9901715b54eb68c8911f01be44149d653af892a4ebc88f873b05fe037c5d28bad0cfa3ff43f38eb5208a28e29d7c495275d469617f91a4a75f447c39d80df275b0bfc9d38a3b22fe2e9a8d2c35723494ea63489033a0661aea9d1c53b1f1d4e7e0a89172a70311ec2b941e9847607a29bfcf010a593d4e0a88f52a23f447c9c0889726fe4e8c9cf84fb1f864ea417f837f069228540c4939d14a236543ba84db06121ef434b85dd13e54ea688f9381112e4dfc9d1939f01be3f0c333865b1472291c7d38a2ea73f0bfc06f837f16b24e7c0c4939d09fa29443ba834909b61ef46ca86970612177457453a3a702225c9bf865b06a6447c5ac80df1692199c5aa8a1522e60544807537f912e4e0488f937916b24dfc9d150f3a1e61f129d1cfc314294e8630185a0a73f196c5d48b991f4e4dea9c0c6631d9a4dfe44b868706a20dfc3708349116a369a9bbc3491b4d4d967d388b58b6e22d29aac5110a16409a9a6c5350acd470e3b78738a34713ec8d151478cce4de288fd03b223e037c8c88b4926f2199c8828ba48bf314b42fc841ea23f3b341a890148e1f0abc3874ecd8cc60bfc1c287750f7a4394766850f14a1439626690e482ab0554528510b8c8a4d3a7ddc4db2385) (ReplayFast.packedGroup 6 0x15943e287bd0f863d1c5128ad30302177489884d702ed069e2a68503095213ec2af8687251e13bc1e58a6302ee23845648a1b0602060429b856720e2069a0bbc4fb08e214cc2b281770f89298e35385030a9a0f7c2ee889d0d333f6489e417789c2140c8808a6307e101860328c9302ee2dbc5b28b8514420214284867d00c22df427b815723520bec0be406180ca05dc5b280c915661534027913703de2b3c47788f300c105de6498ac70d32142404284fb00ca40140bb82fb02a242ec5b98b6d0cfa46ba85dc6990a660214284817702a2401417d84fb00ca44ec50f8a250cce46aa34cc50909f6019485d8a1b0a6e159c3e18f470d3142ee29980850a1205dc0a884fb217644ee2b387c31e8e4f7c0cc50bb81922acc2a6804f226e07bc94d806513ce21640304ac780ca2da485d867d00ca2d7c27d80c901062b1c89d867d16be14cc27d854d0a0628642b387c30f8a3d1c3de86930cb643169e58fa8a17701945af914316c60194333853309f6431417d817502a242ea862c6670cfa14cc8d18467218a2d828a1c06516be14cc27d850302ee28640a89142a32714dc8a1513b96c646a40ab8a18a2631a5c34782d903353dd61b68f74a24f029c9e050f581f2424a842ce8501a541c61a886438d4e190a830c65b22a9416e311934e850316e41404fa58d4e41c2776cd67041235b2032c06501064af49c28503114f07e44534c6395724bfc1c248a786124aac121814b114b01240af47438496090c2f381f08c970ad477681f28b931dbc3a143f586a649aa075c1511f3d019617f8fa50c9603247ea83f50b92225c575835700ca03ac63181510a063eac32d913a80cb17247d280c91faa192c44b8aeb114a229c1fa806509fa197c56c4fa585fe03241fa905b0c263e9282dc7cb0f9a1dec8304fa5819201942e483f50c96225c1ef87f322e62b9c0a8854d0a0648e46bfc4c121523ea2325c0c91faa172432582ff1582406c7ef8aea8c970fd42e4806501920bfc32546df88e20faa325c7cb0f9a1dec27e93b51fbe418456243f5819217241fa82ff1faa27c46bf849513e90fd60648fd50b9201942af86a70d0e41c436f86370c9636d417f83f49d4b0f3491d87c118de443a1facd7f1faa13f46ce83f5070a1de47d0856b13e10fd65fd83e907c631a46d8817307ea13ba325c64b1b6627c423589ec9aff0d441a983571afe225c4fa4d7fa02a2b12393c0d70c4619961b68ea4834f1f043e28ed10f7a1c9c0d345c98b9203243328d8b0552416c09245c98cca060418180650bba13f42e483571f75172633281810b920c0c03285dd09fa35fc7dd849701923f5433281810b920c0c03285dd09fa4cf429b87cb0f821f0c3e28ed11e8e1ef434b84db224e06926bfc18100ca13f47dd80c91faa060403284fd06a64cf45a585370f9611c43e087c30f8a3b447a387bd09c21a5c26d84d7034a0fc406b80671f49199606485c91afe19946c583570552281c82dc3431b5135fe0648fd50b920c0c03285dd09fa35fc82d8a4d265e284a82dc4fd0bba0c0c7ac8a1703123eee30c8a511f761dd27acc67d1d861a5c28691309d8719f48424d7f8b922ac61a98357142d24b60248eda8b93032418180650bba0f7c3538db51b3a17242f585b51ace1a1c6c586e104120bac6b6490986ae12566bf838480cb01947ea80c880cb4e5c4848495192644dc06491931562019463180850a1205dc1b6892d23ad2f0e3f98bbc925b0544053804302be05247518125032e0aa449644e78ee60e2a032c0c90a9a013c04292cb25360192075d33915d50196032836d09ce03ac01193d912792ac6042850902ee05448c980c9149a19f41ab90f5148a13dc3338ffd1eb21f94286931a80c3127428480850a9a013c96584a923ae416c04a80231e160184203840d17860ecc7619327156143d62a6804f010a4b2c94d886b00ca008c07584e698c71fcc571449592124e5c64984950a1202149cf8176892b14240429137200a05dc17d815127b612541ab8c629aff13ec9de4c638cfa13ec1b68c6309ce035c6bf92d50fca1f0434b8e89045627ba24ac4fb092a29243e185310cce43d29edd13725360214965923900ca0db427380eb004621cc9ecc3571b59013e284815d009d24260649397121228b444b8b9b27b21fcc5c953d986ae19f40c0854d0a060bfc30c913b15721dcc32d850d1e8e4f4e8088fa89213324c9e9808300e601ec9cb80c927b20bfc3e587cd0ef63f0c1a883571216242456a8f011d460e2c1548124a7b313ec42f885d146227a4780835727b24ef63b887791ef63e849de53d996160aa41b68ea313f54f4e64993d327b64f629f3d2bd06124b829edcfc30fe60d5c5cb53d9945628c417f867d20714f4e64993970a064af40bb817d02a20bec8b984fb146227a433e835727a6159c2868ab8a7a719f43e287cd0f7a1dec34b838904560db463153cf857e057a9e3c1dd03b20be29e0c13b0286035c231844ca72f03246d493658c2a0d1a99cc6190cfa2ae497fc7731e8e3cba8c9c2fb200945863f483849fab15247ea514b8302294288dc65b1e29408e33586589b57084c9384c939fbe032260ec3811af92be63e687c78ef64e723c2c07500c918c60ee81db066512563e58e89149103ce07c911a81934f8c06f80c901e62dfc5c1917d14450ed63c587c681e7))))) (q (q (q (ReplayFast.packedGroup 6 0x30746ca44c7a616131c7d4843f0a0243eaa1ecd1f1b4e0b646ca543b8a0e15e2a1cc2cf05a63592924c5c704124922940d281134d50de009800b0115391e13d8c129bdb391c6948ded05a6375a723ce471a760b446a64e4785b60b3c7235435821a32d25ffc02d17fe01aaa19c1f7000a0952371c6e3286314ac0dc51578c7a3fc48ab542f8a0a15c2a16c1c91ff53c2e2848f0b004601e4203542b82a247d2a14c18b0365509e0e58ffa9fb331bc76881811fb143ae2a08f15254605441d390eb032d030e04285090a960ecc7f78491009e101c0ad8f0b0186434283ccdad20f2364aa12d42505aa0b3c72154259a920b246a0420d841a08746ff54239a460b3c6c954219bde353c1678e48a83f32541f38e6ca83b16c4338414982920652a0dc35f27fd506629885330a6e28d2a0bc1c720095056334922497ff2ffc0e854138a82150c5d44e4189f639020ccc537033250467a387c30ad11a6627d8698a17f13ec85f5247a25a48ce91981209e9b3d3478a406f8b4a0f9c0379247075d02760be817900b600f404e45b5807e16d40f7540f895e12a40af540d86d20e62860c6cf2181502e2cd8011058e057c95682f2a38f06f48e352df8a06057496f50b38a7e02bc859918ca8130144013810900d5501e23793eea80b41140ab87b10e4a065a1f8c4cd09b20fc29dec72510063cea2fec5fd04cd46d67238ded0592395a3b1d25f1efa4842188c7c10f9a1d8c3bd8311070a0af49de4f9b8d3a0d5c0c08f9b070e136c8da444f98de3dec227511b8a863d1c7b68f8d22363e3a8ffc71b0fee3e3484a911b82a2446a695c503198b152c8ff8faa9953087c9294035806a34ac6548037198934ae01780331a55378e6e48de3042a36f2693cd2705a6379238ecf310e39500e91f82a912f1500635385490da14ffe19f83928dd31ba40ac53fd98de3b447ea512d8a6611d42b450db8aaa14cc896506ba0d640d233bcd551cc20b546fc44cf895212b433b4449899e1124375444f88a2113c26b90da832303dc0c881c30a3e06ca9f4c5af0bd511fe320847ea00b0c1c802450b88de44ec3e093e90a154fee0df81b6a7f30f9c1d753f784f64c128eec62323b903be27a80ee9c0f13ec70353f5838e4af275cc1bd060e3ae40408fb4a7e714dc2b353f183120d4c0d453d786ae4b525a8cb5106b20d4c5bd4b5196660d5c5a8513b98de3b4489d4123855e048a7e8c72b1fa21e8426484508a1715a42b5850b27ad4fbe29a8568a20f03747688c6f03560d443728623220d4fb61ab929388de12260d587c1252506460e18488829f06440a744b589e612d232cc6830cb14c2627d9308896f13d425b52c7824e4b1a55dd167157534e62548d38a27b153489e4f058a6a3c129f5c5350fa14c3e21a864e9d5714d4755934ca52f06247bd8ed10d4a4a5a949c0dd08de4a4c2b5850f0a1613240d490e9261d4f5e26693d6a7d3143c2b453d781ba4f5c22753e788de06aa9f2c47724754f7e1548ab4a52711bc2b481ab0f8146d684187708dbb3b447bd86db0dba1454949455386ae1dc43bc85531ef63e848da84d49f7b3ef491e53dba6260a227decfbd0f854ebe8db93af03e1341e65281151a0d428601f91b6835731bc76880dd035606a426c90a0a55713ec955448586da456c7e640ed890a03b29cfc5e5273d08161b681f923d2090c178824b053e0b042da820496170aa458553c18a6a40a29dec2fb05e54e7e2f085a0a72f035c92148b18c3e22c28b3c4ab22cd4e167c092daa6d30c240fc933982ca092a997c6630d214c6e4cf846f16c14bfe23b846b13454bd6184927ca5e716242cd8674a5e314d479d52e586121b020a7c2bf029d4b2e33e92f288ff03e423f8415882a1172955c53125c949ae17f8aae896b14c425a4fdb85fe3f6a91fc2ad055e027a90cc06702f5477e10182a0a3af17a420250bb8952157420a847d247e42ea44ac55d112946ee23780dd222331bc76885150a2244428d7c3bf098146ae2ae841508fa48fc30786031f9d46a60248242a2bb03f497a515b84060a9a8a1c77f0fa944ee06e9107a20e136422850f386c64592862c46f0a6615943e08ed118de3f6285dc60f26d13f3e2d08ebf1f9d41c634391ba9fb3104c7eac0dd22213f463958ed10f421f0490c4f43882a11f48ad4ddb87ae1f6a649c3d101e5229e23590f324790fbe27e86911d960fba34cc53727ca15920bbc2270d2d0326333915d1e86405a032c1f90e8501860308613019101860bb80610d3201940648fd514422df433390451d6a1f9c80b8acf0106229c9c24699819201940bb86991faa2dba563c3d709dd1a6634c80c90a9a140c91c806107be35fc0a884fd257a01940bb8fd5159e28845c281810cfa069c3f38f47243a298e30a84c28d330324281806107be01940bb8fd10d0e4a3c47786a70a06153434c406181923f54030417782ee01945318b6d22fa286a531c0650ac601840bb84fb019211c429992f10aca1f143de8fdf170219f48ef81a7166a4f9c56641a78bba41620bbc5030192158c03084fb00ca4af40d3817716e62b2450d867d0bba0c0429b8dda82ef14cc27d80650ac60184064854d0a064af40d381770cfa11c42b287c31e8e298c17d830102f24f2c4f34a6389f615943e287bd0f863d1c2a686972346177432d90c513cd05de27d853308e2) (ReplayFast.packedGroup 6 0x1f2c3e18eb504922eb448c89171f8641141a88ba701d2153496f4d9b84923d545d643ef837e4202124ca3b0492150c35c83ef169640a440087af206241145d58d9b174d0fbe5d6824901be0fba124c2ff0cc60922818cbad0ac651b451d4f4b9db21312763c2af161927e60dd925a87df3de454d42e18612154a124c3ef037e2a6c0e489bb030251bc7638add22960d4c5a585430d720c240fc92e50d061fcc5d389f905c250749748b8d01120922763c2af07161dc43bd8ed1034a453406b8ba10fe21a442ee92b717190fbe5d589050f950b8627e83df039226ec0df8a9b0a8a141c17092831d4e0e9c2de93870ce22b7434180690bba3b1c1e583ee85c306040a8816703361c6c38f8ed10ebe1ef41708693057a3d2a6cdc5430a8a1ae476980df09322a6c96f932502a23de45a5902920623e324fcc6631e2a054451d854313f2366c3428b729b37198c3488f1528e62a6c0df8ed309322e342ee8d9b06122b72a39c6b901be51c60b38e60a8db51b45d5546f85fe136c26685430cc6474aa36c7cb28d71f0ca34cf6d28cf198c35d46dd86ae1b7282fc537030e02b482f4e9589a6134474a44818a0a12048b4913289ab202439486a509aa3daaa32c30703960e62188c1870621483617d901aa1df0134906501da03a14ac877525b81ea496a820d041039d449e1e68413224e3aa2228c3cd08da1142a31c46f0ec53f9627b86610cfa3f92a30c5430d7d4e8e29b80ad055a4e8a7b4cf690d7d4d2e39087250f2a200c35f86bb0a224d2a9c1d3b70a2a4e0aa2fc181238151760a88196a8b711b4866536b8a8202bc9b55455830e47027cdc54d0a593c160c08f049e7340c46794e3d8a860d5c0c08f9b1c7a3d6ca2a810b05b23ce40d454598e363d1c7bd87c30aae132c2b35457831e06ec0da545583020d5c0ce871b1da23dec4c184db215d514e1ef83a908e632f48958daea8a340c40cf519f89fa19848cf4b0d961a1f2a9d1d2330ad11ede34f84a30cc21edc40093a29207060405784691205513e7ec871aa89b1f0c7a393caa89703d495844918a52147c24883b7018e110aa24c4372425511e2df8eeb06654cb62df932ca88b07740ec82f0a7f316949fc54338b8e17bca19506b882641ac22654318606177433e8e40989b00b462646e786fa040ca1886e69ff314ec3308ff881ab3b5c2fb80d504cd510e0a88f14a883025c066543f83ba076c19e5403895a0b1a66bc15119ad3b2e7658feaa767198c3338aa4a70332d40848c5e9dbf3b7c05e528d8abe4a32962d2c50a59461e6ac8d6f04de32d288ec667106d41460ec81db05453d5e33e8ffc9c7b0d5c0c0869d1572136c5284d438a0e072495e4b8b8cc242540d9cf57171506360c681b2938b27146a14b95972a0b3416b8dd6972b377c1688e3c938b414472b44bd8a7a12f24e1c1bb1fa526f60df943a934b05c42774959837e4ac241bc83712b2225c4e24959906e262c4d289bd0682270c4ac869d0cc6150c35e87f710023dec7d090b1223a0d444e0c307073126f65ca8837131626944d6c307230d265e3318e6092f3151c9c0496d86c606f41c947678d4a06241ac876690770d141ca4837906e25b44cb883b12f24ecc4e24979931626941839025138619cc33192bb12f20c04730483b9382262c4d2883b138a413c28e9426907727044c589a5245a270c331867d1ebe256241bc98b134a20ec41b8365135a27041838552935b265ca0189c50cfa262c4d28365107620dc18381bd1d7247640db89ad2662256429b81f9020625e44de83010bba11ac7205403931626948128f6713854ece83b8958a23b262c4d281cb17722702748c69f1d212e564e18673223920d60c7883493172e544c58fdf1389262e4c58958a14307e48a990a10495262e9d987cd0ef61f143de87c11ef62e5405589c1107620dc27d92110cfa3f0c17f899706a20d5c34b838b12da176c83e818f106a262ca0181f90612092c178807f057e03fa9d9d3b30156486c4e053b38156270429b8958a19f13ec86750678996419a5cac9c301562e544e2869d207e270285ec18906a60c425cac9c3172a225c4cb4b9581563d9c4e046efa7664072055c6ef12da2e5405589c2972b50fc4e28b95257625e25cacb950d3e1bbc4b6835306060e144ac8773207b150c81e4b95972a270c85e89c5287f1bbc4b690d98d3a0d5c33e82ff157142f681d8996a0d30db47324bcf83024eda5cac6ef015625b24dac1bf107341a47fd483586e63a8a3b4c47b08291bbe28381bf0dde42044e146ef93c606fc1bf86b90ce62e522a9c1bf0a0e4fec04e81b48a2f13ec85e921081c31dc42a987e91ef6132c86c40ab92b215242ac81810a0e3d442b889b508c6121c4de841301562f3c30a898a815725644da841312ea26b41e68541030220d441c943f13160d0c4cb83530dde145c26984a713061ca43958f470eca1e840ce8f9f0626447c226802f01560382377c6a522c6271228bc353082615040c085590f6a145c375871b0e5e1da43ce819d1f3e4fc47b58313223e00bc055814501c3038478b86ef0e9950fe4da895906fe09a405980d1068e225c4e2912f86da0d5c6764bcf84d203440598bcf016615049db871b0e421ed43ca912ea617183c2d048a789f20f344534ea79d4e35fa90bc5451d4e4c9286dc467242e436c3e04c1d9b3e)) (q (ReplayFast.packedGroup 6 0x1c2a4b1d22d09851e3e3c780769043040c890481f841638923c7d22d0f1e049418484c310420d5c4c2836d068e40123c7d22d0986207c41083570f1e0c244b189f706da261617f8e5a92c719f428385490fba03744ff84870ae1230635293b08f1f48b4261881f104248fc04f84c306061e3c4ba85dd13f520864108f55139d208640f922d0986141c7aa882106da29840c38f5114ce47047db9210904348b4092881f09863d541848507020e3d44068909f19c633b41c08cd8903f48b440f88c1104a20844a68963024a0b861bb82e0918348b48188d43024a273a411c67d05fe318a40fd22d0986141c2a489751ea250b44c3881f104625344c284fd0cbd22fe1a78e9883331a0c16082f280ef2c0c594806922fa2812034cb0316522cb44c78069162e44b43e18f4700ee4704502407780ee29bc0c08a0480d32c94502806915e22bda034c07714de2c940348b0f140a2c0c5948fef02b605740a8854b0766230445f8b1f1dfe066258fcb2d131e2c0c59488c1117e118c2378f0b163e064c8d54077964a01a458788c1117e3ae403b4eada56e44b2578cb03165214dc0348b0f1fde05445788eac80ef2c0c5948b2d131e2c945028069161e230445f807702a205740ad8d69162e0ecc2a58ead0f863d1c0cb8eff814e123c8688f0a9d5b2c0c3e58b289ad302bc8968ead032d01de1a78b2d131e28145928069161e3fbc58b80d11f3101a6596898f16062ca49f28069013e0c2477f8a6f16062ca4596898f08ee140c898807f00ee35a40bc81bd09863cd6184908c9ad329bc5818b29118222fc0ad816500463de47da8f3515ee130c3b18d68a2630c24281817d037a130c846c34f200b0bfc72c406996062ca4596898f0f8a13843de847709f201a255ac2af15693bfe5818b2d140a068c80281cf0f823bfc57b929723093bfe183900503022c0c5948b2d131e14dc3e287bd0f863d1c23b84f90a064aac04f93ab2262176c77f90a122a6059403f908d09894eae33d92e4a55713843de806980d23f162ee8fc5034d4016802902f165a263c5818b29060e0c24261809f247e2c32802cb03289a2ca2596cb03165251dc5928e8928ee2c9459684c327560c1c8028b0f0f861f1475a87bd2556054488c809f0cce405a955d477164a2c0c9558b28a8ef2cb426193ab060e2c0c5949005161e13e4a3b8a6f205e28148c9c1512325401659684c327564012a3cc30702f951de59691cb09854eae0e38b2d09852c0e9d581c916054eaea398b17131e281405793ab01a251d61a78ceaa8e7151c28384930ae151be3b88618a8db141c0df8afaa757072c5814b2d965a2812581d3e3131e464458b9105164a19cc50280d10cce2c0a596cb2d1652418e28381c927552cb6a3681bb14de418c7e18357112e2cb2a36c37f00c2496c537506395ee28140c483530a6e51b43f49063013d51b628b92bb16592c268818b089643281c4c88d6f16412c26283943b093e2c227eec51f1f152c264c289fb15f63f74584544f8302513c81050cb815e467a6c3cd87219605d29fcc0af19414ee690591b6a5f707640eb8244802b005400d810520a14ade75691c0a4e30d7c1cc524d86c60e627bbcf7705493dfe1a08f7ea3db00b49fc5117838e445a700c083039d37ee700821f1bf542ee0e383989e1306943e084cd0ac9361e02583c29b03152c85d4d75803a00840ca91669ae3163c2f54d6f8a82240a6b4cb2d06f629ba68dc54d0d4e47b218ec499100d0c6e18d831d1e2116ce2d990fa85db0bb42774d198a063e8a01bc0371e1132d60268269211932ce2a590ee960b00fc76d46cd841e171402b924c8d8b1b143668b0498bb010457e4ba1946a2b7605888368bdb09a438685ed15ba2e342dd871d087a013401f8ba104da34646b98c5d022a32cc6ba84b3106e43bc3678cb50166198c4dc4cb58cc62572659c5bb122d2e863868cc0971b2e34659826b19612e36138826d1aad2b7665c826d1ae11c7613493048bdb1c341348d6f196a09bc6ac871d211e09a46be826f1ab216ec36786210b0a17c46c385ed1b1236041378d591afa09a42dd843d1a361b3c0178091260a00fc62f85a90b7610f468d9221069a081c18682570e961bb43c092711e1235a41f382351b091c7665a826f1ab216ec6be82690e3a245e36586710b2a188238ec2690b7610f468d93051b1243bc0268d81096620dc05680b114691c3613480d08caf0c8c32b82c68e17092451d412181ba060405682ad02421c2c38693fd1e8e4ee2124c917153609243f98ba68e1f072403046b184021c72124c917153609245d682ff0a0615340c0837f0e1e2eac27d85370f9645cc9da87c30f8a1f340a88b4b1e8e1ef43bd8fa9098206741c5865b0d22439434986b10cf626ec972806115ba1cfc115821f1bce05b463b470f922e2a6c1248bad0a9a50b44dd880708c6140c4ba9371171a2e8406e92fb256e054475393870e1e2b7297dc9171536037417f871b0e3e3d1c76881ab227613843b993f106a2188c7f592db16962b7497d8b18a56f09245d6854d285a26ec0cb80ad0c2a2c62818c1c324b5245e48b8a3a9b3703fc30d4917922e26ec6cd8bab0f961f343bd87c31d6a3d1c29b8249175a0bfc82292db07162e9c58c82af0a9a140c56e883516963e7c0a88fa909824e1c75d80412151245e0dd8d9b1756) (q (ReplayFast.packedGroup 6 0xfae27c930708d61f04637911f0c461f0c3e284e11d6a0f3434383eb1f060d4437243eb87d6129c4444489a60e1f047bd86a506aa155c26890da889b0c541a582c701b213e498387c11ef648448b1887486970b1c18a846b01b20d2c226883327ca1f142708feb114603643b192bb0e15113616380d9062a0d2c23584f9089a061c29b856b0f863d1c7b68f9f033a05443098489015a184c2a7861700ed153e29b902889130e844218f3f2786196c9008836889b0b1c06c844d062911b61368cc0889b11ac186876310ea157c7b388710a9e1a9c697434b88d60c342268613092e185c1a58e70889b11341d58914889b218c3b18fdf04910c5606c848912260c5424b8613127621b422887f71ef6484449f83a10a860e9422680a7279a110a228c543205111360c38152862b244c16380d9107e189c163883f10260c544468353031206a49cd872f1152204490892bb127d0c5618a893f1e5a24ec282886d0a8624ac3308f8f10024aec3c68feb11510c56409846d079a1a949088809101620343b284e10f423fac22684511152144c311837703f20c2418a481381ae03744468377037214ac7c8936f127d189e3b887751ef613849088feb127e4aec45445058a964a7a244c2c701b21224163883f08ca104c43681870a8202bc252d0ed238112262c88589091217ac4548303203624fc252892b094f12ac1d18503251912961d08e7c8913119420983cd0aaa21b40c3854113f22234244844d01ae4b4c49f86a510c912263e387a2875b140c2a684c081b3129441680d9113e0b1c008801d091223cc23784fb0a0a23ec352867d075a1f0c3e287bd09c23fac46f850910b6061c82f85370986185c47180cd094e436c05791a30d1e08a45e64505894a20b406c889f058e122447984fb08de2f242b287c509c23fac46f84ab0746142494644a78cb61e4c7a383a1030e40849b5815109662492244c4a5105a122416380110b3600742c481bf0a0e2bec840885b11c6033447b8b2908d202bc475866f1bca198424c8cf48913129441680d9113e0b1c44080dd091223cc47f926111f5122625583a308de13ec24483ad06b21f1447d84e1251a3fac28488de894b129447990310e1e2202252c4a511f627e4440907710b5129606c82c72536237c23584a5079a13ec30986a711c64c1c3e08c6f20b6443a252c8f7075714d469340d981b220b46a188f3075627e444043ad979215921d5c85b20ee4aec47d40db86f61b8a06cc2c722c623ec33e86a50aaa216c0c380d911e611bc27d85370aca417c8c187c10f86130c1a88c6f1ef61b5c0fc862308920a9c06b844d0826185c47140d990b6061c352850511be0f3442d8107102615541d0839d0022007424688e3019a104c23480af0a822bfc941815120421c6c6378fc70f6a11343138625094a129c5e980d901b60eac1d64aff91c61504209855511d64a142518aff26d537fe1d08807250a33ba282c3a10746141424c91d69bcb216c47180af08d223dc46f919f165223aa246c011074a00742a38f51091a124c27f91250c2e032a6a3c6a70a9234be7968d749a4f481c3e18d259eda40a25e4c53710b52e56353855f0a9e35d2596c4f31d6d2c865968d25059a0b446934925898a23aa491c115178d24865ca91b4923f06f4a06490d8312061c42548e781ba4fe2467c1070aaa10842098541238202bc066871b17921ed2443c379217921961aa84d51d2a1baa36fc6ad1a7d0b1e43282c711ce243449288cf110e0d5c36f892107421fcc411935b123d233e48689250dbe248416388e7037e3de49b788ce921b1b7c49088ff8a0e4a3a36fc2c711ce219425583a30f9613ec3e087c30f8a3b447bd8eb509c22c844679211124a157c94685030a12247c47f93c312461a9c79688871aea3dac9da854f09b21b7c4864b2190ca1f2c3e287bd0f863ad43e08f7b09f634bc4918d47110e0b1c4738fdb208a19ec48f85031641351e49182c711ce4d9c44b89249a5f21943568d2f1a7e221c1d087f322e64a2448f4d3f8ac2063c8b34d2f90ca1f2c3e18eb50a9a351a163cd2f12460b1c2a4854d124221948be891e858f0b1c697892307420d849168887124213ec432853722fa06049f9891f0f86140c7a39011098134be4328d3f0f863ad46978d47a08a247a697cd3f0f863db469789210a6a12ac1d186631e76140c94689249a7f219469787cb124134be35c8cd7965231ee008802102be47d2594c545253d0b1e46782c7123e2ca434289209653166c2c48b290ce215341d08503098221940a881870a6e3d22594c3a11652311e2a68d1896530e8495189211ece248a163c4f70042166c16388cf1652248c29d869f19ae21940ab92a523ea2482596cd2518f60b2c1678de496530c1c25892f30cce0044010858910ca057c0ab8d3f1a8e3534164834503e234ba2dac23f0b692c960af92ac964315849674b1f9e8e517a588c4f9162118be91985648c5b18b42bf862e962f15347d14b0f826e0342581c0b3015a26ea57bc6111e052bc62a4857094df1dbc3a74a678caa3b7417b80211d2528161488394931f042c6234987879a0ea420993dd201611324c2c6a521a63df490d4963a69a132c857478f843637fa170c0770f1e3f7c50388c3118a258c1bf812505c23f7c4b1837f0a9229c4283870f14e215c424984871642) (ReplayFast.packedGroup 6 0x14123dbc7b71a7e1a6c36f903f10c90fbe1f78ff69037198467947b7912e13ec16387b7103624cc48c93070f863ad4822887490371edc163867d0ac60044010801d002e154440d888100e20bfc81c48819036063c8be891108ce0dcc75188bb20fa3ebc06b93a31315206e27d88e310b623ac84c93068f6f14bc44b82c7074a12ac95987b710362196438917d1261206e34e92a91fed1ede2cd85890cde251c1f78db90f6e06ec42346c58d8a223406c887d1036224c43290431121219643283a110961f2c3e18eb51102411468c888891031534822888890cb219444b88930cfa196c27d884b135a220417f8f450f95219632d859b0b12224433784a711261a747fb481b81b2225c43e46c590ca220417f80d910fa156c44188910a920e8400884ab003a005c45092f3250644140b38165285a3964645881b020a0d0c3628d0b0212338a450c83b02fe212c1d092a320122222441c6b91652219444082ff1112212c283906d251e224a432c88310ca22241d092a30b36162435c867090cb2194442c54720fe1232432c84b058e21944424883a45a2242432c8651106072c881486588ca104c29e8157217120ee2ad83a509561524945481d830206a2409c857015e23323e8d04125611ede23789050ad11e560a892188f1b14dc0c0846f01ba3f4489d8f088e43073488246e5a03a0a6c0db45d187420e942a592a6884b071c1b5c30706d5036606c842509a30d8c18390ba889b198c7af442581b2189c2268425107e0364163888d01ba45ac930893e884b109406c82c7003a005c26886e5020a17448b587208ba311bc27d85370aca1f042e890250f1a1a1c88345d188de13ec29b85650f821e541a8830d0b2e00742e887b70fc244ec31182a5060e099c41d89470a0a4f0c49947b78c261e323cac46f09f60c343ca85370aca1f040d588850f1a2e5464188928f2b243427d900d10951e3644288910a0a4f0c444472190964dcc43a45d192321f8444244d181b2109441984d10c4e206a268c8190a6e0c340d187e1108e2e542828843278620da212c44d058e109428484d10312174427d85330fc2431494788468ba321b42afcd6f107d134626886e51035134622684d10dca2232268c4d100220074163841301b21554010801709f64c1c3e18f4728aa212c2e88f8b0a3e05fc96180710abe4a7a2e8c6a50d3e21d4812887089a30b1c22680d9037a2434425888d09f64adc98344258842113406c82c7003a005c25084d1037a243408284251096206c441888d015e11a427e90b3182a22442af8888884b004400e8421019a104c1d085d108d203749fe8ca51a221f0421280af10be1f4443645d18826206441f882f0a6e13ec3f09307108e1f04637844b0c4641c2268c421089a128416383a1003a005c2688721034604142e8883f105e119c7df472189a212c4210844d09420b1c39086e51096220c05794528e430e8441f882f08ce4baa268c421089a1284163872109a20b1c00e8017034604142e88819107e14dc3f084a7108d174623485d089a30b1c226842109421c8406c855f09a11c86008801d084203344958869106e119c83a455f889a0b1c1d085030a9a13040a886e5103611a42af46e581b2189e183891e8abf2434425888d015e1f8a268c4d1253e3f7440d88831122223423484fd2166212a268d309125621a441b893108ce42ca226c0d9058e004400e81cb245a50ec34291912206127c06684d1089a21a441b8931030e1a7c467444d81b2509c28f81cb28761a1491691f5058e118c06c801d002e054492c81050abe189c226885e8c4f239c5c588428abf212c40d888321962242268c0d90d0a48b443188fd122224540c384fd0cc23d4c8fa80d887df24cc330894681b7142495e929a81b3036c06c82c709560e8c2848e8b0f7e4a342af84d110da21d44ba848d10e20fbc43144d19d161efc2af818709a248444048f47030e406c18188a9103a470424688a289a33a2c3df855f0aaa24fc4ba848d1652251c38584d11265157e2af85370a2e211c76388ae8abf2064a3188748a9f1424042938725351226209891287d7150c7c6872510063e3a18ac1bb2391036e06c82c701b60c541f590630911134629c84130f6d122640c848d10c6122443a921107de203443887a1226a3d544254489891a156c1868d4710c62ca4226c8710742166c2c488690cde46f220ec3a1100e39ec1d4886887df48444048f6d07420044010801d002e4ad429f8f3b269201c21f5d06322c612341f58541082612340c3855507de211c352835524222194404881b0dd606fc1bb8bf287df15040c391c112061c6c3908f7b0f2a48449b58893083a13fc1f78b2887d74dbc48c434b882611942a093b7016643b218ac0db01b20b1c42f818720c620bc18a890b06aa484479e8809055a3d1c45b91c10c2e23f218ac85f20c620bc0c385550022007424688fd019a104c2a091c1015e240c38d8883062a3cb448343158d3e2f643da40db81b2036c42f890109f6061c29b87cb0a2e1f044858ed1062a220c1a993b503520c0c06b92d311410c5648085370a2e242c7968f67120d036e06c82c7062a13e41a593070f821f0c6378f47255e035c22681872382122426880db108e224c7e18351037606da06dc4f9260e1f0463792af01ae447c31180db07d6134627c8af9260d)))) (q (q (ReplayFast.packedGroup 6 0x1f2c3e08ed1229a09240e790bf01ae1f147bd87c30a6e13ec75a85550b2216242b988fb0cfa1a7486b862308921efc84984dd11be17ac44f85dd187d092603080df105902ae06d80cf024201a405588f31276129c86c893e81570b1c06d80cf024201a40d1859b003a162400b8b290cde1c3c08280ab11ee23ac416866101ba3452055c70f165209243f980aa84931c3c59485070696150c4818397122219849478f5b04910e5e387848c8697123406e8011003a033448a80af194d01a606d8121019e0364163834b072e01a41d6439d860e140c88b4069838e4cd40c083a109121f2c3e18f47073a45f4498835d060e4ffc2828503098a01a448a855f82a248721cec181038e122499a87cb0f863d1c1d0917d207e1a74797839d1265122699a8555127624fc2a1869d22fe198c4958f3b17ea14143fb84890f690eb60679335072e0d2c09080db03460b1c00e8017020a0eb449d883f01ba198c68a43ad8f961f041d6855f2086210a2afc1810f961f0427d90c5237645f481f89150a0a24c21d6c947108e46ec81f439d8a0631d21cbd04701b10d2e2cd80cf0b1219c41d092a318f5048609080cf0696335c436434b819e0d2c43182c710e2198c27d8905260d0d2e067812110e20d2c4368535058e0044010801d002e14140388661072e34740e3885f08d648f460f87c502a21ef41839119202e213a1cbc0cf10e2005c00e8021002201c4330886d01b60b1c40c8bb901ba11bc3e091111fed0d2e442812190b6033c06d88710242436443a412181b2048481d886c8243033c06c80db09f6216c438934d0f823dec9b3889710e9033e06781210c2a214a090c0d90242033c1a58a630682071c1cb434b81b6060406782c70c260d2c27d839d218a185445c439d8c2a20921a5c0cf0696185445e40cf8696048406c80db03460b1c00e8017073a04140678613075a157c48943ad8f6e060427d85370ff2488a067c0cf0c26218a067c39d04d2004400e8421019e206406e80b1194d0e761ce89ad10b50e76309839d135a238a1cec7bf073a119c2328900873b06040598541082610ac3cc8725276d0d2e09086b9058e152430989750c2a0b84948834b20fe127c42d88e311be02cc2328dfe8697036c0d18121058e007400b8105069648b442d434b8c2a4a4435c82e10c261edc1a580dd194d0d2e916882c8243036435c80db058e0e7441d861312ea05fc1d6868b0f46118c30a82e1024220cc1a5882e8f6f02b495047a38a0e2bc2345c39d083b1524a1643ad92ea184c431885f08ca0eb440c849f08390eb641d817f01ba44d43d1872f0352225c1ab8874873b036c345839d07421e3443a917d22e624cc0a883ac8f1b0d5c362c2ff09290e7649f8357102a0e7443686c513061334309865f12251b161ab8ed128dd1a2e44b80d8894f129c3f9892a8ae7129c82288ea89571f0c7b6866325e1036606c857311ae12ac06d870f01b603642b988d703460b1c00e8017020a20a406e85071ea220a4008801d019a204c653457381b212ac46491630f6e236a255c0db03460364163801d002e12ac46b8573020a20a442b80dd08de13ec0c085370f1a43142b28623119a1f043e293e709c20d44689848f054e232c0fc8feb113515ce0e380d90ae61efc465457381b212ac46b84fb01b60b1c23581a30aaa0e842b58bf91b662ff46d887c1092e233420985330752234c42b81810f6a1a6c8278d7511b6153494e41cd839a4f8a255c0d90b361624342922d0396234c46c866f2389036e362857313c61b142b98f7901b61b142b983a5095606ec436883f0d1624ec9598881122624ac05794048d17036c362886d0ae60d84479868b127e0e8435c933505fe45fc83d8663125613c4730816709891a2e44b85738d8a036c2b080d911ae141c967868701b2141c0df82c711b6420457d88d916522334469868b0ae6118c24f84991052232c409919e8d17401c1a88ff881b71b1406c82c707420e9427d868b06c206f444188cb0a123e2c28f817f10ae0c1c06d81791052054423791810fc62334053848f08851e2617d878891070d8427d80d9058e472c8e383691052035c918885702fe14dc2b387c10f8631bc7a392af24862334288819d207a02b445888d890cb3a046a882db1be91fe6237846710651b5627d87f88d171b1436a80d911921edc46d868b06062192345c6d501b223243db88db10ae1f2c3e287bd09f6158434586930d2219ec967850911961774432d2bb11351a2e36a80d911921edc46d88570f961f143de84fb0ac21a2c34b867b259e140c469866110c91a2e32d83a10d16198c81c88d9188e234a432cf2d11b11ede42b87cb0f863db427d85370f8a1ef43db909711a51ede33e83a10a0640dc46c854d1f46196c9b146d5912e1edc44086d511ee410c47d46d5912e1edc36a88750f961f143de8881128e13ec2b08503259e19ec7ed46d58f6e220427d82c70daa141494f852f1ef241f40dd80d70ace3a2c3e287cd0f7a1c544328883108624544568889855e40d2441c67d09f63f6a432c67d1fb621c236ac7b7058e3ebc43284fb058e11bc2b587c118de22042b18011003a141406684a106de41f473c8cf701ae113c36a8883015e40fc48a488390be4abc43148818a9a1b7a432c563074a12ac40c882f0f961f0463783730fa2035c95788332566) (ReplayFast.packedGroup 6 0x14a6741908888b70cec294845b1e0137a67188db19b623852645cdbd05411e3e1048e028417082c3c742218442379c6e9822718ed08861108c8b04363212110c2212289379670a93451c61378e1d183a508b201a26efc3a3074a01a424590f88bc318ec2f0864e9bab407c1334d1d813234726e8c09904cd36fe35485a08da3377c707826b1c411aa62a686a90cd61b4222dc3a308b601a26dec64100d249fa6ddc01b24f136c61368cea9b33006400680d29b1f12a47cd4d8d843a38e26bac58f0d124b5a6a5ceed1b15116e245845a9a93003c00f815e9a8f055c8228eb12439350e0ab853d1d66411269fc0ff036d34be2818ca49a3f3e5c0fc933105ee052c9564d1d8076034a68ac10300d132962a6908f27722c5a601cc0307220e3c1a08345194a4882689d3b91f4530be0fc8243185e04cc01d8f2699a309ac1388cd084df09bc6e94c2f84860a7c09984dc935b50944d68d309807300c1c88c2f02ca49d2688c41721cd342e0f08dd2999f153428186cb1f5130be36586769843006400680ca84df382c1378cd8982b14dc8a0819c98071b2c3678c029817002c6ea4c039806342c6888c2f05ae310c60a82710d9e302c4578bd4982b30843678c0b86820d1436380d5182a333a601cd11185e0d046018c111a25300e60588e7059a300a689c6c71a22342c1a0834501aa305467acccb1ba609b46e34c158d8e0d041a28ef9182a33d47884c2f87220d041a28c2f1bce38a4618826b1c221b3c36380d49a23342c1c88345013e344468a8de71a2638a268acd151ba6089c0b28c769a2b0b5c10d8e3a9a230d14685839106823c64914809f1a22379c689c21d02ca322a688c301013d342e36583910cef19dc68582d705b234c2685cd4905b6379a67bd08704cd33d691581c10291335e2df8efa995348a4708826b04da379c8d68ce2900b08d44024b0583f22c12652c1f9266200349824c83815a501263ac11b021e341a2a3c5470aed1b9634386e505ed07be63d81ef1f623c6463a41ef83de31ee6ca8d8d05920b341658da71aba4cb468f4c759b2a357416a8d1e98cb357c6cc82c91b1d07be0f7943d1dba003498041ef80924ca42c381ee989b394c6f48c4d05ae0b547318f191a9531367298de9059239120bac1c700f605d2623c53726324e9c9d1817f01ae42723cbc0af0e461e5c87091c092c70e1c3b887791ef63e844b14c3f99ba37741378e0c983f0b241668df8866b0cd49904c159d0a3ca25fcc54d26852fd60c4835322c12fce1bb912297b3150c8554bd3a5463ecc78a44b79d6212da5e6c3911b152f266c18c65022a32f25cac5a7044a31ca207c027081d2e362a58894965b152494c443d8b760a0c21e4b0da31e0ad257fc5372822065a57cc5130a2a3da42154aaf9bb232523b0c76105c524ae4958dac82a7061c2a181532129271673292351c9126b66f382cb1bb9262e0ff82f6928f1ac417c4933860a454a498d2f71ced24ae72d83911cc924960ad9122923f06fc7fd49198456325248ac4ff1d41244e7fb8a44921b27340df89f092170abc55749078a063a82481c543030e514484a4901837e06d247fc29b1c0923f62dd91ea91cf12bca0148db86ee154a46cc3732245233e3528355070a2ae48338778919b3bdc15a48cb842a4222462c245042e027a45ec57f04a918a62f7926f0b861d3c3b7862891771cc43a382509173450c2ef48a5895212bc452428180820a02107c5a7041e17142ef48b7822a0ad2458c051021e01aa457c043281d133e36584ce91531d0438380e491471c2c5b944cf8b6e133a450c51b08b1227e4e2922f1a520b5c6a6432d9ece2dc2195c32d0655224e013811700d522163418f0c91070f8c244485f971a461a429c661273103861ab80e080df00b4037484f88ea42ca423c4fb1eb1122601c84889087150c81b483b89fe485a419c271195120be2998b2c89d312bc274482580ce31322d4c12b289100de2d48036903f1944a0e48158a6e504a3ccc6b50f31037e35c80de902709f49e245ff850a49da052c0a50bfd1fe627e9100890b4144242425ba0a2096a3f1c50322791efe2a593ae834f13f40d347b78ac64b323dac08723f51e6634190228dcf1a247ba468b8a8a4d6232cc24502da091a2e8c475248d15ce057853f1e8e3db48e081970a2a05447a6455583024c622a7c20305ed03a691c80e889bb00ec45944d38d6a1962253c23d260112360f58f4a891316b489f81d08893011c1e4843f23e22bf21f7c321029a3b721dbc3bb076e15421d6c2cf05a637e2163c54b235d088e71a8e3a842f088c1638de30422085c6e84223875a37ec10d82231bf90eb66de8dbb045236fa163c209041e207a124c5f71e3907ce8d08d30824306740568b1281b70c141cc40d988de417a067c6ed03e502ae322837d02061b9c0dc84ed215901a606d80d9019e048403480ab049223dc44b9053128d092612484db09a60b1c06d80cf0242060403480ab0f961f143de84fb01b23f6c44b87cb0f863db427d88fb0d3a436c471850511d60d2e33092f08493048405580db058e03640678069069645cc0a88563034606043e587c11da2453412481cf0a9e1f0c7a38537033a029c78290bf01ae31bc44b890b08d60eb43118ea508961c2c28885d107dd0eb68498665115e23141cbc2a916190d2e2b181a30302)) (q (ReplayFast.packedGroup 6 0x4840af80d906211afe1b18d4486231f1c35f8f2d06211afe3e384fb0d7e287c3f48613148d1fa64ed86870d3e221c9a647c78d7e287c52483552422203c4088fa10ef61f1c41b93e527361d8c51589ef08de1424044918b14791f1e3e387e913b51f1e35f8a1f149248443e388108fd3219c43481748d7f234c188cf67148d03663f48af302be048459e916312c6233c35f882106ee0c5441b831101b1258e46785371e5a20841bb8315106e145c06ccb2701b22eca188c1870a6e0d54a2c8311033a15a4237811912c62ec259ec61702412c6e8ec8d3e897f02b415684be919f130c47588e902ea208441b80d916e91fa6579815f0242458c30b81870a6e2c6c46785170f960c0c5538b270f821f0c59e83530fd23b447a393a7103a067441b80d7014e020c8bd4b3d94b241dc57348cf97ea233c5534b1b950e41dc5c04b13977e41dc5524af3a2d6057c3138af311a61afc81f8bbe95e71a9483b88d3207e2a92469c3070e850c463e08f7b0d4a0d542ab867b062123460c393188d7f1a9434f8bbe82bf057c50888d1143e225c52488d3106e1afc44b8a4905fe12541ab89db1c7e20d451e8a0108de4b6c7c0925e91a7225c5248faf0f1a276a468c15f02422844823861314921afe8218a4682bf458c0af812111a6234429b8b5716262c6c53d8175106e1afc2b487c30f9a3d1c3bd8c470c2e2bca35fc47708de1afc59e4b1b96263c143098b5496272cd4183874320862d523a1c3632292300c1cc46bf93022d320bac4971d79057e0ba815f112e04845898faf106e41f406b8e3f17121d0c3398617069e1afc73b93a308de198c5d846bf80ee2c6c35f8b268e873ebc41b8b9f055a1d0a5cfc89706da063c356943f106a38fc0348faf106e14dc09288db16360c240fc8f9708de19f417f8e41057e176c5f9807f04952e267d7883702422dd43098b810d7e2dfa589ca871626225c5538b8920862a925c4c8370c3e1f2c17f938514d52db60fc92e11f2e020c15f8b45840a46a49c34b13912e2a9c543861714d613ec3e5867d05fe0e5c3e28a590f7a0c240fc808325c61a5a56bc60326152a7603f82428d7f11bc9f787c31eda1a7429b86be952b0bfc1c54743a4d61f2a0afc17502422a540af88970f961f0c7b68fc306ae519c5df415f9fbe2a541b681a30ac61d0c0e7861f153a0c247cb92e102f205f415f807f02bd1d0e30f8a9d061207e4970808304861d0c0249386953b04941cb905315cd2a563098b7f112e410c5c0447f839e36a20bac12102ea0d8429b8613154a19cc9d98a95067e29ac23f8837177202b481f87c30a2a417223fd417151e109423f8aa71f7a2a7254ac3071cae0c0452c903f25761a74553417582ea20dc3099047030214dc3e587c31e8e2a5498c8617164d2a563e587c31e8e060430b85372632410c03b4a358c464be20bac30706ba071c0c094450a6e125c23f80690f961f0c7a3819d0336029c0a8813f02ea053c8f4446188c201a2488c049279d243e1b693d891b720d45934379815a065a090c90f16da04845a28379174e236c5d194190a2d243e5cf8a95037a2e7c54a8a35060e0d944878ba511b62e8c27d837902422e9c9f08d1f15ad243e4888b9f152a243c75c8b89060e236c5d18a3502422d14731883708ee417c589834512d9398e5cf925b15292e7e46d8ba306f22e9c0908b4520ee28d2090cea902422e7c5b641219d523ac446d8ba309f628d475988371cc61f0c7a394191d52060418381209d673acc5b68379174e236c5d1835d060e3adc8218ba49d6f3acc5b683411a892e7e5cf8eb09d673aa45cf944b15293ac67bc8a948243506c0904ea99d622db417f8eb116da2e7c54a8379174e236c5d18a3509f61f2c7e1907b0f9a3aa45d2877b106e20d496d8b129d630de45d38eb1174a1a7446d903f17453ac61838c0322910de67588a9506f245ac5b64eb19d623cb45d24eb191b62e8c44b8f671689236e46d8b6d1d230d8ca324ced8c8212025cfca3511b62e8c1bc9053174d0de646d8ba30d0e3f7c5d28bb91f22404c1bc869b217a2d1246dc8db22c62e9a46dc8db174a3ac40e488371d222a542838ced173e2d12676ce91152a0d5c7588a35039220dc1b686b90c2a0b8406880ad19d93ac62838eb121022e92758ce9101be2a52748c911121e00f45b68f55174a26d446d8ba6807b06fc28394791f6a00f48fa4e3d830e3a442a18b1d21292e7e57884870cfa43f45cf48db86fe38f45a2835511b63ac441b8a951d661c3c5d14e3d9d662e8c4f18a95146a037c0e48e3d106d3ace7598a951e0a28d2759c5351d622d147d78e3f106e2e7ca0387c31eda40da758c37706aa236c18a883691b7236c8678ba291b748343528911121e236c54a93bf09aa4ec41578f47057a2b5c97a867b0fba042c8c68a349d530d541ab8b451f5e2a521e7d361079e3aa2752d43b093e20dc6b79259154d3a8e052832a9d330c9c19280a50a593a569418437100d3a4e6668289013d376e31c8dda9d1700fc9894e7d961a467273cc4712475398ea0c85669c8b0dcc7224e5381ee122c1bb8e458c8247ca721c50302d63a9a71ac5031c4b12a48f79084983f307c7218ddd1c430b5c7284d718b0e35c2707cdb905b6348a60fcc1f1bce0b447304e03842a14a26ffc449081137f6004801301a537ee02985c523a1) (q (ReplayFast.packedGroup 6 0xd441bf83490a8a06944c3866309ce2b1418481f926623e5c72b815b0ae7195448344e78cc60abc1c587730eea15cc5ec87bd0e16054480b8b42834b06fc05091631502198c34f81530c6e02bc53886170e15066e2a1819b20922a02050c2ff0a8a156c254837f06da3cc483981a5061207e47cb8381069e0c8c190831f25f2028414f41a5a2c60dfc83988a30e763d2433181bf12e606044228f3106da150c594854509fe156c254897f09ce264412c935f0e521f9c8728691202e069410f89b301ae013c7f4829f04023c041dc81510ec10ee6594854525063c5448383b923f219545d14f499e62150c0df916306fe0abc83988a3015e3d240c0934b23813d261b68a5f0cc60c2497281f91f2e398432cc81f261a1962798c38b28d21dca784ce8523b52d0e7f78b429df736f48ad8efa9e0736f4781419b8302150c1c28a510ee61dd426684db1e8e1ef40cd86928c6f4b6c0568f088c6719f42a18f608bf33cc464544ed89da1a0c3194419869e39621eec19308323f3a0a4c31d0a4e13fc7a885450ab612a481d928d269e18dc1ee800900264c940a485f898af042c62b4f4586ae0bfc4118619229605443ba84cd1e2a1ef48304f3d8a863cec84a8a809e4b3cf49084987a2360d4c4c34383815e150479283829e7b3dec8ff473b83921cea4a3c4a91fde241c32a89469e6f14ac5f94f099e121dca793c41f1f9d3c963b987791e1b3d1c7864f1d8a8606041ab8f5b0d3a196c78a81511e6d3c363cb90f1032d3c2e0ad814e8337196ca21819a9e13150c7a38f6d28ba3d326cdc1f91f2e366c6454ac782ba0ddc5638b1a9e0b0ddc7324ac782ba056c0b38ac69b3709745334ac79b360804998455d8aba1a2456346b39c7e01a483e818f0a06398c0a782c717e5190e20c8fef0766123c0ad8f0a86eb063c3598375287e22043214b2396464b6a229c3cb08a5144e209851288a7188c2294d258b12166c6924d89912e4d9468d46e3868636521bec37d0c7e03d437142058612020c102446187460e942304d799af236241688d58956b2ad45754eff906e3ab406c4ef986da0bcc77c82bf247247a477f4f0380d2122c6f14eff86fe0bdc1798c1d04060d241608efa9df30db417b82f304060afc1608ef91df736f47bb4ef9825a47a40ae817a8a271194866442d81664f54a30851308593bde0ae82c69ddb45a48614eb79e8e3db47a791c09d6731bc9b04eb1855e2ba2749c18f06e63a4a754c0af17513a968968d691d5a3a743e181510a2a0e9c7b693c90d793a760578fe322593a4ea1f91229cc7056c0ae80fe9c7b147c0bf93d2930f1dcc1c247fba11e1fea273c2a915f6139a3cac0d9177513d627a8465130d04763ca811c9c0313340d244b792d625a405984b69b5b38049c34d4582a20faa69fc319063e0bca693c083270d34966de83a522ee01a25d8c0b3136d2ebe4fc89c8974f1b544e54ba582ae19a45d240ef8d3a03ba5d2cf39032d12de25b819697470cdc792833c973f2cac1548aea897f06041ab84bf05c119e674e87ac88f711ec33c4b9386f20b825a6c18f06e6465a593c0ff20f912e68d384b896472bec3b94b1f837e3f4a1c0ce6507023962589c2191d252bce343837b05ed258e01d94370199240648f851f1201244e35c89118c2a0b82434c5a104ba322a433c36d01064b9418481f909ca3e5c1218911270d189e0fc83090106092a248c3750fa10eae2488f0082bf0eac0af88d3148d057e0af81210a7e0eac31389db06c228444338869007a3ae45228a2b08e2349a313c8d30c4e0eac523904714921a744b186631225189e1d58a110756057c0908a470a7e45ac52483592162349440443ab91a60eac1b08af30c4e2a948239043154d2bce0af81210c4e134441b912d163e1f0a313c8d30c4e072c7fd943b0a3a147c24f883702be048405783ab233248524b1c35d28c9189e1d5836102be04842a08aa30302189c41b91c10e4a200c5dd9047177a4dec79d46278756071c4b143ab8c4e234c591815f02420eac53d8af316a6072ca1d849f090e20dc5a680af01ba33045938d0095e72d54579904316ad2bce0af8121084a2bca3f4d13521d244a21d5ce9117261b4c0af81210fd20eac41b80af231a1c6c7a392970f8644b455143ab97261b4c1d587e996262eea1d5c15f02421fa483b9417151e11c41d547e9954619f43f44b9382be04845c98507039615d4a1d851d0a3e121c8278ea517652e4e5c9883702be04848b58bbf177a13ec4274b93838e4f8c2128bbf1ece2ef25c4c30722912cf617d907a964f02548fb8104964706040c38a7a8ba302bc2e84afb9eda3d1c9c14af39d5a20da3e3c5430aaa198c9de415f919e1f1c210815f16a629143098af312c72eec9bd854306c22a8c1839047177a19f479d88010ffa1c8c3de941b1646155441b94171726069c4b14af38c260d8455181c7106e4dec579904717792bce3098bbb0a863cec40087230aaa185c591496395c64b849fa47c78f8e233e28381cb15f51f1e8b5842102be2ef43e383071f9206f40e38aa3106e498406b80dd22422eba443c26906991fa69bd8f5e8f8f10840af8a4522d62ef43e383070fd2503455147e98842057c8b58bbd148a1f1c1ac83631b591f1e0de8c0315462eec188c35921aa4a5c404871b0fee1d9471e403d860e0d94a22803c82bf) (ReplayFast.packedGroup 6 0x1ef48e086910e163fbc5cd84fd0bba1a4c575867b2121247605082ff16b60dfc5e083490a8640a472c880306121dec55a49119f5e028444b89111391246e41a8124922341f406b8e3f00d20284595893d176e20d45e0854322fe198c5de86b31cc61c2c75b84130ee61e74a2d8ab51d762e6a08ec0ad023a065a44ac1eb1db6140c3fd4831815a2ec240ec0d10a9634e226dcf1b0376136a3f7c16726711f9e4cc8b4f206a2d1a3c3c54b1f56225469586958d06251a2b7c48b130d154e1568a94897f121c3d144b786ee51149fd8d150aa512960fd8c8a892713dc33084b887e319cc1a48e768707299434940a181420dfc1c187f30a0e1c3c41b83f10a9225d47a885710242121c6b7891d12362e3c7ef84fd0cbe2eca1f8c0a107061fcc1bf870f106e0bfc1f8867d21b20d5c9b7861915722d543b8850d0dba4b5439384be87e3458c050867307061fcc17f8bbf01be198c1f8947109250fc605083830fe6198c9bc8b5707e219ec9728ae7055e405c2b78a948927198c05083830fe62e5c75d8ae7055e2a549af877287e3198c2a182ff09fa474a1c1c383014212942a48493096e0fc4a1684f70cce48944b244b79eaa1292249c4a50a921ae428383830142278c1f8942d15e2055c24c8615092612dc17044db939640a44ce44a581420e0c26d867306fe12940df89e326ed136e831911c894b0e0c05083f10a7a411480487ab0a2a1ff4813906312e10fc683188368707041c17f80a128e60e0c33e90dd024202bc1f886b912ea3d54547861505c2034496d8ce30eea0c243de81a714b10fc6a3980a105fe0e0c33e90dd024202bc9b7837f0ce60fc40df89e3069224bc5aa43f185fe19f486e93b3154a41ec67984fd1002200c54787230ef6065c54a8151055e3aec52c4383a8e60e0c1f884a509ee199ca029225015e3d5453b44a5870602847aa8fdf154d0fc6a3983830d720fc4a0280ad12210fc60508f55112e2a9a1c1c2ff01420dfc339838306920fc40ab86671a9a369c0b38e5687e30dfc1c183490142048405783f114f64ecc0a98aa487e3028433981bf1b4e198c4da8bbe87070e0c29e9045201250143d58515015e1ff43859027163e2a621c1c0a113c640ec55341df89261e8a0a4d2df163502860a48f4503be052441880a126de1cec7aa896483bf02844ba814926de0bfc41880a109fe151483993710ae23d5453c846314ee29d42a080af09fa43ac32d91550fce3c343f74149814225d40508fdf06fe052438782ff1062028427f90730e1615041c189b3133a420427e83f102a2059c0b28f9f0e361c7c768875f0f7a3dac26d87e30cb60b8c34a81df0bb631fc126897e87e326cc9b889bf079a1c2c20984ff0a8a15c423184fd25063a9c1d3938712fe17743c34383a0e61c2c0a4818123821c6c768871f09c235bc17f8831014213fc2a2837f21024dc42b88b511722118c1c1881d130613f4157810f09b22b841f883ed061207e42ed83a7049605942604149829202842a28b93285a3f7c4b94149a6e220c405084ff0a8a41cc5c9857108c605245408aa10e16061c2a080af082612920a4c6a702912e4e2a2891e96370ddc58d4b03a1fe4a0a418c0a112ea41cc4f180a10d5a1ae42a2855b06fe1cec9b886150fc601a41708e35168602b4059883112d636247a28b0296871b2c6754a1f84c20ce24cbc355257d03a60dd80e88c5711a4a2745c78b8e18aa357cde30d5d263e4b48ebc930f040c72246e586f61b92246c92d091925b62348fd892d30e8c692491780562e5226ec12709b9092613e82489067169c41947f182be287a3cbc5031ded1d8623291268ebb0084a0546cd88d241aa34fc30712d919664578f128c6f169c36645558b6e245a26ac35909a9139e2a18554834b31449c0810f131d0286050910483371a2427640a1833602840df873b034a3d144b841a5833602840df81a51e8a4dbc53f41a581423d140cd81bf09fe0bfc0d2865b25463c540ae816502ce38a4157869f14b9069617f81a5033606fc1b682ff01420c7454984fd22aa1fc43bd8a95055e297418492e503f219647cb43b98a8a013c1b68b290ab6241c1dc868326463c020cdc0a11e4a3c740cd81bf0e76259434e854306fe0d2417f866320f63cec31b84fd1006298453a877b152a0abc52986170612415c72b419b81423c740df873b0a8a066c17f907b09fa3f9c4b4419b85fe066c78a8167132d066e27f8b29037e028478e869d0cfa2ae41a8854506fe196c99d911519e6200440187230ef60e2c1578aef240647e432a8651174605fc8e092e5247e185c52b40a1a2c606fc0508aad0e76272c1bf82ff03362d741a49379273a196c3b887731e2a3b447a3815102ca059c9f88197021232220cdd163014206fc55681810e7613fc0cd865b25463c540a8815d02ca059c2738aed0d3f07e44038f512136092a273c2ff13960abc1c587731e8e40845c986171759066e17f819b034b51c478a419b8142458c39d89cb033605440b28167034a2bb497281f9103e092a0d2c2ff055e0e2c3b987750eba1ef41718c7f0d21066e05091630e76272c1b682ff12862ca42a2837f2506241c1d386b50caa19445d182f925ca08045768f01055e0efc027838b11462e743bc854108e61e5a050c2ff014206fc39d9163033626744c38972833706fc05091630336)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x184477c86830ce106a617f8f30823b047402480a106fe041c0e7818b22c6037c050837f267a2f045ad87f3177a140c05087f3177a153417f818114a20e149bc84cd09b21dc43b987750cb63b447a384e1162e3ea40d491c1074e054438581971f4e043408483ed1735062e050804922c62aaa08ec04901420dfc08381cf0316047444b80a105fe0e0c15782ad15d62cac18486e287070bfc0c0838b0ee63d1c8e081a18c261c2a08ec0a1009204720c5c8971556037c5e0411d912e2aaa03fc0a11552198c1c1838b09fa1dcc0508aa90cc6150c75a9045154602845548a9117b23adc0a88fef152d012608e818b034201243e587c50f7a14dc28b84fb00fe12ac33e837713f20c240fc8f9705ee4cc417f90dd09ca052c8aa88370cb60eda255c4fb0a6e145c02481a100fe1f2c3e287bd0cfa12ac1bb89f9060620a48aa81a70cb6209c4ca407f9e3606ec03f899a83433b1c3e581a100921f143de85370a2e13ec2558377061207e417b93310d061a24006802105fe51140fc84fb0cfa1a5c2ed9153260a079443444ab8cfa226c44c82ff21ba455455f865b0a062b1c1dbc54d1f510686024837f0a6e145c27d83491d8e230c561807f85fe41ea024c373031e01fc356943f00923ebc3e587c50f7a13ec33e82ff22aa196c86e8983106d01fe02487cb0f8a1ef43e18f6d09f6068417f8f790cfa1a5c2ed81f90fde01fa0d0c2ff014238fc034907d1f5e063c33e91550cb6447428184d31e16210c4be8841034e236473189b11d420edc2624049809220d413a87cb0f9a1dec91f8a94809338fc03483731ef2063c0d08309288a07e403f8f9702ca052c121804911b1068633e8ec71c7e01a483e87cb0f8a1ef427d81a111560bfc86e915515ca196c2818e630d6613144978ada834312ac3e5418b823a0bfc264826913f20ddc050837f2036062c18481f9083209d41a381a12662308466f427586ee0c247cb81f91c7e01fc15f86ad00d2135c749418b8cfa406c4fc83770142062c46a8ac111ae437426d8ac716a5062e33e84c913f20ddc050818f1c7e41f40c580d70d5a50fc13a897b15be437415692db15c61ddc3598711206a2b6213ac6ad1c7e01a44fc80a105520e2c3ba87bd04ea43740d38837135e3c2c2a6804f1d2509d6154838b0ee61d4405682a903c209d2264c2ff13f20ddc33e80a12036132457a88d711aa43745a98ac709b62b0418481f91d760bdc59f84fd20f64c9c5ac44db814243745a98999055e0e2c3b987750eee3d1c3de8711034e2cfc7f78b47238205fc0dc80d702061f9a264c377031e38fc03484c9061207e403f8f97288a0afc46c84d780922a72264c37f1236062e83e80d71c7e27e4050818b09920e2c26d906d106e0abc57144c981424dec3b9877509ae3db43de842119e6455427b879483173de40c7837703161674a22943f02ce1474483418b8a0641f407d80d71c7e01a40c789f906ee1584050837f0d66398c40a818b0a3a2e8c15e84d70716136c34e84c912f6409c33187fd0ebe1ef49c582de89931a7405082af15be2b64813907b0fee132475944db9d62271a26bc0a1102a1dcc3bb8f471eda1c4426b84db204e271a26dc0a1102a409c5748bb511122ea226bc8150a2a1a740ce8ea9138d062e0348ea10b0e163c2ca8f26823b062c26b9163072e09a408e87cb0f8a1ef43e18eb509f6136c349830903f20ddc4fc82f709ca19ec17f90450d2e20dc2ed8ca522a51a4e4bf87a91f85136e3e587c31eda14dc1bf84db1f5e3cd44bf411d8f961f3438a877b0f863d1c29b8c47055a4c649d3846f08ee0e2c0bf835105f606e406b8103023a14245c844d78316458c0508baf055a02b408380a1127e24f4134837f05fe50145de850309ae15346528693068e1b3466f8cc30612078457546cd8ac2308440e91ef1e6d1a4e050893f127a063c71f907d0d663c2c5db80d70e162364366804f079a2e6a26bc0a1015a50145de82ff127a2f04591891d0d661c2a0c5c911108a3cb442289f9031618544c8418b908a135c1bb87cb0f863ad42b088db061207e47cb9445266213a417b80210316052c272867b0d121a4c0c38ead0e16261c4b98bf91a22299a349c7cb0f8a1ef43e18eb509f60bfc822869316ae196c4b948db9d8e1f2c3e6877b0f863ad47a38537158a411454a81871f3e462457381151d5a0544281854d09821c2c41083a71fde2b844538ad4908b458c1bf84d70f961f0c7b685370692136c763884511870c248024845958a4f0457644d78f961f0c75a837f1c7e41f444b806909ae20d409288c300fe411473188da89af41f406b88971c7e27e43e587c50f7a1f0463784fb124a272c42289bf174e3f6c41b84d70d66428c3854925912e41f406b8e3f00d20ddc3e587c50f7a1f0c7b68eb50f8231bc76389250612511403f81511cc635a44c3d04501b101fe1bb8309288a4b942728e3f00d2063c0a7817b00fe2fca492c4fb15da2b849aa8fdb08de4432413c509104e1f2c3e18eb51e8e14dc82288370a9a38f47d4804f1249260e71f806920fa140c2a68e631f5125ce7d584c50e1624be1d38e9c9223458c48880a1165602844fc89c906ee2d6c0c3893f127a40245de8ac70a0624742a68bf91f5219ac4978ab50612366a497c91d01422d6c0c39009177a140c2a68fa90cb60bfc3b987751e8e) (ReplayFast.packedGroup 6 0x62e28189071f521a0c32a82f2813b0da41839259238e06f4a22851f0206347c050806902be0274278818b17822ba433e830121b9062e8ba941516b5060e1b48305266501560248a8900922cdc4fc89a7030e0d2447988ef1706198c22883f11cee20045638723238201545b7414986ee401c0a440558a060ddc2b0854b1a56208434a4007829e001c19f80551556062c5544055829e0d84003c04917062e140248a891c7e2ddc83e80d713f2269c0c788f311da23bc478830d0cc618cc8bf8cf306b62df43fb88010eda1acc7858c6f0e461c4c5b78bf3015e47042349361004a047c0c1818500aa001a0a7c14f1d22064a0d9c1b31e790686804815e832701240b18a7315162a3428384510c6620041a887af208a2a1c2a2857500922a2c539845110021ebc8228a870a8a2a343fb8f7b21ae188c33187230a0e0d242ad81c91f1a054c4b38151014e02bc78a8915150a1a0c32a82c725ea251c17c93db051a1da20b1c3771201053e0b1814e831719f434e836d04b20ccc160830d009218cc331835b19e61dac3fb8ee51ef61b5c63592031c25058e0e58161860e506a0a7c36d0092278c5458a8d10fe1a7433e866319e61fdc40087fd1ef61ebc3af87bd0dae41143118a8725f207e41018a550602069c3488a8309320ee4769815102ce059463f82e2823b0da408181b68143140c94f809c807b072c1838365007a2ca43ae407f8d12262a025c34f1b51012608e807f0f961f343bd87c31d6a0124050837f1f864114025939d22e60d5c0a8814f2576062c5ab414f80fe012c7e18351023a0dfc0a7901502c20fd20a7d16306fe04741a4807f1f86012c1ab87cb0f9a1dec9ce8a9505fe1f143de83f516ba3c6c72c866302da2464348404b80fe1f2c7e183510f863ad48228f6d1e8e1f047bd8537009202841bf804b24224f047cf8151029e4054553818b02c5053e8b18aac809701fc3e58fc306a21f0c75a904505fe04743e287bd1e8e1f047bd84fb009229ec281814f202a2a0433e91550d2e196c2ed8b171fda012c0a8815b1e5e1b5c311819314a60c249b48d1e8327012408e887b10fa01fc3e587cd0ef62a547e18351072e0abc530896523d2096a0a7c2ff023a01fc27d804914fe41ec81f93ad1501047608e807f22e605443f98181009202841bf814f0316219c77f418b8612140c6d6902e829f053c44b811d00fe1f2c3e18f4703023f0c1ab837f0c2a04949db81a0829f225c08e807f22e6054417f804901420dfc0a7830925c2349c0c5414f80fe04748b98fc306ae02841bf81930f961f0c3e6877b152a0bfc7b68049040a01840a78419069e05b464a838b28ce2bb21c5c7cb0f9a1dec54a82ff0f8a1ef41cb822b265e01da0c9c1dd03ae250c99d83ad0cc639420a7c07f06fe047405080490f961f343bd8a951f860d5c102806105fe45cc0a887c3071605c40a78351076e134c0c9865b26be2bb21dbc3b70b123c0a1dbc3bb05ce0eda1ddc2590c22322a1dbc6e715ed064e3e58fc306a21f143de87c306fe166c34186b50582134c5d182f90cb619cc28f819304024d7c80b84c100460eec5ce438b9cb20a0c1c1c677057f48144d6420586fe073c06f8aed055e272a0d4c30906da2db208ec89700fe1f2c7e1835105fe04743e287bd09f60124050837f03520c2497292e103f23e5c33d82bf0d2e176c30a91530c4e092c01f8ca5039e2c920d4c11d00fe1f2c3e6877b152a3f0c1a887c31d6a411417f87c50f7a3d1c27d804906fe06a48aa865b09a6185491f8125072e21e443b8a5912c2140c7858fed162e05440ae819723d202cc77d83bd14ad06a608e807f00920dfc0b1ca5f02c30e5c30a8124823b225c03f87cb0f9a1dec54a82ff00921f143de84fb0142047433e915520f61a5c32d85db09a605843138a5d00fe1f2c3e287bd009222444478397034e01dc549849d0bc22bda0b0c37f039e25c46ce82af0612297208ec07f0f961f0c7b6804928ce2ab203fc07f023a0bfc0d48357030219f40508ab9070a4b6463181550a1a1a8c35087710ee613340b0816302a2196c36e92d51e8e3eec2e1819d0b4600bc0478fed0fe6249c494858083530d5c86c8181014224d449c87f32296208c0aa8bbb099a054432d85030cbe3eac5d4407f823a012405081a90142012417f811d0cfa4374551850300fe2234445837f03f20c24785818b01062d120c5c1cf1b3901fe050804914b60c0c08e867d21ba2a8c0c5807e83534dbc53e418b8a06296c30a8a6d194a0aa4685407f860619f40508aa90a861a7483d8663204e13f43fb87fd15223dec3de90d70d22188c2ed807f0f3625ba03fc303055e01fa08ec1a91fbe062c0d4811d014227241c180a103022f0c041830903f2092c2f48b9b09fa090c49e893f0bb60dfc281854d1a4e482c17f815b040a4cf47dd4383814227241c180a10c2a2e7a1c1c37f00c202840c08bc301422bac181838b0eea1ef43b98f470a0615341c186910cb629a47d4438381422bac49e85dd1736030c38593b70c2a2caa0d4d163023a0124050837f15562f044e48ecd01be198c17f8351267a06a41c18e591cee0c240b68aeb173e325412c821d288e37ba1c1c0a117820dfc0d4917f177a0bfc331893f127a0d3c1c1816d06120dfc1a780a117820bfc3318aeb20661a44115821f050631da1c1c5031cc2)) (q (ReplayFast.packedGroup 6 0x1e14780802304c60cf415e82df05ba196c0a88fec818701245b780b3037601240c980c316f906ce024869d28c2200439189f9179e2a220d0c007013a01240258b6f016609a406881a1039e33020d0c0070096027402481a116fa01245b780b3280906860d0809d0096001c1348503194a06cc13480d100922dbc059834719860784567830919be0b2416a82d719b632ac78c844c83670274003804b034209a4068804916de02cc4778b431305068600382690096034404e804916de02cca3a419382ae14f402490450f621c947bc819f030e2cda061c04911e623bc0a4404b8c260274024803d1706064c54481810716027402488ef0096030c5b2854b03262a240c0803d00920fb45c1404b813a064c0038269039e012a0c9c03d013a01245c1800703262df40ab91751036132c3fb88011ef61c8c8578351062a0de44d34193813a01245c188f311de00f40d0819301d1068604e8007007a01244d380ad0f2e140c2b08269069e2e0c675881d116614ac0dc819386a218ca04ec03d000e064c0d0922d119e1a140d982690ce602749d98a99039a02cc0688cfa83671a141cb815e8327001c0d9831103be064c25f87f3009213240908d6f16e9064e1349105100e1cec58783b70325077e0ef83108957052c90f43118e1e09a41a7947301a20edc67541b3807a001c28381b3062212ac84043b780920eda255c049037e07244b38c83150d0c460d9826900920d3c96886730622369a226c2690092034467483b7815a02cc4d04311809206fc545917f150d06ce8828269009206fc0e48967015a06cc0ef920f009209a42838967015a156c1a386ad103a064a0d9c0490a8a0d3c54585430d3a18cc33181530d7a0d4453988010e46065c0ce815102fe135c4838f150ca60cda0c9c4ff244e25d45a18bd2807b001c01e831100922e144698049170a001c5e08663032606cc4e483b702be41143d587fd0d750ede2818bc10cc601245c2800704d2113482a83b6889b01245c285031782198c49e80c3076f2e6c819901727ea2baa0c9cbc10cc6150c0248b850302001c0e389c903264c62032c16500c90c461db8310877309a408380ad24290ede91686850ce6057c0e581570cce0edc0af866707710ede1348107015a348465f8c21243d0c46283870f076e0c4220bc31f1f2d0ede02489ab076e1e8a188c0490e1e26ac5c381b38cc6139c0c9c72510061aea01ec007007a01245c28aab06c22d6c0c9815f02ae2e2c4698bc08327001c01e8049170a2aac49f893d0a0605360de8fb8807b064c0a6831102be48b40d9803d155906ce916866702ae00f40d943f195f248720c9c14d245a064c188815f02ae141c1b084f71c1214546a38f5115350c46342814c83270d84556414d80922a3402489e31676061c0df88fb11f251b45b98d4702922e02003c1930622001c0a68b2b09a20c1c0c0898d2012057c46980770cc633cc1de88010a961c8c8e08b14829b064c00383f103260c4400384e5060e234c0a643bb8cfa271c2268998829b053433e8503068a071ca0b93f5205e05441dd92970fd61f945cc81a715d10eee5ac8ac107762cfa1a2c67d03020d141ac87dd118218cc06b84bd138e205487e912117690d164cc8b590a861a7433186bd077a20042a5872323822d1a0a6cb5b09e20d14255814d06a20e520a6c54d068a24fc49e850306c607e46268c331f2e01fc998920b03ca0b0c0ad814d0d5616847f684c11d76363c20b90a8895712ac57544f19782198c22888010e462f040c083eb02a240bc0e389c923822eac2a584ed86c6062a272c4db0325135e28184d689b70cfc5c444d78ae63ea20c9c311032512ae1808e588327001c02484c3032612aa1c5c38b16f912ae0248b8300922e1434e81810c66198c33e8351267a33cc3fb82591da23dec36b86230cca0a8406b81f909562b3a188c913062112f686a880b0f7a20247a3818121162c747cf82cb21c910662548f0887e31fcc0af439782ae14f42494311800e0e5c18843b9860e072c8819191039a26cc6c391bf13750e5e00381a183021a140d043118092130c1dc81810a0e0c4438789a920122dfc40380491ea2121c5b88d6f16f10c46024839706224b441f843f582ae124a1cbc50700923d441cb92d119e6200439187af09ae060420c43978a0e3d440c08545097a3f9c1f683f48623012439d83970622264a1cbc545030201241cb866307da33cc597880109321c8c76991c116620604024867d0cc60ef41f68f5f02ce3fbc59744d7a08a13263878836897b0604024873b0c66198c1a88cf30fee3b447bd90d70c46199497c80d703f225dc255ce0127c110668e084bd02410fd60248b5f0cc63ce48e043ed877a13f459e43bd8a8618cc331835119e6062c40081511f0d0eee27e93e08773141c0248b870e1e26ac8bf8b81100e0ede0248f51090e228c6b78b7a872f4a5c8ff438b8cd23ce425e43699d7e287a102c68305823f02003c00711a6001c0c9c04914c5053e765901680ab120c27692fc800f012400384c300aa29b4077c361069a1a7a02ac00700ee012426181cb161203bc342805481df0124261809d93c600f202aca7101de29aa003c14f000e015404e8aa9155629f40c3863308a20d4440083070e461ebc822815f032640bc0c581c70a9625bc8e08a96832729f455486631a89) (ReplayFast.packedGroup 6 0x67c068805b129a08be6f48c6d007e4fda02dc19f01a233ac07180671c6200640c1810b1ce236a4687856d00b61264243891f02ca041441d82631b6227fc4fe89fb09ea28020cfc0e31c6200641868269045e25540cf8fe709321514738825f19d6376413f8d0f0cf238544ab919d088e1d1c73a87550c8e0a1412b82b484bf108c1408e6c833f08bc13480e31c620064186819f19d6376401d89631a1e0334103825f1cfa38520cfc22f12aa038c00c819f04a309640538251051200cc9288e6c845f038c7188019030639c424c848705be33ac6ec803b1a1e25646d48afd02ca39b4345822f01ba28cc51e83a914510b7e71881831ce2126413480e30032029c0858d0f00b6096470a82890122192401f8e75011649bc10382330e96381437681f481c738c464a80e301a233ac08a8955129a37a463685bb0bee18844ba8953033e3b8416f40e3992a00641ad8ceb01c63f9c13f831281c709a47188019061a0df4687810f00a240ec12c895f1c2a4674049874d0e8e1c1c3aa80e3056e0d5c834437d9c620df42438019012a033400489e302090df64038e712256060c736895512a60ea441b435b992a38c400c8115068b009c128c269061a096470a809104a23b8c05a431386da47f2188c2e909dd067e403819f1ce10c0e047810901690b8e7798747233a09441298d0f000a15fc2f781f711fe39d214ed08f1cd9093e1ef84a083831d1c3be419f8846067a00cc24f003206fc6d440198032284c1278da9038228841be829c8033093c4ad8e31003236a40d881bd14420abc1c0830913e10066718895b10d621b41278d0f021e042c64a8ceb00760334a20801917e50b7e32682bc85bb492c70242bda83e39ca14eca4d06aa3c12127cb8905ba093c8b190630a0e0af40e68e6505be0b8c50b894f141a283c06e84690356343c3b8829d05220a5c1c3939b1cea385470282ad03ea1894773825285c7418c171936f12bd0b8e1718a3b26e628ca171c2e31ce21264181841301ba4fc4395872f0f422044866921114610c0e9b78a4285c711a40c193bf14850b7e24386411ce215c428d845d01ae38c40c1895f24c2253a15eca0912a2289433e90d5101e1cb489487dd143a035c2438eec849f0b745c48a2114260d4c0c4886b10da36a40e79163149a1a943b3867d09aa406c15e87dd0eca0bec18180d7062627c4127862703f249f42f382a30c6a221216ecb8913a627448b18273a6de27820c1c1190226046c0c142579ce6087c6f7422f93ae27541d489da83cf28ec1d48a3083bf3cac29641cd956228241ac8a248373254406e8a1c8367280c51b895b01a202c4675419fa71239b20c9c35512c9061629f90368187104c06141839a1e2abc675414d9dc649ba07ec0ad016626e2077c0611515030e2ac86eb0e521e747ea409d9afa32e41388d5c809747640c1403d84263702003c00709a2012a003c04b11a6012c04e803d000e030c07780fd029a0ee44e3414d8d3a06043e389b728c2351c400815f0e460c1c2af902e81fb027400380c3009603f40a68aa881fb00f434e809d01de2054003883104d20344061804b029a03f44b7414d860e09a41b0836502030d341c940fd860e09a454b866328c203f440083010e461ebc52d9045226e057c548902f08e605441f840fd99c2155466f40ef8186012c04e803d000e03bc4e386330cc60d4467987f710021ff47bd87af0ebe435c822862302be03f41dd8307205e0544080897b1f2e07e49ab83928203078418082e281fb012c04e80ef007a271c3318cf310021ebc822815f0a0620fc41e814d12dd03be061804b013a00f4003826901fa03bc55481812012057c18383450a9606841ae893712760404574807f0d82454c34185e7274104060f082ab1ab103be13480ee81fb001c061803d0f8e150c003804b013a00f407e83f502bd03f618380ad0a061414817815101fa0c1c319866306a2240ca22814d14f903f6183902f02a2150c0568049061a0d84319866319e61fdc40087ff1ef61c8c3a990d7033e05fc0c2835b0ed63b94311888b06ba0c346c08393153e189412b80fd14b63e5c0fc935681fb07841558272818702740c98815000e00f402580c3030220c40ce8725100603f442189c681fb027440a8181033a1c7c3de803d0e364a5c02580070f8e2ea45ac90091ade19f40af8bb50a0612a42ae8f0b060e0d7449b893b0c8206cc28d851f25822e640d38ae91f2e07e484982a101fa040418f80231f9a079c54e41b3860e09a40d94193800e00f404e804b018606040c989c720120c1c0af854b0779064e003804b015a064ca02815e8327001c01e809d0096030c134854b03260c1c1a2835d0367062c0b281a1036649d457441b383c20aac6e941a18a06065e8478d128327001c3e3803c82a71a242a740c3837a25bc55480ad0a861a745d2815f0a06030c54b93d5085a2bec57c83a70e8a118c239846915222a7c1e88eaf0bd2101c2ed8a5b00ce078418082ab045d030e13481bd12de02b40de8aa90a8618cc331940506a233cc0a9815f100229f43cb854b0e4606740cb817f02a2135c48387bf0d6a0cdc1c889ac8097027401e80070092012c5b781a101862a240c0804903662e0c47988ef0cfa40249db8b7d0e361c7c2a692970ebe1ef459b8f0b0d5a0db40d48acf03c20c040d38b65009e))) (q (q (ReplayFast.packedGroup 6 0x97e64a83b9028a0aec1ef8def1c620c0c7398409008e097c134906f1bc9097e10e802b04be245a181c2bb1ce238c46f7821d00320c0c1348de51b7636646fe8cad0132008c0238f3319260df64f5846713d90c0e08383ed1bdd097e39b86f704bd0aee1ef81071c6237bc10e802b057633ac63681d31cda0fe473985a710660df439b86ff070d0aee7188def043a00ac0958d0f11621bc437986f91de61ccc3dd864d1ce6169c48b88cb24da0fc46f241458772041c64a8e311bde08741818e71028a33ac636813d057639cc1f4883300ea1cda15dcc6d19d6041c7188def043a0aec1eac0750eb60ad215dc5af020e0874015801908e211ac1f2886110c627ac05f89fd146639b438086050c2a03dc2f18fb30eb6455c51c89d71a9e0b6c15d8f71147505161818e71192a00641408a270f6e45bc1818e71192a0a0400c8a270f6e38c46f7821d13d20ee408386471cea05146f290f51e3d051616f8e6d043a27ec0e8814517fd0c0e1dc8c951c6237bc01583d519d631b43268e73060620ca1eac10705be04ac687864d07ea39ca1dccc951c6237bc10e83d519d631b408a894d1296135c1ef81d31cda0ee473880750e6e20cc2f48e7287730f7c1fc83b889af00644aa853312a611c427c8e710aca1f0c32686150f263db4739895d07ce25121eacdef1c62325400c80d104d20f541ef84d71ce2060c4aa846712ae0f441f68dfe89af37bc718864d077339cc1dc891687ab38c464a83d51ce2060c140895287ab19341ea8e7286071cdc38083031a1e04c46d4425f9162097a26ace311c2a37949334003a4de000c63944c984fe385413483ff1cda1324265c6471ce9132661b8c3b09920f7c1fb84030996086c1048e5905da3812265d1b309121ccc23a8f20899300ec25e82070412022c02e8e04897b46cc3988ef30e8e50cc78b8e051a1e08e4963445b9bde38c401d8563026a12f4981845a897b158c09a827f08b738541cb844d8c9a39cc2d3821f089a0f7c1fd926d1cda1f5439991b2889b1934739821f094231742228e6d1d1e470c8d9442d992a39b4a0f8407805a169445891cf24d90fd66f785a7192a0144718821d005639b4a0f88b117fe1bc437c8de51de61eec465926d07e338141478e7487db0f7c10e802b0c8e17a473a809f04fe385492782b5000a49720a2c731000a09fc3a381448773169c10e83b887ab37bc2d38c951c62087401586491cea0b7c736941f24da1f4c3ea87d91de61ccc37b81d1116237941ea8d0e87c336ac2e485c687ab36ac1dec28d1c09095615a87590eaa1f5c3a382550afa15fc2ef4075804e1c0437b807501690ec6013830326a622c21c3c6f7016a001403541d59c2a075404883870a66192473a85ef0b8649bc314874b0fae1e043e7926d076219fc114865d2345016e7188ceb1ce204641de82691bd2304c739864f00b60a540478d0e877b108c08c8033071602fc2be85a50df639cc3a38e47248a38521ddc833043e0ee639c87bb24da0e5e3248e74871700cc08c842322a202fa1c3c0331dbe0eba1bec22b0fae1bd4936806b116239d41adc053068b23fc68741d399d638c408a80331bde31b410e81d117fe1cdc0029272828b49bc70a4057811e232c02b88a880b3074c1cf84f907c20ea43d98059028a1ba20fdc03304ae07ec37f86fb0f021d1c1a28e730b4a0f8c1d743458c8e391c73a833b9c2a024493743139bde07444198207041239cc70285af277508be9378e7483f7046412b80be836704e46d44075800a224a02fc22b022a2f1c70a802707ce16949368dfb0fb2381437b9409051a343a02dc3e30846169492b40198032016c0fd886d10d606cc718805f045e021c03a807d024e27c478085ff1bde087c73985e50c8e1212117c05b00be127471881b303f621ac4368019192a08bc2f48f330c9e0f242dc8047089217c41e983d50b423afc78086a90c4209fc06082c5067508be4f885ff043a37ba02fc1b303f621ac51b886d00b60064516822f026a049c01d8e712592376c57e8e6d07c639cc2d786471d7e1f6c357805f1b3209fc57b82c508b50b7e2dc90fa845f325402d81b303f628b4117828187d20f9473985b31cd9097e6878251825236a2117c0e31ce106ce0fd8a3700b633ac0d9822f010e27c4718849d1ce2108c73683ff1ce6087c39f8dee845f06cc67581fb146e016c0838019093a39c42118e6d045e280c8478c6c845f0d1464a41b399d607ec0d98251045e280a128c05b03f628dc12b8e71020e094400c42578846317473641b383f628b464a81b3140631b47708e6d283e0f94739864d1ce107ee831805a8383070437d41b386b633aa0cfc1331b51038e09b8da880b70064718805b12b6060c73880e319d6067c6ec8d0f1b5206cc2418a3f01ba27741b981bd0fa106ce250816d1c7e457c0e7419f81c633ac718805b12b6060c73881b310d628dc4368019192a043c6878095242603347368009008601146f7821d13e2067c51684830bd204141238b4d03f6184475f419f87522914281938681c738c402d895b030639c40d98269146e006408a80a9192a36a407183df07f6100412c8e6d1ce6192470a85a51cea49bc0b685c30e9639643eb82290bbd038e718805b12b628dc05481831ce206cc13480190942193432484451ce639d412c8e1524de29bc747405b81c6) (ReplayFast.packedGroup 6 0x1212018c0051ce238c473a802d003210840198e05041200c4675843f00b239b470a848907be12f2018c0310232233405f405984fe027c148824100b100ce0028de31cea00b400c8421186e30ec1468e15006633ac018805e806708e40ec92c707ee100c27786030d064e7a002c02d000a00fc38e8397000a16ec016803f003210ec67584351cda00cc21c842f1c62108461b8c3b00be38542fb827b03da081c11d80590656099c148808d1a1e042c05c405f8122053405e4005803210ec67584351cda00cc71884211bde31b42d680050dfe1cd43c09237062500160028e75003210ec6368ceb086a39b40198e3108423c1c05e8d0f0122017a002c019087631b46f78ceb086a39b40198e31084201d4739821f1066170c39887371de61c0478380bd1a1e00140488e1503ee0ef203ac019087631b46f78ceb086a39b4019802d1c62108420083130e621cdc77987011e0e02f46878005012238541468e05041249a2037c7010175017e14a8e1480af04640188ee9106500b671880190842325402b80a900be39c408d802d19d636c40378e7304560fa403a8d0f051a103c7024075804e023ca049353016d01be64a80191c62015c054826900be39c40168ceb004e36c408d8421100a3814029821300de39d414a8d0f011e02dc06786fe80df084c0298019005a33ac013811b084236ac39e87411de61bf437b8755016e224c15c808f07ca343c73682911db208f41c0402d8236108421f85ff1cda081c1f2802d00de39ca02fc397003210ec67584351cda017c03a40a980ae32547188019084202a4738811b01c633ac01380bf0dfe1bec37686f50e8e03b40a28e7304560fa444983b106b5051600c80571c62325405480e319d6009c2108e71023602fc37f86ed0df61d1c32380ed99d632547188e751b56381419d8e751c623254738811b04f60a34687813d082a111c4c440e3992a02a4738811b0032108421f82850bfe39b41f2802d081227ea016c02d040e08d4702805300d61bc43798ef30efe0ebc2bd81f6815300642108435087639b4675802d022a02fc37f878123da01d63268e7280b7450c93640599c620e041ca84c280af32547188019084237bc015821d00ae33ac6368115017e1c043ad88b680af38c46f7821d0056108421d843f1ce239b408d85ad07ca12241d78de50f061be4458806b1a1e014c1de401980ea006471880e30b7600fc02d80571ce2060c054805903da021c4aa84670c9e19044ab405981c6016402b807501520f7c6758e3100b639cc7388183007e09a413d8e150122095410393da8153016467580571ce2016c73980e300ea3b8412b8e6d07c6289a02cc05700b6038c03a82850bfe074c04380d080af016c739807501c600fc2dd92511cda169402b83df00b219240f68e75040e08cc2e185df1c0a1f4c77981f480b3015c1ef807501c6494473680ed19d600cc02d8e730b4a0e7c2318e31003209a413d81d480af01d40d980e30b7605143248e751c6201d401f81ed0466381402d8e730476081c0768ceb0032158c250844500b22f1c02b8e151a1e2814148838112a1016600c8563094201d4071803f0b7605140f682331c0a08ec0768ceb24a239b402d8e731c6230dc61a8c391876042c6d48d0f08aa05bc0b28d4f09de19ec02c8db101620ab45028a1a80b300cc4fd89fd27ca02a402c87c0828b01d407180ed19d609ec70a809104d24944736803300b639cc00c85630c9239d4937874d0e9e1c043b781451d1e041c22284a081db0a1409a80d080b7038c718807518260ffc13482851cda33ac3268e7100b60f7c0fd40e39c6201d46f780e31ce203b46758c6d0062067c73683ff18ba39cc1ef8833043e478c39b87391cea1c043dd8f07041e0d120cfcdef0062060c2d68423071602fc1ef86ff0e6a0c4a076ce3101c639c40c18def00ea00646ec803b1a1e067c73985a7043e074c1ef81e301a2034c04380ed06f9078e134827f1c2a024c15a87590eaa1f5c3a388bd0bbd074e7388e7300ea006462e8e6d07c6289c8b787b6833f01d40718e711bde38c400c819f09920342071cdef1c6201d400c845b19d6038c1ef84011ce6169c1dd40e39bde006403a845b19d600c46368e310ac6317473683130e6e1ccc32686490e021d5c7398e751e0e087c687812f089a38546d48291056605b41c04075992a0064718807501c633ac0e98e7103c608bc739840904560e8488985011ede10341e9829d0502097c2fb8db0853b078c1ef811504d20f52117cc9500ea038c67581d31ce2078c11785e9244108be64a807501c633ac7188115004e09a413d81451c2a1bec048874724de132a0f1cee11cda108c1f28a2683a73254718807501c633ac3268e7303a6192473a805f0539074e08a802704d209ec0a28e150df602443a38649045d0516134827b016a024470a40e380ea38c464a81e3050a01142ff8e15195a4324687814501c639c40e984090892444c1e98281057717c432742818b76075c6df862084bf27f423389fe83a7191c11a8e751c0a17bc22383e081c701d414280e301a1051603a8285008a034c04d80d1192a00640718e710502289c86387b680eb38c464a8c37187637bc10e83b9020e05141ef82bb1ce2097c6758c6d03a601d473687371066494c73985ab07fa0fcc73b85fb1a9e508416a83111cb1)) (q (ReplayFast.packedGroup 6 0x28aa12bd47304aa14e412b826789ee02fa12bc22f0435083e4ba82571fce126428d92c100922924527866128e61c2c5218469041d095e4ba83490092095c52389e321b2075212bd47304aa12644de867319da095c23486671d01095e02482252726276212ac0490a0e28e409080b30cc2124c00192b902a20bec76489d6846702c466c418983122822117c2ff06ae4e547ab4225948201245bc421b951601244ef420f8ce63a020fdc563000d02ce29d80b283ef01240df827313a107d60908add1401078e04489e683ab2a1c02489da83a701244e841b3932601244a7419f92ce01244a44193950601244ea4183933e01244a9416f830229ca0a6d4391b220b6c6ad414598be36141128d5881cb03944b341058e1e274a076d38f20fa188c85a40e786ae064a047c0070fe2000c04782fb227103961ac899281c714fc067c4fd017f1a7433e93511fb501ae035834e816f3de41a440b38a7e0482047c4f70cc214ec25c406f809243644a4406b8092277c1ab82ff070a1dc49eb87270db9016e08981191889016608b8ca28033286c4298a18800714ec33084f72099000600c8c95000201247188059000608741158def1ce617fc2e786470c9a33ac73a8e7100b601ac687828d1c2a36c42f78749248901ae2dd804900a2023c22380e50e121c0c3d28755056e02cc23c802b87be17aa001c0591c62006464a8001009200ac687829b1cea01ac0838115023633ac738843b0bfe03443268def04d209fc73985a700063852035c29b1cea38c40008049051a0a5c70a8395178e0ae41738ceb0eaa46b44e28de505c500ae02c8e31192a0004024810f00de39d407382b90eb21d5439a86f50e0601ac739842d261e02dc6f7802b122e22c408280be816f09ec76c406b80a216bc3268e71088e01ac07283df07ca023c7368ceb087e43ea037c10f00a2000402486490c8e39c473983e900d61bdc3ad82b880b338c464a80010092081c02c806f1cea02dc0838115023633ac738843b0b5203443268e6d04d209fc1428e730b4a38540018dee816f006402c8c95016e038c739406f80b20a6c00c4059840e38c400c8c9500020124687810f00b239cc0378e750c9e10b421a82b9019e1d6439a86f501da37bc0158833116233ac082c3df05bd03b602693f680df343c718810f00de0166103864700b239d2073ce311c2a13545e385ff19d5038e718822b00020124146829705720e543ac82310e6a37bc6f28916819f38c400080491c2a135404982b1046209a46d88b0f073501be7188e7304560004024828f00de37946f78ef5122d02de00c8237052e0e5202cc235046e0e5414584d48033381464a8001009238c410980b71ce6033c73a864f1b56016477982690eaa0ae408a8ceb1b52006458740cf9c0a325471880b71ce617141098053000201243248e71023614a468780cf01c502de10980010092191c3268e75016e39c2071cefd03ed033e14a8de5235a36c2035c89300d633ac01585ff1bdd02fe1348c9519d631b4a048ed9283d02de08d80b6815302a405f40b9817211c42338b60817b02f443540bf9cde323c1f38e66817b012447740bb81323fd202dc05b1902334c08b8e2c81732d942328b7680c71804800400385661d643aa87350e8e000a02bc2d51a9d00c602b8dcb1902089471740138062018c64040098012004c06540b79d0636aa031c0631c5902a60548e6907d23232054c3e307ca3242046c08d1bae0b2c694408d85920b5469d407583ba299a037c233046201ba031c1111a09016e031805a806f1e0401b406fa4f60e52031c11b022a3392018c031191e044c62a405f88f6138c8f0405d80c6041202dcc4b0232326a02cceef1b55015e02b8c71045637aa02bc21f043a324201cc3df078900ce1f384068063046c0878d0c805b076c75f85fc8033170c64a8421087e39b4a0f85a5117247b2002c05102220392000c019084238c401680051ce200c401c803f0b7600cc739805704d207b41038233047638140008e6d087e33ac6d88119052a343c4658ef30eaa0ae41498380800317142d283e30001015e71880051ce200cc7398039006200b400c842100ae33ac08c80591c2a024405d86fb0e021d1c3ad877d056a08541148e051cb20a6417389c480b316ec01f827b052a07b4687823305b9015e210843f0bfe39b410382330b4a0f8c70285c50003177c3e987d51de61dfc0fb8001075d00e601880051ce200646f780331ce600e46368de5051e0a5421f8e051a1e39b41f18636807337bc71880331ce6087c0028e710032108402b40338c8e00c60028e71005a00646f1803104d200cc609864e806709a473a8e31084230dc61d8def18da379421f8e6d007216b40198e73043e0f8c02d83ae806711042198f1f065600cc26e82a6806716bc0ed805d051a00ca018c0051cea00c432780051ce200b471880190842391c6098e15050a17bc675924502320244037874c806300147388e31003210846f780311ce6087c02bc05719d610fc4418e6c806337bc0028e711c6239d40188d0f022601649248e0480b300147388e311bde00c468781130b5e39d402c84d5054a086c1758e5880b300b402e81d91cea38c468780051ce2111c0898de3003210841458e65006633ac04780bb0df61c0438187b90eb6039c3168357056d00ce01d8f1f1e02) (q (ReplayFast.packedGroup 6 0xdf4024853702ea486c3e188c7077623242b08b2f08ee0e5c2548503075e184c59880af079619b4335855d23f2168420d80e71b1d0f2e2818fed162e05441d390e2875f01541be80490a6e05d490d8b2f08ee1f0c3c98b33075e2cc4057841308550ebe02a837d009214dc0ba8397118e0eec2a6867d165e2ccc23b88c9158e140c7d584c10cb60e9c1d791a2872f01541be80490a6e486c3e18eb5208a2cd20bac05506fa012446383bb0a6e264c1cf8397119206ec4638f850fea0bec281854d0cfa2cbc7298b33247a11ac0ba87c10f86468c5988e4318de1e4c32d8761074e2c5a1cfc39f1f5e0f1641b911d1ec90ef62ee8e40865b01541be856100920cb41de8b3b170e063c5dc87c31e8e0f142548503207e3cbc1c5869b06de05443c388a2878b0df402483bd170e45fc5c043bd865a0df42b080490772140c1dd818f20fa38fc06b80691cc6410c5bc87cb08de1f043e187cd18de1e4c38a83bd16ce3fbc5b880af21464dac08f83cb074e019c22b840b103e13121dec4a90a26490c5b884110a9634ac35a852c87770df402a804920862ce21dcc37d0092410c8be8b7e876701245ba80d9214a2d8a196c05506fa012419683b186fa01241cf8faf208626a21cfc37d00aa27e40d9438b8a6e3a92196c1ab167501d695b92e680ab061c1be8537009227e403a839f00aa20ac3e58ead0f860e2c4704055873e01d41be856113f20acc02a832d0f961f143de87c31e8e13ec0c385371e5a3ab402488a31f3e054475d8fed07622b22196c18700923ab4196405593f20df4024856100ea0e7c15989a1105a12a427d8509061a3fa47b389a915663cb402a89ab13464c1c3e28ac70f7a3aec7f689770763196c96542b38a12184c247854b07663e9c1598443116a185c40e407593f2061c1be804900ea20ac46e84771d5a417c470861709850ebe17d9219114d01d6024837d00ea14dc3e587c31e8e234426181871ece3ab430a80490986185c5b84075873e140c27d89f9061a0df429b804903061f2c7b387c30f8a26a47a387bd0a9a3cb47cf89ab02a219f44c28fa917f2069c1a8865b0cd625dc34783091f2e07e42ed807519160974850439f93f21f2c3e18eb5030e411477f439ba5fe4c6a1cbc49d131d0e2e7a380eb1fdd0e1e5e68e30870b38cc6c943819caa08a4716437d837a0d94803837d25be0d121bec1bd06ca06dc8ec8307288a03fa0f2c1e50b410d6e2548b8c868b45f40af433b81ea0dcc152410588ea04120bfccf919c61a3467d40e782fe3ab2071c50301c5039607380e485670e941594033845600ca195c04915610c4e00c839a83ab057c0ea42df887e0b7a188c59f12d10c0e00c940085c711a41e742dd84d232a215cc01b07b9096e230825a85671e5c32142b18612347a0bac96902e903fe081806901fd0a7635b914e85374c7c666429388e2267a070c35701c10a164ae89df05030d6433e87e125261f742998a4101ae09ce8908a3884df21b402488f284af27840248a8c84ab012450b423384d24c7c42f420f84d2304c42f84dd0c8e0a8a0fbc26f19a233d20faca8900922772070c77101c23b447bd850f0a1a4a520f1cb870092293a0dcc10312ad06ae7d789aa82ab14d43e441058a6602c431740cf88ee11d45af40b384e23592047c645268d00668b1801880df0edc261406b98ae313a00cc1fb00d648b4035868500d600640af906312be023c4ae406b803251cc0d5806f083a51cc00c81ab00de01ac39d80b3020a033c38789e0819f072424d8061019d01be4aa894912be25441ab867d00de0bfc4ae87a308c608bc55c8385106e145428685110ee605543c9865b084e4a8a0d5c019206251cc4aa895f1eaa0d244ae92bf06a23a32035c95d0e1e086a00cc0190d0a01aa047d4270a5e50ac249406b8032072c0af922d2749006603580190ac6001c5124019803207d404740e382ca3a9a047c01900d6141c84085490cfa041ca398563000e286c3f886d90cce023c1a18a090fba4a5c0dc87a70f5a4e6450c408f8fe251cc50d8107098603440588cfb12ea442450c401980d651cc00c8807220a158c0038a1b14461b6429f86631e761fdc6378499143244d42438a1c803351cc035808f0ac64b440038a1b14461fc429c91a70031023e03585070ac6001c51187f10006023c18081e280d701240718807220a118c0df806b13c207dc10781cd009218643b881ab26e2290a107c049220a51cc38585450a0e156c35683431c4a281c65280b105fe01246718ccb02da059c0f0938713e907de035804901c6201c88294730e1606fc4f084991462293c23185450a0e0bfc766866306a2121c52183cd226a053c3cf89f50ff20c240fc85db0fde062a035c0e300d607d618e94730d961f8a035c0e306920c7488281bf28e601ac0fa853f26fa033e02480cf13a907d60248a2713ae13f48d2406ba20a06fc03540e3809251cc10780e30e16292451881e703ea07dc50b80491eaa27848a38a4883ef11cc27b8343140e02c433390b7097e290a0fad4730e1601245188473149214e40f38a4f0cc21c5c2ee89f5061219cc5838e7e81c701240718f5503ea07dc9b78a1083ef141c840822f03ed07d635c8049020e51cc1a180d105c208cc0ea81f5225d08ce1568233009208bc4eb40e3869251cc12a820f13c6095c0248a4701c6) (ReplayFast.packedGroup 6 0x2b5c90186890aba082417b86b1087e2f42171d2031f4d0ac68218a06850b0bcc69f8323103a07da140cb1907162642139c5a100964e8413280d103ed08360ae93908097134402542098a9634620f2c537182d072e30f818b0c1106ae2a693408317006c00780cd263903ae4aa8055136d0286281873f24164c0468c404b91a6012a035cd0900d6043c08a8ca680970284025801921e5012e26d804b014203ac0d5818a836f0a1452741ab80de2854527867d03560d940de82b0835725740d589de8317001c525404b8096006487980a0829f310461e84b317c1012e025916b0315012e0a781bd036e053c1b2804b014106de0db814fa2d6053c4ee8a4d0cc6136c50990d526be20220a7c36322d6136c27d80a1060e511403f8bb90f821f140fc8f7b0f7a0bdc998867b0d0600840ba869d0dae198c311868f0542176c12e81e522a503ae95d80a18142072c075814f13e622b4455830715d201bc19f835d239a054c1608af6829f45ac0a7818b83160c1c1b1815322d6511419f8259239a001c8fe82c1068a4a7c57b414f86c65194075916b13e2410c4fa40eb97120cfc00c80a101d645ac0c581bd13ba053c4ef40eb81422e241c7833f060e45ac0c5801901d608345278359060224aa0dbc311060e0d8c0a99445040a2bda0d5c7e10fba14cc06b80dd04e505d67b38a1682c30c049ae414f9ece274208ec3011b8502860508161060e0d8c1c9801902ea01bc5608ae90cc60fac8bf815105010286183831302c20c1c0d586e506ca401c7c59445036e02840af811d06223ae40c580eb029e4f0c52683010005053e4ae8a2f1482199c0a740eb81d6284a0d5c36302c208240d54281a05e057a0d5c1ab06d60b8c4ef8a4b12ba0a04527427384e62902171c307041a27744f0867d0602381a106cf67149a0d641808e5a835705840d5820980de0dac00341ab94260dac075c30101d5069e8ee89ec831701bc003417593ca27cc7b389f0828b015400340eb942a370c50b40e79a6234dc10f8d5280eb051403a8c5b0456358201ec0eb01ce083401e4157993e32642598c5881d7039c63b820918f9039e642820d1ba501d60a2821f043a319a037c3450a0605d403a806f00aa055c54c81870a6e45ac5568ead0cfa25c4a0b93f5152629742388301077901d60ba818700de055c29b916b09f61f845d680e700ea272a073c06f02ae45ac0ba85370fc22eb427d834501d6505c7a380e70f863eb20bac06f00aa29fc0c0815716920d143e587c50f7a140c0c5941702e9062e756899a80df3d9c0c58055208601ba0c5cf67068a140c0ab830722d62ee43e18f4720863d045a5818b02a2071c817418b871626720abc1570f961f0c7a38363068a152c18393cb0315055e1a2854b00aa069c53f87cb0cc6410c3e18bd902ae2a020d3c0551ece0d142a585370a061f2c3e187c51e8e1ef47cf81511fde3eac549865b202e297418584ec82eb2d0421293f516ba2b0c33e81a682af05441838367031503ae0e3830701d640ba08fc433218103b60af805502ae3e249d987de81cf1f845ce40e386ba2702037d16b1501015602a8e3f22c6039c0838055031e038c281806f06fa158402488f9023e2dec3e5854d0d5a363c23787c10f8610446378793072e2da41598b73015e4dac1d384c102a22bfa073c05501c6140c254806f06fa158c02481ab06ea270c24889a91346035c5dc903f0f821444637938f08a64a3202ac05506fa012403791631675038e0718f2d00de0df4024917d1701038e08f80ab01ce047c3e587c118de0df402480e322fa03645ba8475082603b2071c0e701c6047e037837d009223e419640e780aa0df40248b390daa2cd2071c9c3078901be2b0853701ce063c037850901c6047c0ba86ad110215346c7804f08220b8c8968475015e1f0c3c98429074e13040ad8e9285c7039c03780e302ea22041be8049031e184c47085610a9a1ab42848d8f106a41f44c083731cc6029419c85551f5105d608f80e300de1424369837d00920cb447a8175071623820bad33b1f4d047e071806f01ce1b4c1be804902ea0cb42a6804f11023c2c0ba8b2681c7039c71f83b9073e01bc28480e706fa14dc02480e316ea0364237912d015e20d483e87c10f861f3426180d718de1e4c38a85d1023e0aac0338acd0bd20b8a071c39f1d121f0c07180e71e8e0df402488350986055c1bc40e389e61b4c1be8049065a45d447a406f81ce38fc1d7810701ce063c1be85610a6e0124034839b0ad21f043e18c6f0f260ec435683b30a0615346c78411106a41f41b984c301ae50fc0568e6309820e9c743861300de516c5af406f8ac20ecc1d7810701ce0df4024839b07621ab42a685030832158c250818f1b1e104429b85690f8a1ef43e1879316c22dac27c80af00de10a465e865b0cfa038c34783e719350ece1d7804906fa039c083839b0a6e15a483e80d70f8231bc84c83b2876314dc2b487c101ce1b4c1be8049065a0764472907d06e6035c318844f146a0d3a1d7c0e71c7e0eba037c0490796185403743af81ce0ec4356818f06fa158429b8049073e363c7d78411133e268c91e87c118de0e5e9cb907c82eb3ebc41540e780aa0df42b085370092231c46483bb0cfa05d4083921b0f86039c8be8b3505662cc423a80af0796196c8d18301157a2b1c75d40e780aa))))) (q (q (q (ReplayFast.packedGroup 6 0x1c402a84fb10b63a243e287bd011d071e353910b00d1070e40c8049105906f623e8442836f01a423e81978c82378a0aec27f20dd027ea118d66811f19f47ff4077811e01dc0038077009245ac261408f80ee01240db407780ee023c261815d139e0d5c1a9809f140d01de047807682fb0d7c1a6408f89a2023a03bc077140605f4047849f003239c20bec0771406023c0be89cf0386064458489ff08ca46444fe417d8e1e023a03bc4c300ee1b14503407780ee027e44b89f680ef027c261815d139e0bfc0bc807702fa4dbc503417d811e3e94309825e82f314d45fa415d93f2023a04fc4c309f640b42b5408f832e280c0bc808f0002130c0e7817d02ba14c40558e3f140e145c4fb408f813e281c0478178813f065c501894d037a273c00084c306ae03849cd809f061240620dec67d032e280c27d80011ef2130c4fb83550a2e3f5c29980770c2627f20cbc94d02f21904243805f0902201c4fe89fb02ba11cc1d493891cf505e60cb85071ea205e450381bd098625340e389cf13fe065c17089fd25ba079a0bcc1bd0986071c4e78179032d071e0cb81bf038d079e81d89f6838f065c0de84c305c220e48828a0702ba46444fe92b51ef227da0dece91032f280c0cb81b78002130a0cbc94d140627fc237925f0f823dec8b18a07032e48444fb419793fe458c503894d1406065c4e7846f24be1f143de8f790cfa0bfc7fe817d02b9065e28593ed2526188c5038353271e27da0bec17d140600040be8a03032e130c0db84c313fa14cc27d885100ae01dc45f80bf140d015e785907d00ae03fa0cbc17d140600042618197036f27dc9b78f67140e3f7c03b41978f2e214483e8f0b01fd05f602481bd098505e686c82e082eb1dc43bc8c6f1f42498a0aec15f09860124500415b9fbe1a1c0ee81d7278e0dc499d8349236105565b78049146d04960248a3282030c0456740fd91f223bc42c88c700aa41dc43f40ed80aa2162071c89d00922132068c1db04c1028e52a8049139901be28184a90d12160c2a680a31fd2172c27785d300de3fb468c930f1f6501be365806e814701bc36580a31fda02960b38bfc8147080c03786890b1e0bdc17a83172652333a037c6890b1e163402b850309521854697806f04060bdc17a80a31fd2172c27788c507b602941948cf6814b164c2c885030a9a12a466682df1a321304361815b1f95028e344820305ea0bdc5e280a3013e178c46240a397a230241948f1e80df080c61d80570952140c7f4868909de0f6c05185930b221534361806f05be3a147c984c080df015c30a83090952140c7f485cb01461b0c697854d0c2601bc7218b128147160c2a68fed1a32184c7d9406f8a0612a42ae80a50d12164c2c88fe909de14b46bf83db01463e4a02bc61500de1534281920b23de1ae402b8c6d05c1015e0ae8fed00de1534281920b001a015c76e942080af153402b8309060e013c3cb889701c6130c092809f140627f450380d113f5038e2a6806f0a06482c8f78c6c81a314cc238943080df05746674001860e0002032c46d1aed00063a180ed22d60194000806f142a012c1a686bf036d0006071904711a6000407e830506ba06641009165060a0194437804b00ee0d740fc8f9701a20c7c2dd8c8a81fb00040328a4f0096019403b895d13e60aac0f0804b060219f481c8dd3112a057a000c06500960c1c000874300ed00061838345009603f41a08d2f00023dfa07ed02b06ba0c1c0cc83450a06012c07e810102aa4ba43fd930482ab0c1c1ae804b01a104061a28503060e0d74025817d02020c2c0cb4101860e040207ec34500ca140c183804b091a055402585190a3a152c40e80fd03ee332c671831f0aaa0b247104155860e0d740a98199288a0d14281929f15de09ca08ec2d71b7104061ae81f91f2e49d4499831f041d015e281820c8003000472c8def02ca015a032c6b900ca040418381c700960d347e4410181c6019635c806501db0d940258307037a0d84080406580961ae403280ed023a45b4032815f1d121f0c7b6834a823b04748b5806502be1ae407686730cc21f7c0a88ebb1d121f0c75a84b51eda1f0427992f102aa257c4f08a3103ce46ec23b8a4308fa3a0208ec30722d601940af86b901da3a243e18f6d0ce61984978895f13ea0c041558e2680cb1ae40258065023a01bc7b389f6823b04741ce804b22d60194158811d060a45ac032835d00961f2c3e18f471fc205449708f9705821ae46628174823b012c44a811d205505d68218280823b012c8b58065013e04741838174823b0474503417586ba0194025809f0d7206640ba822102ca34ac2aa867682eb140c0bc81511fc23d1c3e18bb880cb1ae4032806f22d6410c0ba4201860a49c2068cc2f0645031e254854b018e4dfa032c201060a0d7435c804b0a06066418980d1211e4ba426287fb00c903461ae8201060a140c9fa804b22ca1ae410480d10647105c0fb431386ba036c100430b960a152c178831f0bd90806183820085c707846b340e3838e038a100c201038e49c2142c31f183d0806142804b0a0612341ae8f0b01a2511435c839503ee155418f85f705e218842c485b904c6080455b84c4850b0d7435c819905c6152c1ae81990142012c185820983321414281944515ae480c34482091a7e0a1421f8c1a8617141428194450952) (ReplayFast.packedGroup 6 0xf761ee83e180921e3450b43dd8092006450943db85460c6415343d5801e09f48ef825e879f1904976410998ea341c0848cd4879b2cdc0248a1287970d5483e8a12878b41f41a443bd808a00fc09e43bb8b7607b41a243b999ba32bc1698cfa876734dc70f82d31c750ec65778340861f3a24334890484d309a418743af84d2374214dc269091906ae134829a80ef06ac03b40d181a201da1d6d1cd00ed012e0258076875709a487b43a784d23472004c269001102ee13480ba874b09a460041a184d206821d1c2691a5d0e8613490de805b09a401642e185c201da1cfcb4d00ed0e761348dba873709a46ea439784d2335a1cac26922f10e4e13484dc866b09a419a40d584d203521c5c269263d097e12f8076870b09a4496437d84d22c3a1bcc2691e1d0dd6134855483d709a40f5437184d217f21b5c269236d0da68ca807686cf199403b436584d24caa1b1c2692605096e12d80768183030403b436184d2304a1afc26924a90d66134922086a709a48dc434f84d23ca21a6c2691dad0d2e305807685070a0c03b41f184d207c2143c28700ed0d0e1a1807684f309e403b427d84fa01da13dc27b00ed09de13b807684bb097403b41ed84d207b21a3c60500ed0d1630b8076868309a431040d384d2034a19fc61d00ed0cb6308807685130a2403b432384d20d3a189c269068d031606280768623187c03b430fa1be22bc605854b1d09063641a807680470634011430b80964882180c307018f300c92640118022031a0d5c0110355034600880d085eb00448ae40638022018a016c01100590b860088368835300440d44149802205220cdc01103350ae600882b88563004456342ab80224e82140c0111cc509fe00883aa84e7004456b426f80221a02074c01101d10986008888484bf004457b422d802208b212cc0111a3508ce0088fce81830044060420f80223c02106c0110d5508260088ff08403004475f41f38022186a0f3c0111d81077e0088606839700442d040238022008a0e3c04b18da01da0e2c25900ed070e542804913ad06f672f8de71c22338c41981b7812222ea0c5c18b1861065e6e98e290592387a0cac1cf070906466188c11059230aa0c5cc1105ae310a0becdf505ae3a020adcdd31c520b5c71d411d9b3a04746b3411f80324dea07ecc1117ba09c461240f399f633c42598cae80cb01946c540ed9832308c1368bda819b239c0ef40bf851a04ea010d1d501fd005e30a8076801f005c010800f01da008400b887f017e23d4007885922fa1f2c47487c31e8e03cc32d815b019903ce9e58fec819b008400b800f0ac623e407e88590f961f143de84fb22aa0bec1b69444817f005c010800f02b6410c47c40718a6a13ec05f4021804201240079163208621ca010c0710041032e024885480e301c4024800f109201240658f2d10e5032e17f804903b607749b788550d5a063c19e8351092901c6024800f01962154024889700e1032e9b78049002e056c43940718f1a21ca010c04910dd00766b38d9305a236e200dc3ad03e5003e01080170b3a075c2c581dd017a00640658ded003a19d400c801f001e006c74a80708197059c8828d48804300840ee81d70196006499d89208043032c00c801f03ae156c0ee8549019a248436180f31a9213fca168021103903ce0eb81dd0119033600c81d703b61b4403b85490041032e00b80bc811f0bf40f082a91b9101c640380d3026e062a010c0110b3a164ca1681ca803f076c0eb931d199a01da00bc01700e20e340108341009601dc0ed81d703ee37c463c8dbb011e007c6e982d10d9638ea00fc1db03ae385c00c81d7003e006c135830f0d8e10cc6078c1111aa215429680550329023e0ed81d703ba3774706826b1c3d01c600b802118060d040258077003e006c0ec839906ca13a40ca81db03ae006c1198be7023e36ea034c671183d008600b8021009605f2010c307288900762ce858b220a19d200bc4d1009601dc0ed81d7001e006c0658ccc80230e8c03480f3002200840384011802200740388613019a162400b807703e231b200bc069002e4dc4025831108fd01c6038808f11ee0124438408f80e2065c13784fb0322023c02488570cc63aaa047c19100e2065c13784fb1bbe070c04788e310b6213c464419180d238fc0cb80711bbe070c008801d011e03340e78cc10322238c057885a8323012406f884a811f141400b407180e2012c2cb85890c4101c6000804b002e01a400883a3003a01c4065872110da3d0c0034071802e01a41d083a50a9606f2010c0170a9a0e843658d18802f065c0478069074a06440e281b7002e23dc47588e30cc220bc96088de802f012400b8311011e06441d1806901e6166c2c4866f038d005e04780110042007400b88710cc201c20e3c1cf1b7107161378191809616240478597036e1882047c08f0092065c0c8826f22fa23aa0c8c08f032e06440af834509a222340c0804b00ee20fc0568d42811f065c0e380110042007400b887500e221b427d8e890f8a00043de808f10b5065e0348487032d06460e38191038a0514000886c838b06440348549038a466a0c8c1c703ce09bc2a486df032221d442d936f10ad06460f3826f009223ac02480690322070c1d08011003a141c0df8979165a03344718b0111bd079e0e380110042007400b805510ea)) (q (ReplayFast.packedGroup 6 0xa0c007832d004a00d46de86490caa219401a8649005e013c0b38db2806b00bc012827d05ce0b94150402f802e012c1a48025005e003c19686551b7a00d2017c283005e19dc0b2811c805f00940278283005e1934034817d1cb901a619680171dd500d618b83d4805f009419680171dd60a0c126804b002e088405b8349050619dc0a8815b00960fc4027827d050e0c340de82ff13ce1a6452a4025806a050c034802f002e02dc02583490c9a192413e8283050e0064025830d039e041c24e8024806b01a4141809e804b01d40128afd006901d603a815301ce0ad43ac87550e6a1d1c08082cf18e6169c6a941018202371a073c0e7059e37dc1158c7682a733747068c871c9e39341158bc6828701a414189ad02da027a034c02f050601a40a1816b032d050e00b804b06920c34326827d05060a1c03ace391ba633647058c85036e245a034c01700960d24017827d003202dc03481cf00ea0c343268283050e05ac0ca81bc825f080419e40758c92193413e8283050e01d46348db71aee248c6604069865a00bc24e8fb30916041c0a1801700960d24186864d0c9209f41418287025e054c098806882a701d415a87590eaa1cd43a381d11ae61df465d4069801e0cb400b827d05060a1c151813b02ce05a4034825f095a307c0c886510d6101a62c78068825f192400b804b069204bc1b34143809602dc14180190286054c09c82831acd054e0e78d6682871934324832d04fa0a0c14380190096054c24e8fb30285054e0e78c5b1ac6355c65880751245050e00b804b06920c34326864904fa0a0c1438107093a371c08087470eaa0adc0f081931be637dc1f38c7682031df412985ef199100be00b80b7009e09f414182870032012c0a98349061a00bc2fd8101028606140e78165020e326c0d88cc71b8a37843be8227161906c610e82b50eb21d5439a874703a238643be8cee830b054c0178283009e040463281438bf6059c0b580b7009e0a0c143804b1936050c4128d5f1b5e2f2410e85ad033e078485341019b9e38741648e2302ce360a017c04f050600bc0d88dce805f0a0c0278d3d002e012c1a4830d04fa0a1c0808cc71b8a34b4048877d005e1d343a387010eaa357c0c280b500920ada080c04f0202013c6a841b19c3a0b3c69a4185822a05b464d4153809e0a0c825412582ce007200dc01b1bba049472840cf9c1e359a05bc04b002e033c05b4101859e392a067c101036204040d6810301ea06140a980170ac2013c13e8283001e00640258349067a147429186b5019e03ac25081691a79040600b8100830b005c02583f5065a054c00b827d009615840078349031e0cf429186b50402322c2eb85d51349054e00b827d001e012c0a9837705ce0a841968dbd05820d220a9c00f06ee054c0c2819904bd061600b815580960d22092c2db1a81042e6c18cbd021633fa080c04b078903ae19685f904bd033e4c0832d068e063c1b98561001e41f407d841f0466163c31d83d4809f006402580cf009e0d140aa404f819e013c0f08101030a0494075834512d504961a2846f024903ae067810100320d140754185830a09f402581c302060a941b980170691070e0678185002e070a067c04f03c204040c284630096033c11c847505263a7c0cf42938472119c23a804f009204044ab4239809e012408083dd019e013c0f08049003211a451f898113b9033e027804902020064067823908e628b211cc101009e0064067804912b5033e025847508e2060a027c1010032012c067804f250211d4149404f819e012c0c28101065a0d1c00b804f001e006419d404f8096118c007847508ce26a44d18ec52266146c1a4830f106e013c78582f4819f012c00c818502020d1400b8b6f1342033c2378b6b1302070a080c185001e006402583fd02020f2c11c8b6f067e0d2c19dca2106920ffc0034101820208e60f083fd030a09f4025801700320d2419d81f482030614231827d050e00640258101017203e409e80f90546117c2eb864f04724fa2080c3fd030a118c00c804b002e2e0c32780190bb617a4331810127510ff613e81850096005c1a4833b0386119c1b6800f00960d241a3832d07fe09f419d82a501f20894200804907f9100650e81e113b1070e1a2804b001e0d241a3832d07fe070c0f0840687ff08249c641858c8206121e5c01900960c440aa41858c7e0d1400b86230032012c1ff8155000e29345108a4b147e061434e81e108d21fdc0fa895b1ef603d41e586da87ff012c1ff846708de1004203cb7320862dc2200c349009207844aa8faf13ad0ffe0258349044a0ffc0928b6a87ff11d41ff804903c2255c7d789d887ff012c1fed04316f50fd61b9834887e3006452d8acf03c30784186837f07e20d22138cbe517d209c45e543f186fe0784186936487bb00644ad41e187da0f740d1804906fe003c00c82ff03c227c418492bb06da06a452681cf06ae365a0f0c3dd112e0f741b6804907da006452683571d9a08bc5258a4506860e8c0f082a91b990fb61ee83e907ea0ff41a183f100921e344fa93df0ef23e841f643fd80921e3452743f5912e0f721f8d2bb07d20f74024800f05fe1e34527834307da1f343bd92db0352257a1f6c4fb0092003c7448567149214cc037879903be1c2a1f5c1a9039d0fa6a358bb887bb0f741bf8fdf0691) (q (ReplayFast.packedGroup 6 0x183c104401d872205fc1b2801d18160c0414a8673050635e4059823c803b05fc1b2839104e2047c2a584a902fe0d941c88187019a078400e417f860a05fa0cdc11f01b632cc9fb4187864e1b1c0aa417f830e0c7c1ac8391013d053e26883a080d32c841c88068824b0b1c18f8125029e09dc1b2871d06b200fc0bf83230d9e16ec2fb800f09a6072c148819b1d31053e0928277063e0c640a782930709053e16382b5024a09dc65a8327064a0c641318265112e16ec1ac871d04ea0d0487782cd0ac2515c0a28e3f1576053c5d042cd801e00641f542c7824a09dc15bc61306450ad6092831f235a0ee2092c31f024a006a150c437008e0d8a05cc0b900921eda092c125183d08ee11d83a4853b3c7c1988f1081ab14ac29085250a3e0cbc06a4295863e0e2a0eec03f0e3904be107812e80030774000830f13950a4e0b38f9685232fac5ef82d317ed0a2619083128313346425540cd863e0d340664187860205520b7c189030e05ba0c4c18913a5050e2b08019039e2fdc5f282d717d904460a18111184d0a1e9b789f4850b012415682a9000627d2057c469015d0a0e333815e84fb14b411c82db17c10786365830703c109d62fb80250d9e0d0408f80250c1a0c8a134cacf009227c2104ce9b0dc217c4104424984d220dc13389a7135620ac4a882490a6e259c3f08993208626a4116c06f0f3208b2134c267134e3a243e18eb5208a2542124c24922c626aa133c1fb12a10926124895084a706fc0a442498da60512057c541015e18ac4b681510f222c0a0aac88702a9011602283aa846b2574038895e83db002c0f64185830a2b3a119d04315a10336066833483cb383469982d31c35077600c81dc83bf27b423781750aa506e6000897e833b00044d5804912bd0236046933682a721bc02488f481cb000c4af400181ca08cc0a981b903ca015429b800f0002067c4d481811f120d0c41b806f0f321f2c3e18f47033a077c1db41e584661ae400081e1864600920dcc153046600044a84153846601240a9807112b9054e11980e5061a0fb41bf819f009241f40dc80e504660c341f6837f033e41f406b8343009207849ef815312950786024817508ce184c4aa4153861a0fb41bf8275033d039611a81b3046a039400c936f02a5039611a80e503c24dbc4b341e18d4a08cc0f081e512a108d6000823380321b4c0eec00712b5071e0af8b3482ff229426f411f823e012c26881c7003200044188a370162256a08fc2490096071c0ee839101b608cc0bf824904ce08d40ee81c70722012c12480db04a6300c1a08cb5087a0e3c44380190466000497782f1098a0c8408f855117aa2f5c778426786160922129c5bb0493092411981f7009509262fb81dd0466012c0e38391180609241a085bb03e1071e0e3824da1e60c2a11ccc0f182214b20f8cc6d050a221a0a5c89f029624820eec2390bee012c0ee83410b6e16ec0f88887063e007211eccbf19620b4465b41f1847217dc02581dd068216ec119809c83bb08e42fb81dd0602002c30681f1038f08cc0e341f183e2012a11cc04b09a217b2119c04b09a21c32110c5f70b760d0210ec43b0e19080631e806283d7458c00341a1863a06820eec39b0095075698981b083a30e1c6bd41c386f200920dec36d0c62080419b829d0582072a0dbc1dd0caa072a061c469018506d631882e0836337a414441a1a20606fc0d081b11fce14bc28d92c1009228f499f89d883433f9c297849912ea000ca3980191ce211a40d08120836312644ba8003009251cc00c8a3919da29042348e708007418c001804906fe067c2838f55123e24040df895d0a8a0d4402d88368007418c024800326de253a001d473009225541ab80190ab6000c4ae8549097e244c3868c37036239920cdc639033506c67518de88217042c12f40038a7e0dfc33182ff257e000c95c835106aa06c439d819f13c606ca0d8c837062a07520d0c04904ce28e2089cb61009228a2085c58f0b061292084c0071431040608581011942046467e4101822650d202fc5070ae1016e7f287891eb9013e2438641009e065202cc0591936042402d8c5280b3040402c404f809e17dc320805f0b5e45c202fc05f097e0d02027c04f0c82076c0cd825f0d06013c148828d06120bda0cdc3d70bc61762027c1c5051a0a440ed8487065a066c28382f9009e239c12f90651ae245c20cbc38b04f5065622f845d09c645a20c2c05513cd036e06d82fb06d60d4c365930d0ce60c8c4438375058e0d7498840db8d960dac00581eb0b7e036c9748eeb0ca206541c58184832b0c8c1c886c0830b4f441c882dc80b731d402d40db872e1b2c0ca832306d600fc97488870ca616fc77581eb01b6065c0c2833c832f0c8c1bf888706320e64118823d0c9e0a540d28d01070e36d47018d6c81b70c8c4438649032e0c6406d41958a3e1b2c0ca4197830a4c541cc4195834219ca0c2c38d05b905f60c7831282b709a43864153934e01544a8414d864e0dc20a1c14305ae0b246144143981a0b346024111985a0b44603410d8ac23fa205ac11501690426089810d18910406088810880b3341c08d805881cf1b2c00d40d99b8e34cc16d8e1a816f0fbc17281b480eb374c69b82db1c7501a60a68d171a41013e2ae84af1ae900d602480d916f900961a28024805f10e47b14025809e) (ReplayFast.packedGroup 6 0xe7a00fc001003d06ae00081aa80ef000403b41b980020eb20dac001070100c60008030836300040da419d800237a20cdc00118f5064600081ee831700040ea4189800209620c3c001284105fe000836882fb000460e4173800218c20b4c00119cd057e00091fc82b700040d841578002079a0aac0011cd505460008e6c829f0004715414d800236820a2c0011ab9050e0008d4e828300046cf413780022fc209ac001067104be0008e2e8257000472b4129800238b2093c001189504960008d6a824300046be40fd80023182079c00119a503c60008c8081db000419940e7800233aa072c0011c09036e0008c9481b3000473b40d580023922067c0011a1d0336000824c818f000472c40bb800238c205ccb6500aa286205bc0011b4502d60008c3a81672af402489e48153000473240a58002385204cc00108fd023600082eb05de023201ec0011b29009e0008bee804b00040528c6d0e1a418c000802518da02946f283a7007a1c3404980a9023e026409b812b004d0266000826918da379404c80d3008e0e9c32780190812190405b4027800231b40528de5074e026406980470e1a009c0a04093800202946f285f70b5e0d046368f1f01520094323870d01320d3c05986c90d5a30ec00e80b5012502de56580b9009227aa05acf1f0bee035419483cf258902ce0008ded065209441534025800202a46368de51e3e17dc0ed80250b5e173c0e582c1012500960008de5051a0a3c63680a50c9e02cc01282df093a0a82054c0011bca31b405280a90c9a07e412380b3826a02ea054c001014a31b46f280990bee02441a7920901520a3c3278237006e227a054c00118da379478f92090122035405281bd074e23f2048c00101210296000834518da379461d801d0122027e06a829c812700041ac8091a3620044a1040158c7e005403140759d22458c133804901c9017611a895a80870d7c13c40378b6206da019c00118d900be00080a8802300041a98c6d002200041a98de48023010c008861302b900b60ec92fb042e038a008c5b70bee0d0421d843303b60ebc04c9115055600b40db86730ca212b41a984bb000230ec00080990742076c0a8801101e23a5c7ca8140804f0004324864d026a00967368e311a1e39cc73a8033192900760008c3680330004738400d80023792005c0011b4900260008da8800b024401380b480030094002800106ca03ca000c00906260034190800500320c8c000801d01da306c0fb90c10e3a002c2fa848b01f20ef2006c00500120c8c365800c800b00640048323235a1b2c0028659014a062a002c00906461b2c36791ad00320c4c3568001003a039c05b80d9098e0a241e4802f013617d4222805d013e04a409b886500ea09ac6818df31a62024c00283e5006e1c1204fc009064646b436580ce80bb002419191ad0d96007406c8df904d601d2017c05d0a5a09f4620401980120ada006c01d016500262688001813e00740078009019a0034025838f180607dc38e80db196a0d942dd811f04de32cc0af802f0001003606680c7004a006400681ce818f031c066c009013e330463480cd01fa048408a8d8a8243225c0ce40fd803a019402540cd803a35dc0048cc102aa0334025885f04da1b2c1b281d11b720b6469140cd813e31a40048cc11b1604548b1819c818f00647ce81ce8013002401240b7813e31dc62c82db193d002600483230c261c32004c01d001e012c3868009016e0e3c1c88c0302aa46b41c18441087e183c02180fd1dd6445409740b7809646b4090409f804a031c066809f0266048204fc0c7019a02dc04f8127064604943658142824f031c05b809f038619da092c3230d8e056a066c0c7019a027c6718ccb05aa32bc0b28cc0816f027c066801d009602dc671812519960b5c1648cfb187e1b2c902412583ba012a05bd1ad013e047c220843f016e03f633b8189183d02de08f804b013e133c3658155057e48140c8831b016e22d40ad40b782660e6204fc0fd016e05ac0f481250266027a092c0fd016e049c00e82e5262d048600e81119aee359c1358d8a816f03f40b6811103d205ac09080b7013d0486184817301fa05b40f4803b02d6359c04f8bfb17fa0b9c1748e971ada13bc04583df07ee0f446da92650c6e3402088c16d02d603f40f480ce81fb03340b68cc081e700740fb8024819b009405380c7003a07da063c03f0e3a0092006c17d028a158400e8323033a184c365870d03ee32d438e8365074600fc006802f0fe102ce0f283b904da0eca017c22302ae0454079400d803a07dc38e803f001a036c65a80ed055a33641d98c85044602c432b811723ce00bc090401d803a0092034c78f1bcd0176621823905b62f8a00ec05d003a0de202ec01d024a0c4a00ec813023e007404c91ad0866110414a814d00ba133c29681e1032101768d6814f00d1007600e80c700ba055418f80b301b6066c1418d5512620b2c72840b3803a01740aa831f1359017600e80c706ca007408f860f00ba07c40aa82050ce10176268811f019a00740aa83190732183c18f8365030e204c0b28169022219c488a865101fa0074409811f030e0d6c2a584a90c1e02cc2fb800f056600bc35882b900ba0f6c12180590c8e08640dc41118a9612a468c8111086103361b2801d0ce607c2059c187023e003c81281550632)))) (q (q (ReplayFast.packedGroup 6 0x2c46c782bb068101160568013087e1c3416f83c90a0200bc3da844906be0092017c0ad00260b7c21f849d0089004e00980ad00ea005424e80b5012600ba009c0ad00ae03c4009802f012a0e5404940f1843a02b205ac02f1e660d7a056c0ad033902c628e85f3041a0ec2056c0b1015a02d424e8117002a00947708074816b3b5409e40b181b602c400a80ad0c9a04f414685e9017603941098062816301d41ef80c11dc2024a056c057016a03cc0788127055a02b40588105022f10d43268116821f041c386404580ae02ec06d8025021e01140674117891e072c00a40f38232046c094811701e5046e08d91e4823303c464d8119024d040609f810100ad04ee09d814c817f02fc146814d834a015a088c5ff022105160a2821f001504be05b814d07c6002a05cc129025e0f8c0a740758172072a02ec49d0029008ea14802280af01d48b1805d22c6073417f804912be19f40c4895b102e1e3481c818500ae20da0c4d163039a01244af936f0311012ea178014800b0704002402d809600b20b7c04b02dd00d60258034839b012c12441538096054a0d9c04b03c5069e02583cc833f012c0fa41958096095a0c9c04b04490636025821a8313012c0d941858096067a077c04b01dd060e02581cc82ff012c0e7417d809621620bcc04b143905460258b808297012c5b8411f8096282208ac04b1661044e02588c68213012c51041058096286a074c04b1445038e0258a248123012c4e9408b809629ca02fc04b1675013e0258b38807f017c8b8803f0c8e121c240801528e6201c9c48090807f45c432384870a92038c403803f02ca08fc12080e90ced00fe24391710c8e0654a398dd901c604b428d845907b21204045803f009d03a6120823f1d9e26b202fc48700bd038e2bc857709c62282066c219048e018a027c04f02b50176025824900920172060c43f196a00ca059c085002900be01780ab88120052051c04b141e0124599408981120052050c503053602840e2815e811b085c031405b8f0a09fc30781bc802b012c00a8193011a012402d80a3145e02ac0594015811a03340248a0b0146023400a80c1009228bc17f817881473f7c02d4015a0c603340468049141601d402d8527014651cc0468049002a038c96e8a26802b016c29381a30029016e02d80e90119033602d808d009228c481d80cc81c702340248a2e81530db4054405b811a01240828a0b00b60234066891300060ab405d405b811a01240828a0b01c60304517836d01520d5c02d40e3811a158c0714105a6de02368b1804b011a158c084408d8096030450c8537011a064c0828b2f0fc2458c5b441058096030450c889716d22374821917d16ce08b45b140e3819a01249b78a0a819b03340d188970225033644b804b018201240668953032613ec1b987d101ae040c0598a2f031a0ab408280e28227012c0668049018203a40c98953039e03841ab939b06da018c184817c819b012451880cd0ade012c060878d032503367d780cc81d3012451840cd809228c402580490182064c1ab90cf145e0334071c613144d0336024835701c2217433e80a309f614cc3db9307230617343e091110c4606a406b806316160d9a060c04b16ca012451640b38096016c0c98049145a02cc0388a308167012451680b31456012c28184a90ac2012442e80a30d0e0dec35880e915e6060c17d8309280e242c03140b3809202cc44b8a0a816719840248f3f1459016e02580490166064c51581bf0dde06fc28380491462016c1a889008167012c2a2891f0325028e025811280c7012c060804900c602cc8b1828680c7012c060804922c627d40318269019a1e3405140cd80960304024836d019a018c134945720fa38fc4a580d703bd033602580c10092458c4fa806304d2005c03889f28183012c03189e704d21f2c3e18f6d019a2b4406084510165030644b80c0819b3f7c060c04b00c609a456982330096018c13489e70f961f0c75a80c1208a2b32060c04b00c6061452a826913ce14dc56987e1157a038c116406380c6030436981fa8183012c031804922c62b4a031c04b0182279c03180bb050a005a031c04b28e627ac060897513d2038c181818900c6080432d81a713dd030602589f328e627ac29f89e70ac6198c060890d26f24ae44f2903b13e90306025947313d6279c06f89cd13c61bbc059899713e902e63268090811b012c05c4011811a0bbc1758010817b012c8ac40998096026205ac0bb022a039a048c15101b60f9400c406180920244154806113ea027e18482ff018d018605a82ff00c102460258049016a024405e8a4d013e4dbc0d483cc813f01240488a4d013e02d2048c04b0122005c1f481e2812302d4048809e816b012c0d1809880c3012c1ab804900c202d476680a9121208bc0638a4b148a059c17283a3030d02d604f809106ae012476680b4813f030417f809e81830bfc1ab89090096176c02482690456177410a8a2d093a02143278c97053231f204fc3570092211c04f8ec30d3a02d600b8a4a813f012c05e867d099a13dc27e8f73148a28b41e68f0b0f0a07141b680c102be02840bf409186ae0bfc42385db0c4d012e066804a8023004460f404b8096003400e80b50066024404f811e800300040a5409d800202720dec0010379004e00080128397000415e41c38002) (ReplayFast.packedGroup 6 0x352a005c5b50015000600580010b6a0484008828d00aa0b9c02f40118242000400582070276010c07e8227007a0b9c02e400180020044173804a8023002c2e78001040e004402e803702390006005828d00021934080400192820b8c12e828f05160a3401d825b0016173c0ec8207000216c401b82610056009c179400180020b9c0b5801a804f02fc0658026801704840a28051040e019c00585ff0b7601bc032828d047604ea037c27b00970bac025400b80160482033c12100a20b9c005c125042a002a028c051024101861b6800c80bf03f4113803c80bb012c175819a80ab0a5c0254051807a08a4005404ba0f203b40064027826e009c17640358152012a006c00d22c6017a006c051034e19f402a811f28e600fc04e80b10146018401a84a3001a06fc02e400d823e150400680a702de030a030c051034e047c050800d015e094c045405d80a2069c05084b702920bec86e803480ab01440d3805502c6029a02ac051034e1b4c33e800d06560154031805d011251cc01f809d0162028c9ba855680bb01440d3800d0da60cac02a80630cfa141c05a938700a2069c0069473007e027405880a30aae037440687a103f2144c06987ee80ab19f49cd8771013a420a028c563001a014403e800880a3015408f916300be01c404d4035942201240e3402380ba02aa006c023006a0024088800d01f2028c05381a700a2047c8b183e080a3035c0538013034e1f2c85f87c109b231bc8518345016100360048111014e00d40d380a100c2047c028816702e2458c7c4805f2086071c001806f17f20032028c0230026036c06380bb019e0144113864b00c607e40724061a2c6002408880a7006a069c030805e806b048c03f943a8047008c09180670166020c031802308c6069c27c8035016239e43e287bd09c23f1201ac12700470234011807f0a8d008e01a8049011a020c03180b300e601ec03381a7011e06440b585dd0046028c2358b1101921e2c50887ed01e1008e0508023014e037c07bc1130005008e07b8022811f01ec041816d2626023c1a24035811a020c03180b300ce047c01a807f00ee05b40d3812d09f20ed49f94035811a151c08f80a10252069c041819102d602cc27c80a70842018c9f987c50f7a3e2401a80f1a01e196c80b408d8106018c059807b016202340d3807f0aee3b4c2a480f1000604c40e38669075219cc0aa413180920bf48018a10811b02c40598471026204cc03d808302da05940c5808d248104ce0588471016d04c605980b108e2046405b412d825a4484051412d88d606d4588412980e601ec07a8022816b141c06f90810005005605a8014820f041c127407d820e05fa02bc07d00ad017602e8056810f021c02b40b38166015a093c49700ad048e24f8056823704e402b40f981f2015a07ac0f500ad03de07b8056818b031402b41198266015a039c07300ad04460dd805680f701ec02b4077825a015a002c26d000901960888064801b003403b409980aa0262046c5bb0119045e110827a805b075c0164115801a244a089c00d062104361ef83c081e70f7c1e340f187be0f0a00ac405002903be241801481d30fe400a40e187f6005203ec07d0029034e2f48014810f021c00a40cb87ee005205fc403002901e603c80148103020400a40b587a60052058c11500922832053c1d30115017e12a805e8143032c0894099816206042b1836d02e602d460a8099014e06a40508032816b0db40dc82c1038a057c00b80b109f6464c48340b1912e005c0ca80ada086000a054c4990029020e0418056813b1a7404dc0170005016602c813d00ad007689b8ee0802f005c006c01303ba00cc309870d001a007404bc09700650036309809b002600ec0ae91ad0019026e04e809783ba004a04ac0bf019902160d681af03e5016e08284750211013e01283610025007609980128007000c0f580030ac6015404c80030092458c0d98055031a14dc90d87c10cfa13ec3e287bd1ef631bc3f0804f02a603bc0d48063003a188c31d86410dae064c288844b002a1274042805b0296119c64d8e37045605da00ec01d0262193c2ed9058803b0d9c1ac80248007000c00e8897036500760018097031a007448780e88007025c0c680e9142a02548b18002812f00747bc8a1501d21bbc0d9835506ee050203fc1c900ad007600e801522c606cc074809700ae026c0c681bf14964f9423b87cd0ec61c5450a907d06de035c0918063061201fc0cc8019015238fc0c940a982a6111413984a08137025c02b9163036603a41ab809b0326037493080a91429026e04b81a3007e05fa04bd163036603a40e481bb14960634030c0e100c20d5c04d401da2c606cc074801d031a0d5c04b80570392292c070806101370bfc1c4409781d2458c00e81b3020e06840bf401d8a12025c00e810c812f458c0d9867d037e292c0dd805701d2054c9b782ff142a40e483e818f1c7e06f452380d70326161c140846f120e05d428e92db038502560248a1522c606cc03093be800700fc0c981b326e6000a049c509002902360cb81ed04f5011603185dd008900462f8815b011a024c15182a500220d1a049cdd907260d2a046c5950b321634009825e808b32746c68df6805f09140464013815a004c023843f05be16e41e48501073a034c04b809b005e011427583d307e6)) (q (ReplayFast.packedGroup 5 0x19c432a84a7030d008e17f9163002e012405680548043026c7b3866300aa4de40cf4015802e005200fc0750045001605280db017600140734015a22a009a008c083002205b419683470106046400f8077002a191c1308021054e080c12f802b00ae096c16182f28043046400a8647010600840008017010601dc151811700c600940348e28804b082c6e982111b8100560418015004a3a2c017402581060464010c28b1d16056a00ac083002a3a2c08c811b02b60a3c32740158002005c03b829f022e00ba000c345004a51cc01e8031018200a40558081000201f403c816d005a02147f980290062030401e80ab000205b40168165004a51cc03e8093002a02240408393004203ec07f83bb00a601041394001807a00c4060802901560224000403d81ee51cc06080290062009400980b9055a015423b93eb007a1f0c7b68059008a05b40b281dd2481016607b9473004a0ab49e08054806b0c3401a400d83320032029c30d0355013e0dc800c809b0c3415840479c7e0032022cf7900190106162800c807704d4006403985820032018c3450876025a012c12728e60d140128013005203040188001025e021a018c0830052004c03180bd016601ec1dd85dd02d100961a280250106004a012c0f5068a009400885ff00b1004600880248053013c1a2400b80160384074801d26da018c00e800b01c203a4018400b803a00e4005811b0c9a03340fc8044801710d4005832d0219002e01d8029007201f40058047077e041c081806a807701040054039807600740058047008200e201dc01d0016011c0ad40398c9a0252005c5b9001500d6033804280530074a398123065a193401c80470082056c066828d00d5009e0138002803b0d14889801d0a8a170402680390069007600e873f0b82013401c8089222612c400b80030076081c331806f05fe01c4118816701b2050c06d80e5261a00a402980d500da051c379871900bd01c609585fb02f501be00b80030e7e17040268039011200ec0eb80551ece003418493870bf6134c03780d3049501be0fe81ff041e03440ab82ef0361007600e873e800f0144234805c800b001c002405b800e016a033c00703050196003817c80bf001c0ac405d800e05e202ac0070211014600381048097001c3f84049800e038a021c007012100de01b800c807b01f405b403b8126140c079403786e606e200dc1c50019001e00d800722fe000a003cfdf000e45f400d40278cc6036200dc1eb0a6e1f2c3e18f6d002e000c00d90290019006e00180490132225c8218150802316ec1d2400b886a00e2000c063001603f4000812504260482005c00b0002) (q (ReplayFast.packedGroup 3 0x18a001c001000e0064077801f00a200fc02a8e790f863ad43e08f7b22c6012403280170006214c85880150096002c0108035001d008602381030041001e000801f000a016c01f8006804301347f9851f250d007e00280bb055e027c031401d8a46149401d400d80360184184800d0215005600080050027043c04b401180020df401981170339001600480050022004c00a809b0d72198c06c801f0b0a00742de8f23036e061a007c001001e458c00d80510092015429984fb0ace1f1403080170f7a013c00181610072042c031400580fe044400880130042006c01180170026000c3318005018e036406281670b62) (ReplayFast.packedGroup 2 0x801f00060174003801922c601240328051000a0024006804300fa037405485130fd21e7c08a84e10022002a006c001000a004c000801f000e000c0b180050032041c04983770ac201940068037003600e400e80ea801b007c0b180551ece026a005cfeb001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33719 : (runProg 6 (evenMask 217) (s33719,get4 s33719 0) p33719).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [40] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 33] [40] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6285 := (m.poolC false [15, 57] [40] 0 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h30 h60 h64 h76 h78 h87 h88 h90 h91 h118 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u56 := (R u120 Z2840 120)
  have u75 := (R u107 (R u91 (R u76 Z548 76) 91) 107)
  have good : Claims4 f s33719 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3878,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 (R u87 Z979 87) 91),(R Z5096 u78 78),(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨Z1882,(R Z6304 u88 88),Z1882,Z1882⟩,⟨(R u120 (R u118 Z2762 118) 120),Z7526,(R u120 (R u118 Z2762 118) 120),(R u120 (R u118 Z2762 118) 120)⟩⟩,⟨⟨(R u76 Z182 76),Z4216,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1138,Z5267,Z1138,Z1138⟩,⟨Z2080,(R (R Z6820 u30 30) u88 88),Z2080,Z2080⟩,⟨(R u107 Z3037 107),(R (R Z7842 u64 64) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u87 Z345 87),Z4604,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u60 (R u26 Z1428 26) 60),Z5467,(R u60 (R u26 Z1428 26) 60),(R u60 (R u26 Z1428 26) 60)⟩,⟨(R u107 Z2270 107),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3378⟩,⟨⟨(R u45 Z622 45),Z4802,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1630,Z5778,Z1630,Z1630⟩,⟨(R u49 Z2505 49),(R (R Z7336 u16 16) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3990,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1003,(R Z5152 u78 78),Z1003,Z1003⟩,⟨Z1943,(R Z6486 u88 88),Z1943,Z1943⟩,⟨(R u118 Z2785 118),(R (R Z7643 u30 30) u88 88),(R u118 Z2785 118),(R u118 Z2785 118)⟩⟩,⟨⟨(R u65 Z233 65),Z4280,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R u87 Z1196 87) u88 88),Z5297,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2097,(R Z6885 u16 16),Z2097,Z2097⟩,(R u45 Z3117 45)⟩,⟨⟨(R Z377 u16 16),Z4656,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1498,Z5493,Z1498,Z1498⟩,⟨(R u109 Z2321 109),(R Z7186 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3455⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4860,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5822,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2521 113),(R (R Z7363 u16 16) u30 30),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4042,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1035,(R Z5176 u78 78),Z1035,Z1035⟩,⟨(R u118 Z1989 118),(R (R Z6710 u64 64) u128 128),(R u118 Z1989 118),(R u118 Z1989 118)⟩,⟨(R u120 (R u87 Z2823 87) 120),Z7695,(R u120 (R u87 Z2823 87) 120),(R u120 (R u87 Z2823 87) 120)⟩⟩,⟨⟨Z276,Z4364,Z276,Z276⟩,⟨(R u91 Z1293 91),Z5368,(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨Z2203,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2203,Z2203⟩,(R (R (R Z3184 u30 30) u54 54) u64 64)⟩,⟨⟨(R Z404 u88 88),Z4729,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1549,Z5723,Z1549,Z1549⟩,⟨(R u45 Z2338 45),(R (R Z7247 u64 64) u128 128),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3505⟩,⟨⟨Z811,Z4889,Z811,Z811⟩,⟨Z1778,Z5868,Z1778,Z1778⟩,⟨(R u113 Z2558 113),(R (R Z7410 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4158 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1077,Z5211,Z1077,Z1077⟩,⟨Z2048,(R (R Z6770 u16 16) u30 30),Z2048,Z2048⟩,⟨(R u60 Z2958 60),(R (R Z7768 u64 64) u128 128),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z318,Z4558,Z318,Z318⟩,⟨(R (R u26 Z1330 26) u30 30),Z5402,(R (R u26 Z1330 26) u30 30),(R (R u26 Z1330 26) u30 30)⟩,⟨(R u107 Z2227 107),Z6999,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u43 Z525 43),Z4768,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1601,Z5754,Z1601,Z1601⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7302 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3569⟩,⟨⟨(R u26 Z894 26),(R Z5072 u78 78),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1840,(R (R Z6230 u64 64) u128 128),Z1840,Z1840⟩,⟨(R u120 Z2660 120),Z7447,(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3882,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z990,(R Z5138 u78 78),Z990,Z990⟩,⟨Z1886,(R Z6316 u30 30),Z1886,Z1886⟩,⟨(R u118 Z2769 118),(R Z7576 u88 88),(R u118 Z2769 118),(R u118 Z2769 118)⟩⟩,⟨⟨(R u76 Z187 76),Z4232,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R Z1142 u88 88),Z5272,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2084,(R Z6839 u30 30),Z2084,Z2084⟩,(R u107 (R u91 Z3045 91) 107)⟩,⟨⟨Z354,Z4618,Z354,Z354⟩,⟨(R u91 (R u76 Z1447 76) 91),Z5473,(R u91 (R u76 Z1447 76) 91),(R u91 (R u76 Z1447 76) 91)⟩,⟨(R u107 (R u76 Z2277 76) 107),(R (R (R Z7117 u64 64) u88 88) u128 128),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,Z3390⟩,⟨⟨(R u45 Z634 45),Z4806,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5790,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2509 113),(R (R Z7341 u16 16) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4008,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1007,(R Z5158 u78 78),Z1007,Z1007⟩,⟨Z1965,Z6528,Z1965,Z1965⟩,⟨(R (R Z2809 u23 23) u56 56),(R (R (R Z7651 u64 64) u88 88) u128 128),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨Z251,Z4296,Z251,Z251⟩,⟨Z1212,Z5305,Z1212,Z1212⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6902,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u109 Z3137 109)⟩,⟨⟨Z381,Z4675,Z381,Z381⟩,⟨Z1503,Z5501,Z1503,Z1503⟩,⟨(R u109 Z2326 109),(R Z7193 u30 30),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3462⟩,⟨⟨(R Z748 u16 16),Z4866,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1742,Z5830,Z1742,Z1742⟩,⟨(R u49 Z2530 49),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4122 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1039,(R Z5182 u78 78),Z1039,Z1039⟩,⟨Z2008,(R Z6719 u88 88),Z2008,Z2008⟩,⟨(R u120 (R u118 Z2869 118) 120),(R (R (R Z7704 u30 30) u64 64) u128 128),(R u120 (R u118 Z2869 118) 120),(R u120 (R u118 Z2869 118) 120)⟩⟩,⟨⟨Z289,Z4516,Z289,Z289⟩,⟨(R u26 Z1309 26),Z5374,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u43 Z2212 43),Z6943,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u118 Z3201 118)⟩,⟨⟨(R u65 Z437 65),(R Z4751 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1568 u78 78) u90 90),Z5730,(R (R Z1568 u78 78) u90 90),(R (R Z1568 u78 78) u90 90)⟩,⟨(R u109 Z2358 109),(R (R Z7256 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3519⟩,⟨⟨(R u76 Z821 76),Z4897,(R u76 Z821 76),(R u76 Z821 76)⟩,⟨Z1782,(R Z6037 u16 16),Z1782,Z1782⟩,⟨(R u113 Z2602 113),(R Z7424 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3762⟩⟩,⟨⟨⟨Z160,(R Z4168 u78 78),Z160,Z160⟩,⟨Z1095,Z5215,Z1095,Z1095⟩,⟨Z2053,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2053,Z2053⟩,⟨(R u26 Z2965 26),(R Z7777 u30 30),(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨Z328,Z4566,Z328,Z328⟩,⟨(R u91 Z1390 91),Z5410,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u107 Z2233 107),(R Z7007 u30 30),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3317⟩,⟨⟨(R u76 Z604 76),Z4775,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R u87 Z1606 87),Z5760,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7308 u16 16) u88 88),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3596⟩,⟨⟨(R Z930 u90 90),(R Z5079 u78 78),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1856,(R (R Z6248 u16 16) u88 88),Z1856,Z1856⟩,⟨(R u120 Z2673 120),(R Z7453 u30 30),(R u120 Z2673 120),(R u120 Z2673 120)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3886,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z994,(R Z5142 u78 78),Z994,Z994⟩,⟨Z1890,(R (R Z6348 u64 64) u128 128),Z1890,Z1890⟩,⟨(R u120 (R u118 Z2773 118) 120),(R (R Z7596 u64 64) u128 128),(R u120 (R u118 Z2773 118) 120),(R u120 (R u118 Z2773 118) 120)⟩⟩,⟨⟨(R u1 Z200 1),Z4248,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1188 87),Z5280,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2088,(R Z6851 u30 30),Z2088,Z2088⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z360,Z4628,Z360,Z360⟩,⟨(R Z1489 u30 30),Z5480,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2309 45),Z7152,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3395⟩,⟨⟨(R u109 Z663 109),Z4812,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1663,Z5801,Z1663,Z1663⟩,⟨(R u113 Z2513 113),(R Z7351 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4018,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1017,(R Z5164 u78 78),Z1017,Z1017⟩,⟨(R u118 Z1975 118),(R (R Z6568 u64 64) u128 128),(R u118 Z1975 118),(R u118 Z1975 118)⟩,⟨(R u120 Z2815 120),(R (R (R (R Z7659 u30 30) u64 64) u88 88) u128 128),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z263,Z4328,Z263,Z263⟩,⟨(R Z1222 u23 23),Z5317,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2155,(R Z6917 u16 16),Z2155,Z2155⟩,(R u109 Z3145 109)⟩,⟨⟨Z388,Z4688,Z388,Z388⟩,⟨Z1510,Z5709,Z1510,Z1510⟩,⟨(R u45 Z2330 45),(R (R Z7201 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3488⟩,⟨⟨Z758,Z4874,Z758,Z758⟩,⟨Z1755,Z5841,Z1755,Z1755⟩,⟨(R u113 Z2550 113),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4130 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1063 u23 23),Z5193,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z2021,(R Z6732 u16 16),Z2021,Z2021⟩,⟨(R u113 Z2921 113),(R (R Z7732 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z297 u78 78),Z4530,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u26 Z1316 26),Z5380,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u43 Z2217 43),(R (R Z6970 u64 64) u128 128),(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R Z3207 u128 128)⟩,⟨⟨Z459,(R Z4758 u78 78),Z459,Z459⟩,⟨Z1572,Z5737,Z1572,Z1572⟩,⟨(R Z2381 u78 78),(R (R Z7282 u64 64) u128 128),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3528⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5062 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z1815 107),(R Z6068 u30 30),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2612 113),(R Z7429 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3773⟩⟩,⟨⟨⟨(R Z167 u12 12),(R Z4184 u78 78),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1107,Z5221,Z1107,Z1107⟩,⟨Z2060,(R Z6784 u30 30),Z2060,Z2060⟩,⟨(R (R Z2994 u90 90) u124 124),(R (R (R Z7786 u30 30) u64 64) u128 128),(R (R Z2994 u90 90) u124 124),(R (R Z2994 u90 90) u124 124)⟩⟩,⟨⟨(R u87 Z332 87),Z4571,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u91 (R Z1407 u75 75) 91),Z5455,(R u91 (R Z1407 u75 75) 91),(R u91 (R Z1407 u75 75) 91)⟩,⟨Z2242,(R (R Z7021 u64 64) u128 128),Z2242,Z2242⟩,Z3351⟩,⟨⟨(R u76 Z610 76),Z4782,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨(R u91 Z1611 91),Z5766,(R u91 Z1611 91),(R u91 Z1611 91)⟩,⟨(R Z2482 u128 128),(R (R Z7323 u16 16) u30 30),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3614⟩,⟨⟨(R Z934 u90 90),(R Z5083 u78 78),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1862,(R (R Z6260 u16 16) u30 30),Z1862,Z1862⟩,⟨(R u118 (R u113 Z2708 113) 118),(R (R Z7467 u64 64) u128 128),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3980 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z999,(R Z5148 u78 78),Z999,Z999⟩,⟨(R u109 Z1925 109),(R (R Z6446 u64 64) u128 128),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u118 Z2777 118),Z7612,(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨(R u65 Z226 65),Z4270,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1192 87),Z5290,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u120 Z2092 120),(R (R Z6868 u64 64) u128 128),(R u120 Z2092 120),(R u120 Z2092 120)⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z369,Z4648,Z369,Z369⟩,⟨Z1494,Z5487,Z1494,Z1494⟩,⟨(R u109 Z2313 109),(R Z7175 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3413⟩,⟨⟨(R Z693 u16 16),Z4854,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R Z1676 u88 88) u128 128),Z5809,(R (R Z1676 u88 88) u128 128),(R (R Z1676 u88 88) u128 128)⟩,⟨(R u113 Z2517 113),(R Z7356 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3679⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4027,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1025,(R Z5170 u78 78),Z1025,Z1025⟩,⟨(R u118 Z1983 118),(R (R (R Z6599 u30 30) u64 64) u128 128),(R u118 Z1983 118),(R u118 Z1983 118)⟩,⟨(R u120 Z2819 120),(R (R (R Z7681 u64 64) u88 88) u128 128),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z270,Z4340,Z270,Z270⟩,⟨(R (R Z1226 u23 23) u56 56),Z5325,(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨Z2178,(R (R Z6923 u16 16) u30 30),Z2178,Z2178⟩,Z3158⟩,⟨⟨Z397,Z4703,Z397,Z397⟩,⟨Z1516,Z5715,Z1516,Z1516⟩,⟨(R u45 Z2334 45),Z7238,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3496⟩,⟨⟨(R Z776 u75 75),Z4881,(R Z776 u75 75),(R Z776 u75 75)⟩,⟨Z1771,Z5852,Z1771,Z1771⟩,⟨(R u118 (R u113 Z2554 113) 118),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4150 u78 78),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u87 Z1070 87),Z5202,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z2043,(R (R Z6763 u64 64) u128 128),Z2043,Z2043⟩,⟨Z2942,(R (R (R Z7740 u30 30) u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨Z304,Z4548,Z304,Z304⟩,⟨(R u26 Z1323 26),Z5392,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u43 Z2223 43),(R (R (R Z6981 u64 64) u88 88) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z481 u12 12),(R Z4762 u78 78),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1588,Z5745,Z1588,Z1588⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7295 u16 16) u88 88),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3547⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5066 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1828 107),(R (R Z6097 u64 64) u128 128),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2626,Z7438,Z2626,Z2626⟩,Z3799⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4192,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1127,Z5261,Z1127,Z1127⟩,⟨(R Z2072 u56 56),(R Z6794 u88 88),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R (R Z2998 u90 90) u124 124),(R (R Z7807 u64 64) u128 128),(R (R Z2998 u90 90) u124 124),(R (R Z2998 u90 90) u124 124)⟩⟩,⟨⟨(R u87 Z336 87),Z4586,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u91 (R Z1412 u75 75) 91),Z5463,(R u91 (R Z1412 u75 75) 91),(R u91 (R Z1412 u75 75) 91)⟩,⟨(R u43 Z2247 43),(R (R Z7030 u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3359⟩,⟨⟨(R u76 (R Z614 u75 75) 76),Z4793,(R u76 (R Z614 u75 75) 76),(R u76 (R Z614 u75 75) 76)⟩,⟨(R u91 (R u87 Z1616 87) 91),Z5772,(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,⟨(R Z2486 u128 128),(R (R Z7332 u16 16) u88 88),(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3618⟩,⟨⟨(R u91 (R u87 Z967 87) 91),(R Z5092 u78 78),(R u91 (R u87 Z967 87) 91),(R u91 (R u87 Z967 87) 91)⟩,⟨Z1875,(R (R (R Z6289 u16 16) u64 64) u128 128),Z1875,Z1875⟩,⟨(R u113 Z2718 113),(R (R Z7488 u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3879,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u91 (R u87 Z980 87) 91),(R Z5097 u78 78),(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨Z1883,Z6306,Z1883,Z1883⟩,⟨(R u120 (R u118 Z2763 118) 120),(R (R Z7530 u64 64) u128 128),(R u120 (R u118 Z2763 118) 120),(R u120 (R u118 Z2763 118) 120)⟩⟩,⟨⟨(R u76 Z184 76),Z4220,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u118 Z1139 118),Z5268,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u120 Z2081 120),(R Z6824 u88 88),(R u120 Z2081 120),(R u120 Z2081 120)⟩,(R u107 (R u91 Z3041 91) 107)⟩,⟨⟨(R u87 Z346 87),Z4613,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u60 Z1431 60),Z5468,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u107 (R u76 Z2272 76) 107),(R (R Z7081 u64 64) u128 128),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,Z3382⟩,⟨⟨(R u45 Z625 45),Z4803,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R (R Z1646 u16 16) u30 30),Z5781,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u113 Z2506 113),(R (R Z7337 u16 16) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3991,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1004,(R Z5155 u78 78),Z1004,Z1004⟩,⟨Z1956,(R (R (R Z6490 u64 64) u88 88) u128 128),Z1956,Z1956⟩,⟨Z2787,(R Z7646 u88 88),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z237 65),Z4284,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R u87 Z1197 87) u88 88),Z5298,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6889 u88 88),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u45 Z3119 45)⟩,⟨⟨(R Z378 u16 16),Z4668,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1499,Z5494,Z1499,Z1499⟩,⟨(R u109 Z2323 109),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3456⟩,⟨⟨Z724,Z4861,Z724,Z724⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5823,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2524 49),(R (R Z7364 u16 16) u30 30),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4044,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1036 u88 88),(R Z5177 u78 78),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1991,(R (R Z6712 u64 64) u128 128),Z1991,Z1991⟩,⟨(R u87 Z2828 87),(R (R Z7696 u64 64) u128 128),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z277,Z4366,Z277,Z277⟩,⟨(R u91 Z1296 91),Z5371,(R u91 Z1296 91),(R u91 Z1296 91)⟩,⟨Z2204,(R Z6937 u30 30),Z2204,Z2204⟩,(R u118 Z3189 118)⟩,⟨⟨(R Z405 u88 88),Z4730,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1554,Z5724,Z1554,Z1554⟩,⟨(R u45 Z2339 45),(R Z7248 u30 30),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3506⟩,⟨⟨Z812,Z4892,Z812,Z812⟩,⟨Z1779,Z5972,Z1779,Z1779⟩,⟨(R u49 Z2576 49),(R Z7414 u30 30),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4160 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u87 Z1082 87),Z5212,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2049,(R Z6771 u16 16),Z2049,Z2049⟩,⟨(R u60 (R u26 Z2959 26) 60),(R Z7774 u30 30),(R u60 (R u26 Z2959 26) 60),(R u60 (R u26 Z2959 26) 60)⟩⟩,⟨⟨(R Z321 u23 23),Z4560,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R (R u26 Z1333 26) u30 30),Z5403,(R (R u26 Z1333 26) u30 30),(R (R u26 Z1333 26) u30 30)⟩,⟨(R u107 Z2228 107),(R (R Z7000 u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u43 Z530 43),Z4769,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u91 (R u87 Z1603 87) 91),Z5755,(R u91 (R u87 Z1603 87) 91),(R u91 (R u87 Z1603 87) 91)⟩,⟨Z2435,(R Z7304 u16 16),Z2435,Z2435⟩,Z3589⟩,⟨⟨Z906,(R Z5073 u78 78),Z906,Z906⟩,⟨Z1849,(R (R Z6232 u64 64) u128 128),Z1849,Z1849⟩,⟨(R u120 Z2661 120),Z7448,(R u120 Z2661 120),(R u120 Z2661 120)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3883,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z991,(R Z5139 u78 78),Z991,Z991⟩,⟨Z1887,Z6342,Z1887,Z1887⟩,⟨(R u118 Z2770 118),(R (R (R Z7577 u64 64) u88 88) u128 128),(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨Z190,Z4234,Z190,Z190⟩,⟨(R u87 Z1185 87),Z5275,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u120 Z2085 120),(R (R Z6847 u64 64) u128 128),(R u120 Z2085 120),(R u120 Z2085 120)⟩,(R u60 Z3054 60)⟩,⟨⟨Z356,Z4620,Z356,Z356⟩,⟨(R u76 Z1456 76),Z5475,(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u45 Z2299 45),(R (R Z7136 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3392⟩,⟨⟨(R u109 Z657 109),Z4807,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5794,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2510 113),(R (R (R (R Z7342 u16 16) u64 64) u88 88) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4010,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1008,(R Z5159 u78 78),Z1008,Z1008⟩,⟨(R Z1967 u54 54),(R (R Z6532 u64 64) u128 128),(R Z1967 u54 54),(R Z1967 u54 54)⟩,⟨(R (R Z2810 u23 23) u56 56),(R (R Z7653 u30 30) u88 88),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨Z256,Z4306,Z256,Z256⟩,⟨Z1213,Z5306,Z1213,Z1213⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6908 u30 30),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u109 Z3139 109)⟩,⟨⟨Z383,Z4676,Z383,Z383⟩,⟨Z1506,Z5502,Z1506,Z1506⟩,⟨(R u109 Z2327 109),Z7195,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3464⟩,⟨⟨(R Z749 u16 16),Z4867,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1743,Z5831,Z1743,Z1743⟩,⟨(R u49 Z2531 49),(R Z7375 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4124 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1040 u88 88),(R Z5185 u78 78),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2017,(R Z6722 u30 30),Z2017,Z2017⟩,⟨(R u120 Z2872 120),(R (R Z7722 u64 64) u128 128),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R Z294 u78 78),Z4520,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u26 Z1310 26),Z5375,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u43 Z2213 43),(R (R Z6945 u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u118 Z3202 118)⟩,⟨⟨(R u65 Z440 65),(R Z4752 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1569 u78 78),Z5731,(R Z1569 u78 78),(R Z1569 u78 78)⟩,⟨(R u109 Z2360 109),(R Z7257 u30 30),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3521⟩,⟨⟨(R u76 Z822 76),Z4903,(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1784,(R Z6040 u16 16),Z1784,Z1784⟩,⟨(R u113 Z2603 113),(R (R Z7425 u30 30) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3763⟩⟩,⟨⟨⟨Z164,(R Z4170 u78 78),Z164,Z164⟩,⟨Z1096,Z5216,Z1096,Z1096⟩,⟨Z2054,Z6779,Z2054,Z2054⟩,⟨Z2978,(R Z7780 u30 30),Z2978,Z2978⟩⟩,⟨⟨(R u87 Z329 87),Z4568,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u91 Z1391 91),Z5411,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u107 Z2235 107),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3321⟩,⟨⟨(R u76 Z605 76),Z4776,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u87 Z1607 87),Z5761,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7311 u16 16) u30 30),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3608⟩,⟨⟨(R Z931 u90 90),(R Z5080 u78 78),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1858,(R Z6252 u16 16),Z1858,Z1858⟩,⟨(R Z2678 u124 124),(R Z7456 u30 30),(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3934,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z995,(R Z5143 u78 78),Z995,Z995⟩,⟨(R u45 Z1892 45),(R Z6356 u88 88),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u120 (R u118 Z2774 118) 120),(R Z7603 u30 30),(R u120 (R u118 Z2774 118) 120),(R u120 (R u118 Z2774 118) 120)⟩⟩,⟨⟨(R u1 Z206 1),Z4252,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1189 87),Z5283,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u120 Z2089 120),(R Z6854 u30 30),(R u120 Z2089 120),(R u120 Z2089 120)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z363,Z4632,Z363,Z363⟩,⟨(R Z1490 u30 30),Z5482,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 Z2310 45),(R (R Z7162 u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3397⟩,⟨⟨(R u109 Z664 109),Z4849,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1672 u88 88),Z5802,(R Z1672 u88 88),(R Z1672 u88 88)⟩,⟨(R u113 Z2514 113),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4020,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1018,(R Z5165 u78 78),Z1018,Z1018⟩,⟨(R u118 Z1979 118),(R Z6572 u30 30),(R u118 Z1979 118),(R u118 Z1979 118)⟩,⟨(R u120 Z2816 120),(R (R (R Z7666 u64 64) u88 88) u128 128),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z267,Z4330,Z267,Z267⟩,⟨(R (R Z1223 u23 23) u56 56),Z5320,(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨Z2175,(R Z6919 u16 16),Z2175,Z2175⟩,(R u109 Z3147 109)⟩,⟨⟨Z390,Z4692,Z390,Z390⟩,⟨Z1513,Z5710,Z1513,Z1513⟩,⟨(R u45 Z2331 45),(R (R Z7226 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3489⟩,⟨⟨(R Z772 u75 75),Z4875,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨Z1768,Z5842,Z1768,Z1768⟩,⟨(R u113 Z2551 113),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4132 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1064 u23 23),Z5197,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z2022,(R Z6736 u88 88),Z2022,Z2022⟩,⟨(R u113 Z2924 113),(R Z7733 u30 30),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z298 u78 78),Z4532,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u26 Z1317 26),Z5381,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u43 Z2218 43),(R (R Z6973 u30 30) u88 88),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z3211⟩,⟨⟨(R u26 Z465 26),(R Z4759 u78 78),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1575,Z5738,Z1575,Z1575⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7286 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3531⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5063 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1818 107),Z6073,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2613 113),(R (R (R Z7433 u64 64) u88 88) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z4186 u78 78),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R Z1116 u30 30),Z5258,(R Z1116 u30 30),(R Z1116 u30 30)⟩,⟨Z2062,Z6786,Z2062,Z2062⟩,⟨(R (R Z2995 u90 90) u124 124),(R (R (R Z7790 u30 30) u64 64) u128 128),(R (R Z2995 u90 90) u124 124),(R (R Z2995 u90 90) u124 124)⟩⟩,⟨⟨Z333,Z4572,Z333,Z333⟩,⟨(R u91 (R Z1409 u75 75) 91),Z5458,(R u91 (R Z1409 u75 75) 91),(R u91 (R Z1409 u75 75) 91)⟩,⟨(R u43 Z2243 43),Z7022,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3352⟩,⟨⟨(R u76 Z611 76),Z4783,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u87 Z1612 87),Z5767,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨Z2483,(R Z7325 u16 16),Z2483,Z2483⟩,Z3615⟩,⟨⟨(R (R Z957 u23 23) u27 27),(R Z5086 u78 78),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1866,(R Z6261 u16 16),Z1866,Z1866⟩,⟨(R u118 (R u113 Z2712 113) 118),(R (R Z7473 u64 64) u128 128),(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3984,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1000,(R Z5149 u78 78),Z1000,Z1000⟩,⟨(R u109 Z1930 109),(R (R Z6448 u64 64) u128 128),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u118 Z2778 118),(R (R Z7632 u64 64) u128 128),(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨(R u65 Z227 65),Z4272,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1193 87),Z5291,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2093,(R (R Z6873 u64 64) u128 128),Z2093,Z2093⟩,Z3105⟩,⟨⟨Z372,Z4649,Z372,Z372⟩,⟨Z1495,Z5488,Z1495,Z1495⟩,⟨(R u109 Z2315 109),(R (R Z7176 u16 16) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3451⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4857,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R (R Z1677 u88 88) u128 128),Z5810,(R (R Z1677 u88 88) u128 128),(R (R Z1677 u88 88) u128 128)⟩,⟨(R u113 Z2518 113),(R Z7360 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4028,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1029,(R Z5171 u78 78),Z1029,Z1029⟩,⟨(R u118 Z1985 118),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u118 Z1985 118),(R u118 Z1985 118)⟩,⟨(R u120 (R u87 Z2820 87) 120),(R (R (R Z7687 u64 64) u88 88) u128 128),(R u120 (R u87 Z2820 87) 120),(R u120 (R u87 Z2820 87) 120)⟩⟩,⟨⟨Z271,Z4348,Z271,Z271⟩,⟨(R Z1227 u56 56),Z5326,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2197,(R Z6925 u16 16),Z2197,Z2197⟩,(R (R (R Z3180 u30 30) u54 54) u64 64)⟩,⟨⟨(R Z400 u88 88),Z4704,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1517,Z5716,Z1517,Z1517⟩,⟨(R u45 Z2335 45),(R Z7239 u30 30),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3498⟩,⟨⟨(R u76 Z808 76),Z4882,(R u76 Z808 76),(R u76 Z808 76)⟩,⟨Z1772,Z5855,Z1772,Z1772⟩,⟨(R u118 (R u113 Z2555 113) 118),(R Z7399 u88 88),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4152 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z1071 87),Z5203,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2044,(R Z6764 u16 16),Z2044,Z2044⟩,⟨Z2946,(R (R Z7747 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z307,Z4552,Z307,Z307⟩,⟨(R u26 Z1327 26),Z5395,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u43 Z2224 43),(R Z6983 u30 30),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u76 Z489 76),(R Z4763 u78 78),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R (R Z1593 u23 23) u27 27),Z5746,(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7296 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3550⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5067 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1830 107),(R (R Z6098 u64 64) u128 128),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2628,Z7442,Z2628,Z2628⟩,Z3800⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4210,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u118 Z1128 118),Z5262,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z2077,Z6801,Z2077,Z2077⟩,⟨Z2999,(R (R Z7822 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u87 Z340 87),Z4588,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1413,Z5464,Z1413,Z1413⟩,⟨(R u60 (R u43 Z2248 43) 60),(R (R Z7036 u64 64) u128 128),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,Z3372⟩,⟨⟨(R u76 (R Z615 u75 75) 76),Z4794,(R u76 (R Z615 u75 75) 76),(R u76 (R Z615 u75 75) 76)⟩,⟨(R u91 Z1617 91),Z5773,(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R u49 Z2490 49),(R (R Z7333 u16 16) u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3619⟩,⟨⟨(R u87 Z969 87),(R Z5093 u78 78),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1876,(R (R (R Z6290 u16 16) u64 64) u128 128),Z1876,Z1876⟩,⟨(R u113 Z2719 113),(R Z7502 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3880,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u91 Z982 91),(R Z5100 u78 78),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1884,Z6308,Z1884,Z1884⟩,⟨(R u120 (R u118 Z2764 118) 120),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u120 (R u118 Z2764 118) 120),(R u120 (R u118 Z2764 118) 120)⟩⟩,⟨⟨(R u76 Z185 76),Z4224,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u118 Z1140 118),Z5269,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2082,(R (R (R Z6828 u64 64) u88 88) u128 128),Z2082,Z2082⟩,(R u107 Z3042 107)⟩,⟨⟨Z348,Z4615,Z348,Z348⟩,⟨(R u91 Z1444 91),Z5471,(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨(R u107 Z2273 107),(R (R Z7109 u30 30) u88 88),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3385⟩,⟨⟨(R u45 Z627 45),Z4804,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5782,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2507 113),(R (R Z7338 u16 16) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3652⟩⟩,⟨⟨⟨Z35,Z3992,Z35,Z35⟩,⟨Z1005,(R Z5156 u78 78),Z1005,Z1005⟩,⟨Z1961,(R (R (R Z6492 u64 64) u88 88) u128 128),Z1961,Z1961⟩,⟨Z2801,(R Z7647 u88 88),Z2801,Z2801⟩⟩,⟨⟨(R u65 Z239 65),Z4293,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R u87 Z1198 87) u88 88),Z5301,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6895,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R u45 Z3121 45)⟩,⟨⟨(R Z379 u16 16),Z4672,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1500,Z5497,Z1500,Z1500⟩,⟨(R u109 Z2324 109),Z7191,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3458⟩,⟨⟨(R Z746 u16 16),Z4862,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5826,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2525 49),(R (R Z7365 u16 16) u30 30),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4046,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1037 u88 88),(R Z5178 u78 78),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1996,Z6713,Z1996,Z1996⟩,⟨(R u87 Z2833 87),(R Z7697 u30 30),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z285,Z4368,Z285,Z285⟩,⟨Z1299,Z5372,Z1299,Z1299⟩,⟨Z2205,Z6939,Z2205,Z2205⟩,Z3191⟩,⟨⟨(R u1 Z408 1),Z4731,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1560,Z5726,Z1560,Z1560⟩,⟨(R u109 Z2356 109),Z7251,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3509⟩,⟨⟨Z813,Z4893,Z813,Z813⟩,⟨Z1780,Z5976,Z1780,Z1780⟩,⟨(R u49 Z2579 49),Z7417,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3760⟩⟩,⟨⟨⟨(R Z139 u75 75),(R Z4164 u78 78),(R Z139 u75 75),(R Z139 u75 75)⟩,⟨(R u87 Z1083 87),Z5213,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2050,(R Z6773 u16 16),Z2050,Z2050⟩,⟨(R u60 (R u26 Z2961 26) 60),(R (R (R Z7775 u30 30) u64 64) u128 128),(R u60 (R u26 Z2961 26) 60),(R u60 (R u26 Z2961 26) 60)⟩⟩,⟨⟨(R Z323 u23 23),Z4562,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u91 Z1387 91),Z5406,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u107 Z2229 107),(R Z7003 u30 30),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R Z3262 u128 128)⟩,⟨⟨(R u76 Z602 76),Z4773,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u91 Z1604 91),Z5756,(R u91 Z1604 91),(R u91 Z1604 91)⟩,⟨(R Z2457 u16 16),(R Z7305 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3591⟩,⟨⟨Z922,(R Z5077 u78 78),Z922,Z922⟩,⟨Z1850,(R Z6236 u16 16),Z1850,Z1850⟩,⟨(R u120 Z2666 120),Z7451,(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3884,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z992,(R Z5140 u78 78),Z992,Z992⟩,⟨Z1888,Z6344,Z1888,Z1888⟩,⟨(R u120 (R u118 Z2771 118) 120),(R (R Z7587 u64 64) u128 128),(R u120 (R u118 Z2771 118) 120),(R u120 (R u118 Z2771 118) 120)⟩⟩,⟨⟨Z194,Z4236,Z194,Z194⟩,⟨(R u87 Z1186 87),Z5276,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2086,(R Z6849 u30 30),Z2086,Z2086⟩,(R u60 Z3067 60)⟩,⟨⟨Z357,Z4624,Z357,Z357⟩,⟨Z1466,Z5476,Z1466,Z1466⟩,⟨(R u45 Z2300 45),(R Z7139 u30 30),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3393⟩,⟨⟨(R u109 Z659 109),Z4808,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1652,Z5795,Z1652,Z1652⟩,⟨(R u113 Z2511 113),(R (R Z7344 u16 16) u30 30),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3658⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4012,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1009,(R Z5160 u78 78),Z1009,Z1009⟩,⟨(R Z1968 u54 54),Z6564,(R Z1968 u54 54),(R Z1968 u54 54)⟩,⟨(R (R Z2811 u23 23) u56 56),(R (R Z7654 u30 30) u88 88),(R (R Z2811 u23 23) u56 56),(R (R Z2811 u23 23) u56 56)⟩⟩,⟨⟨Z261,Z4308,Z261,Z261⟩,⟨Z1215,Z5312,Z1215,Z1215⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6910,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u109 Z3141 109)⟩,⟨⟨Z384,Z4685,Z384,Z384⟩,⟨Z1507,Z5508,Z1507,Z1507⟩,⟨(R u109 Z2328 109),Z7196,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3465⟩,⟨⟨Z752,Z4870,Z752,Z752⟩,⟨Z1744,Z5837,Z1744,Z1744⟩,⟨(R u49 Z2532 49),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4126 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1041 u88 88),(R Z5186 u78 78),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2018,Z6724,Z2018,Z2018⟩,⟨(R u120 (R u118 Z2878 118) 120),(R (R Z7726 u64 64) u128 128),(R u120 (R u118 Z2878 118) 120),(R u120 (R u118 Z2878 118) 120)⟩⟩,⟨⟨(R Z295 u78 78),Z4524,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u26 Z1311 26),Z5376,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u43 Z2214 43),(R Z6962 u30 30),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3203⟩,⟨⟨(R u65 Z449 65),(R Z4753 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1570 u78 78) u90 90),Z5732,(R (R Z1570 u78 78) u90 90),(R (R Z1570 u78 78) u90 90)⟩,⟨(R u109 Z2361 109),(R Z7263 u30 30),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3524⟩,⟨⟨Z823,(R Z5057 u78 78),Z823,Z823⟩,⟨(R u43 Z1789 43),(R Z6053 u88 88),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2604 113),(R Z7426 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3764⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4172 u78 78),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1098,Z5217,Z1098,Z1098⟩,⟨Z2056,(R Z6781 u88 88),Z2056,Z2056⟩,⟨Z2989,(R (R (R Z7781 u30 30) u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨Z330,Z4569,Z330,Z330⟩,⟨(R u91 Z1395 91),Z5417,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u107 Z2238 107),(R (R Z7015 u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3322⟩,⟨⟨(R u76 Z608 76),Z4778,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u91 (R u87 Z1609 87) 91),Z5762,(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,⟨Z2476,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2476,Z2476⟩,Z3609⟩,⟨⟨Z932,(R Z5081 u78 78),Z932,Z932⟩,⟨Z1859,(R Z6256 u16 16),Z1859,Z1859⟩,⟨Z2681,(R Z7459 u30 30),Z2681,Z2681⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3954,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z996,(R Z5146 u78 78),Z996,Z996⟩,⟨(R u109 Z1918 109),Z6364,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u120 (R u118 Z2775 118) 120),(R (R (R Z7604 u30 30) u64 64) u128 128),(R u120 (R u118 Z2775 118) 120),(R u120 (R u118 Z2775 118) 120)⟩⟩,⟨⟨(R u65 Z221 65),Z4254,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1190 87),Z5286,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2090,(R (R (R Z6855 u30 30) u64 64) u128 128),Z2090,Z2090⟩,(R u60 Z3076 60)⟩,⟨⟨Z365,Z4644,Z365,Z365⟩,⟨(R Z1491 u30 30),Z5483,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u45 Z2311 45),(R (R Z7172 u64 64) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3399⟩,⟨⟨(R Z665 u78 78),Z4850,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R (R Z1673 u88 88) u128 128),Z5805,(R (R Z1673 u88 88) u128 128),(R (R Z1673 u88 88) u128 128)⟩,⟨(R u113 Z2515 113),(R (R Z7353 u16 16) u30 30),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4025,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1019,(R Z5166 u78 78),Z1019,Z1019⟩,⟨(R u118 Z1981 118),(R (R (R Z6597 u30 30) u64 64) u128 128),(R u118 Z1981 118),(R u118 Z1981 118)⟩,⟨(R u120 (R u87 Z2817 87) 120),(R (R (R Z7672 u64 64) u88 88) u128 128),(R u120 (R u87 Z2817 87) 120),(R u120 (R u87 Z2817 87) 120)⟩⟩,⟨⟨Z268,Z4332,Z268,Z268⟩,⟨(R (R Z1224 u23 23) u56 56),Z5321,(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨Z2176,(R (R Z6920 u16 16) u88 88),Z2176,Z2176⟩,(R u109 Z3150 109)⟩,⟨⟨Z392,Z4701,Z392,Z392⟩,⟨Z1514,Z5711,Z1514,Z1514⟩,⟨(R u45 Z2332 45),(R Z7232 u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3491⟩,⟨⟨(R Z773 u75 75),Z4877,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1769,Z5845,Z1769,Z1769⟩,⟨(R u113 Z2552 113),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4146 u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1065 u23 23),Z5198,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2029,(R Z6739 u30 30),Z2029,Z2029⟩,⟨(R u113 Z2928 113),(R Z7735 u30 30),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z299 u78 78),Z4534,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u26 Z1321 26),Z5389,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u43 Z2221 43),(R Z6976 u88 88),(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z3226⟩,⟨⟨(R u26 Z476 26),(R Z4760 u78 78),(R u26 Z476 26),(R u26 Z476 26)⟩,⟨Z1576,Z5741,Z1576,Z1576⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7292 u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3545⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5064 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z1819 107),Z6094,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2616 113),Z7434,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3794⟩⟩,⟨⟨⟨Z174,(R Z4188 u78 78),Z174,Z174⟩,⟨(R (R Z1121 u30 30) u54 54),Z5259,(R (R Z1121 u30 30) u54 54),(R (R Z1121 u30 30) u54 54)⟩,⟨Z2064,Z6788,Z2064,Z2064⟩,⟨(R (R Z2996 u90 90) u124 124),(R (R (R Z7795 u30 30) u64 64) u128 128),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R u87 Z334 87),Z4582,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u91 (R Z1410 u75 75) 91),Z5459,(R u91 (R Z1410 u75 75) 91),(R u91 (R Z1410 u75 75) 91)⟩,⟨(R u43 Z2244 43),Z7025,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3353⟩,⟨⟨(R u76 (R Z612 u75 75) 76),Z4784,(R u76 (R Z612 u75 75) 76),(R u76 (R Z612 u75 75) 76)⟩,⟨Z1614,Z5768,Z1614,Z1614⟩,⟨(R Z2484 u128 128),(R Z7330 u16 16),(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3616⟩,⟨⟨(R (R Z958 u23 23) u27 27),(R Z5087 u78 78),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1867,(R Z6285 u16 16),Z1867,Z1867⟩,⟨(R u118 (R u113 Z2713 113) 118),(R (R Z7478 u64 64) u128 128),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3988,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1001,(R Z5150 u78 78),Z1001,Z1001⟩,⟨(R u109 Z1931 109),(R Z6456 u88 88),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u118 Z2779 118),(R Z7637 u88 88),(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨(R u65 Z231 65),Z4274,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1194 87),Z5292,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u120 Z2094 120),(R (R Z6877 u64 64) u128 128),(R u120 Z2094 120),(R u120 Z2094 120)⟩,(R u45 Z3108 45)⟩,⟨⟨(R Z374 u16 16),Z4651,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1496,Z5489,Z1496,Z1496⟩,⟨(R u109 Z2316 109),(R Z7177 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3452⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4858,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1678,Z5816,Z1678,Z1678⟩,⟨(R u113 Z2519 113),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4030,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1030,(R Z5172 u78 78),Z1030,Z1030⟩,⟨(R u118 Z1986 118),(R (R Z6650 u64 64) u128 128),(R u118 Z1986 118),(R u118 Z1986 118)⟩,⟨(R u120 Z2821 120),(R Z7688 u30 30),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z272,Z4352,Z272,Z272⟩,⟨Z1254,Z5363,Z1254,Z1254⟩,⟨Z2201,(R Z6926 u16 16),Z2201,Z2201⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R Z402 u88 88),Z4706,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1518,Z5719,Z1518,Z1518⟩,⟨(R u45 Z2336 45),Z7242,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3500⟩,⟨⟨(R u76 Z809 76),Z4883,(R u76 Z809 76),(R u76 Z809 76)⟩,⟨Z1774,Z5856,Z1774,Z1774⟩,⟨(R u113 Z2556 113),Z7401,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4154 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1072 87),Z5206,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2046,(R Z6766 u16 16),Z2046,Z2046⟩,⟨(R u60 Z2949 60),(R (R Z7758 u64 64) u128 128),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z309,Z4554,Z309,Z309⟩,⟨(R (R u26 Z1328 26) u30 30),Z5396,(R (R u26 Z1328 26) u30 30),(R (R u26 Z1328 26) u30 30)⟩,⟨(R u43 Z2225 43),(R (R Z6991 u64 64) u128 128),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u76 Z500 76),(R Z4766 u78 78),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u91 Z1599 91),Z5752,(R u91 Z1599 91),(R u91 Z1599 91)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7298 u16 16) u30 30),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3564⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5068 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1833,(R (R Z6100 u64 64) u128 128),Z1833,Z1833⟩,⟨(R u60 Z2648 60),(R (R Z7443 u64 64) u128 128),(R u60 Z2648 60),(R u60 Z2648 60)⟩,Z3818⟩⟩,⟨⟨⟨Z180,Z4212,Z180,Z180⟩,⟨(R u118 Z1130 118),Z5263,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨(R u120 Z2078 120),(R (R Z6805 u64 64) u128 128),(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u60 (R u43 Z3005 43) 60),(R (R Z7826 u64 64) u128 128),(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨(R u87 Z342 87),Z4592,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u26 Z1424 26),Z5465,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R (R Z7056 u16 16) u88 88),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3373⟩,⟨⟨(R u76 (R Z616 u75 75) 76),Z4797,(R u76 (R Z616 u75 75) 76),(R u76 (R Z616 u75 75) 76)⟩,⟨(R u87 Z1618 87),Z5774,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u49 Z2491 49),(R (R (R Z7334 u16 16) u30 30) u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3620⟩,⟨⟨(R u91 Z970 91),(R Z5094 u78 78),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1877,(R (R (R Z6292 u16 16) u64 64) u128 128),Z1877,Z1877⟩,⟨(R u113 Z2725 113),(R Z7507 u88 88),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3881,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z989,(R Z5101 u78 78),Z989,Z989⟩,⟨Z1885,Z6312,Z1885,Z1885⟩,⟨(R u118 Z2768 118),(R (R Z7569 u30 30) u88 88),(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩,⟨⟨Z186,Z4228,Z186,Z186⟩,⟨(R u118 Z1141 118),Z5271,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u120 Z2083 120),(R (R Z6838 u64 64) u128 128),(R u120 Z2083 120),(R u120 Z2083 120)⟩,(R u107 (R u91 Z3044 91) 107)⟩,⟨⟨Z353,Z4616,Z353,Z353⟩,⟨(R u91 (R u76 Z1445 76) 91),Z5472,(R u91 (R u76 Z1445 76) 91),(R u91 (R u76 Z1445 76) 91)⟩,⟨(R u107 (R u76 Z2275 76) 107),(R Z7112 u88 88),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,Z3388⟩,⟨⟨(R u45 Z628 45),Z4805,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5788,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2508 113),(R (R Z7340 u16 16) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3653⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4006,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1006,(R Z5157 u78 78),Z1006,Z1006⟩,⟨(R Z1964 u54 54),Z6496,(R Z1964 u54 54),(R Z1964 u54 54)⟩,⟨Z2804,(R Z7650 u88 88),Z2804,Z2804⟩⟩,⟨⟨Z247,Z4295,Z247,Z247⟩,⟨(R (R u87 Z1199 87) u88 88),Z5302,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z6900 u64 64) u128 128),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u109 Z3134 109)⟩,⟨⟨Z380,Z4673,Z380,Z380⟩,⟨Z1501,Z5498,Z1501,Z1501⟩,⟨(R u109 Z2325 109),Z7192,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3460⟩,⟨⟨(R Z747 u16 16),Z4863,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1731,Z5827,Z1731,Z1731⟩,⟨(R u49 Z2526 49),(R (R Z7368 u16 16) u30 30),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4048,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1038 u88 88),(R Z5181 u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2006,(R Z6715 u16 16),Z2006,Z2006⟩,⟨(R u120 (R u118 Z2867 118) 120),(R Z7703 u30 30),(R u120 (R u118 Z2867 118) 120),(R u120 (R u118 Z2867 118) 120)⟩⟩,⟨⟨Z286,Z4514,Z286,Z286⟩,⟨(R Z1305 u90 90),Z5373,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2206,Z6940,Z2206,Z2206⟩,(R u118 Z3193 118)⟩,⟨⟨(R u1 Z414 1),Z4732,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1566 u78 78) u90 90),Z5727,(R (R Z1566 u78 78) u90 90),(R (R Z1566 u78 78) u90 90)⟩,⟨(R u109 Z2357 109),Z7255,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3517⟩,⟨⟨(R u76 Z820 76),Z4896,(R u76 Z820 76),(R u76 Z820 76)⟩,⟨Z1781,(R Z5984 u88 88),Z1781,Z1781⟩,⟨(R u49 Z2588 49),(R (R Z7422 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3761⟩⟩,⟨⟨⟨Z141,(R Z4166 u78 78),Z141,Z141⟩,⟨Z1093,Z5214,Z1093,Z1093⟩,⟨Z2051,(R Z6774 u16 16),Z2051,Z2051⟩,⟨(R u60 (R u26 Z2962 26) 60),(R Z7776 u30 30),(R u60 (R u26 Z2962 26) 60),(R u60 (R u26 Z2962 26) 60)⟩⟩,⟨⟨(R Z324 u23 23),Z4564,(R Z324 u23 23),(R Z324 u23 23)⟩,⟨(R u91 Z1388 91),Z5407,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u107 Z2232 107),(R Z7004 u30 30),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3263⟩,⟨⟨(R u76 Z603 76),Z4774,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u91 Z1605 91),Z5759,(R u91 Z1605 91),(R u91 Z1605 91)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z7306 u16 16) u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3595⟩,⟨⟨Z925,(R Z5078 u78 78),Z925,Z925⟩,⟨Z1853,(R Z6244 u16 16),Z1853,Z1853⟩,⟨(R u120 Z2667 120),(R (R Z7452 u64 64) u128 128),(R u120 Z2667 120),(R u120 Z2667 120)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3885,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z993,(R Z5141 u78 78),Z993,Z993⟩,⟨Z1889,(R (R Z6346 u64 64) u128 128),Z1889,Z1889⟩,⟨(R u120 (R u118 Z2772 118) 120),(R Z7588 u30 30),(R u120 (R u118 Z2772 118) 120),(R u120 (R u118 Z2772 118) 120)⟩⟩,⟨⟨(R u1 Z195 1),Z4246,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1187 87),Z5279,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u120 Z2087 120),(R Z6850 u30 30),(R u120 Z2087 120),(R u120 Z2087 120)⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z359,Z4626,Z359,Z359⟩,⟨Z1477,Z5479,Z1477,Z1477⟩,⟨(R u45 Z2301 45),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3394⟩,⟨⟨(R u109 Z660 109),Z4811,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1654,Z5796,Z1654,Z1654⟩,⟨(R u113 Z2512 113),(R Z7347 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3660⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4016,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1015,(R Z5163 u78 78),Z1015,Z1015⟩,⟨(R u118 Z1972 118),(R (R Z6566 u64 64) u128 128),(R u118 Z1972 118),(R u118 Z1972 118)⟩,⟨(R (R Z2812 u23 23) u56 56),(R (R Z7655 u30 30) u88 88),(R (R Z2812 u23 23) u56 56),(R (R Z2812 u23 23) u56 56)⟩⟩,⟨⟨Z262,Z4312,Z262,Z262⟩,⟨Z1218,Z5316,Z1218,Z1218⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6916 u64 64) u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u109 Z3143 109)⟩,⟨⟨Z386,Z4687,Z386,Z386⟩,⟨Z1509,Z5708,Z1509,Z1509⟩,⟨Z2329,Z7200,Z2329,Z2329⟩,Z3467⟩,⟨⟨Z753,Z4871,Z753,Z753⟩,⟨Z1754,Z5838,Z1754,Z1754⟩,⟨(R u118 (R u113 Z2549 113) 118),(R Z7377 u16 16),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,Z3713⟩⟩,⟨⟨⟨Z87,(R Z4128 u78 78),Z87,Z87⟩,⟨Z1042,(R Z5192 u78 78),Z1042,Z1042⟩,⟨Z2020,(R (R Z6730 u64 64) u128 128),Z2020,Z2020⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R Z7731 u64 64) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨Z296,Z4528,Z296,Z296⟩,⟨(R u26 Z1315 26),Z5377,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u43 Z2216 43),Z6969,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u118 Z3204 118)⟩,⟨⟨(R Z455 u75 75),(R Z4757 u78 78),(R Z455 u75 75),(R Z455 u75 75)⟩,⟨(R (R Z1571 u78 78) u90 90),Z5733,(R (R Z1571 u78 78) u90 90),(R (R Z1571 u78 78) u90 90)⟩,⟨(R u109 Z2363 109),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3525⟩,⟨⟨(R Z827 u78 78),(R Z5058 u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u43 Z1793 43),(R Z6065 u30 30),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2605 113),(R Z7428 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3769⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4182 u78 78),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1101,Z5220,Z1101,Z1101⟩,⟨Z2058,Z6783,Z2058,Z2058⟩,⟨(R Z2993 u124 124),(R Z7782 u30 30),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z331,Z4570,Z331,Z331⟩,⟨(R u91 Z1397 91),Z5454,(R u91 Z1397 91),(R u91 Z1397 91)⟩,⟨(R u107 (R Z2241 u75 75) 107),Z7016,(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,Z3325⟩,⟨⟨(R u76 Z609 76),Z4779,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R u91 Z1610 91),Z5763,(R u91 Z1610 91),(R u91 Z1610 91)⟩,⟨Z2479,(R (R Z7320 u16 16) u88 88),Z2479,Z2479⟩,Z3613⟩,⟨⟨(R Z933 u90 90),(R Z5082 u78 78),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1861,(R (R Z6258 u16 16) u30 30),Z1861,Z1861⟩,⟨(R u49 Z2694 49),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3978 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z998,(R Z5147 u78 78),Z998,Z998⟩,⟨(R u109 Z1924 109),(R Z6416 u30 30),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u120 (R u118 Z2776 118) 120),(R (R Z7611 u64 64) u128 128),(R u120 (R u118 Z2776 118) 120),(R u120 (R u118 Z2776 118) 120)⟩⟩,⟨⟨(R u65 Z225 65),Z4256,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1191 87),Z5287,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u120 Z2091 120),(R (R Z6862 u64 64) u128 128),(R u120 Z2091 120),(R u120 Z2091 120)⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z366,Z4646,Z366,Z366⟩,⟨Z1493,Z5486,Z1493,Z1493⟩,⟨(R u45 Z2312 45),(R Z7173 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3412⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4853,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R Z1674 u128 128),Z5806,(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u113 Z2516 113),(R Z7354 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4026,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1024,(R Z5167 u78 78),Z1024,Z1024⟩,⟨Z1982,(R (R (R Z6598 u30 30) u64 64) u128 128),Z1982,Z1982⟩,⟨(R u120 Z2818 120),(R (R (R Z7677 u64 64) u88 88) u128 128),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z269,Z4336,Z269,Z269⟩,⟨(R (R Z1225 u23 23) u56 56),Z5322,(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨Z2177,(R Z6921 u16 16),Z2177,Z2177⟩,(R u109 Z3151 109)⟩,⟨⟨Z394,Z4702,Z394,Z394⟩,⟨Z1515,Z5712,Z1515,Z1515⟩,⟨(R u45 Z2333 45),(R (R (R Z7237 u64 64) u88 88) u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3495⟩,⟨⟨(R Z775 u75 75),Z4878,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1770,Z5846,Z1770,Z1770⟩,⟨(R u118 (R u113 Z2553 113) 118),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4148 u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1068 u23 23),Z5200,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z2038,(R (R Z6747 u64 64) u128 128),Z2038,Z2038⟩,⟨(R u113 Z2937 113),(R Z7739 u30 30),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z300,Z4536,Z300,Z300⟩,⟨(R u26 Z1322 26),Z5391,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u43 Z2222 43),(R Z6980 u88 88),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u26 Z478 26),(R Z4761 u78 78),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1582,Z5742,Z1582,Z1582⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7294 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3546⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5065 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1827 107),Z6096,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2617 113),(R Z7435 u30 30),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3795⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4190,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1126,Z5260,Z1126,Z1126⟩,⟨Z2067,(R (R Z6792 u64 64) u128 128),Z2067,Z2067⟩,⟨(R Z2997 u90 90),(R (R (R Z7796 u30 30) u64 64) u128 128),(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨Z335,Z4584,Z335,Z335⟩,⟨(R u91 (R Z1411 u75 75) 91),Z5462,(R u91 (R Z1411 u75 75) 91),(R u91 (R Z1411 u75 75) 91)⟩,⟨(R u60 (R u43 Z2245 43) 60),(R (R Z7026 u64 64) u128 128),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z3357⟩,⟨⟨(R u76 (R Z613 u75 75) 76),Z4789,(R u76 (R Z613 u75 75) 76),(R u76 (R Z613 u75 75) 76)⟩,⟨(R u91 (R u87 Z1615 87) 91),Z5769,(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,⟨(R Z2485 u128 128),(R (R (R Z7331 u16 16) u64 64) u128 128),(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3617⟩,⟨⟨(R Z960 u27 27),(R Z5091 u78 78),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1873,(R Z6288 u16 16),Z1873,Z1873⟩,⟨(R u118 (R u113 Z2714 113) 118),(R (R Z7482 u64 64) u128 128),(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3989,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1002,(R Z5151 u78 78),Z1002,Z1002⟩,⟨Z1939,(R (R Z6460 u30 30) u88 88),Z1939,Z1939⟩,⟨(R u118 Z2780 118),(R (R (R Z7642 u64 64) u88 88) u128 128),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R u65 Z232 65),Z4276,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R u87 Z1195 87) u88 88),Z5293,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨(R u120 Z2095 120),(R (R Z6883 u64 64) u128 128),(R u120 Z2095 120),(R u120 Z2095 120)⟩,(R u45 Z3115 45)⟩,⟨⟨(R Z375 u16 16),Z4652,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1497,Z5492,Z1497,Z1497⟩,⟨(R u109 Z2317 109),(R (R Z7179 u16 16) u30 30),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3454⟩,⟨⟨(R Z696 u30 30),Z4859,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5817,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2520 113),(R (R Z7362 u16 16) u30 30),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4032,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1031,(R Z5173 u78 78),Z1031,Z1031⟩,⟨(R u118 Z1988 118),(R (R Z6685 u64 64) u128 128),(R u118 Z1988 118),(R u118 Z1988 118)⟩,⟨(R u120 (R u87 Z2822 87) 120),Z7691,(R u120 (R u87 Z2822 87) 120),(R u120 (R u87 Z2822 87) 120)⟩⟩,⟨⟨Z273,Z4362,Z273,Z273⟩,⟨(R u91 Z1292 91),Z5367,(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨Z2202,(R Z6930 u16 16),Z2202,Z2202⟩,(R (R (R Z3182 u30 30) u54 54) u64 64)⟩,⟨⟨(R Z403 u88 88),Z4708,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1547,Z5720,Z1547,Z1547⟩,⟨(R u45 Z2337 45),Z7246,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3501⟩,⟨⟨(R u76 Z810 76),Z4888,(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z1775,Z5862,Z1775,Z1775⟩,⟨(R u113 Z2557 113),Z7406,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4156 u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1076,Z5207,Z1076,Z1076⟩,⟨Z2047,(R (R Z6767 u16 16) u88 88),Z2047,Z2047⟩,⟨(R u60 (R u26 Z2950 26) 60),(R (R Z7762 u64 64) u128 128),(R u60 (R u26 Z2950 26) 60),(R u60 (R u26 Z2950 26) 60)⟩⟩,⟨⟨Z315,Z4556,Z315,Z315⟩,⟨(R (R u26 Z1329 26) u30 30),Z5398,(R (R u26 Z1329 26) u30 30),(R (R u26 Z1329 26) u30 30)⟩,⟨(R u107 Z2226 107),(R Z6992 u30 30),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R Z3258 u128 128)⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z4767 u78 78),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u87 Z1600 87),Z5753,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7301 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3566⟩,⟨⟨Z883,(R Z5071 u78 78),Z883,Z883⟩,⟨Z1837,(R Z6172 u16 16),Z1837,Z1837⟩,⟨(R Z2651 u56 56),(R Z7444 u30 30),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3825⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4214,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u118 Z1131 118),Z5266,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z2079,(R Z6819 u88 88),Z2079,Z2079⟩,⟨(R u43 Z3011 43),(R (R Z7832 u64 64) u128 128),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u87 Z343 87),Z4596,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u60 (R u26 Z1426 26) 60),Z5466,(R u60 (R u26 Z1426 26) 60),(R u60 (R u26 Z1426 26) 60)⟩,⟨(R u107 Z2269 107),(R Z7062 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3375⟩,⟨⟨Z618,Z4798,Z618,Z618⟩,⟨Z1625,Z5777,Z1625,Z1625⟩,⟨(R u49 Z2495 49),(R (R Z7335 u16 16) u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3633⟩,⟨⟨(R u91 Z971 91),(R Z5095 u78 78),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1879,Z6296,Z1879,Z1879⟩,⟨(R u113 Z2726 113),(R (R (R Z7511 u64 64) u88 88) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3877⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33719 ok33719)
