import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s32812 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359055) (lf 57349) (lf 57349)) (node (lf 57727649128485) (lf 1008889885857775640) (lf 57727649128485) (lf 57727649128485)) (node (lf 59928551710733) (lf 792723699941113892) (lf 59928551710733) (lf 59928551710733)) (node (lf 1941613) (lf 13154648132) (lf 1941613) (lf 1941613))) (node (node (lf 11342520453) (lf 3187075) (lf 11342520453) (lf 11342520453)) (node (lf 16040468651) (lf 9298239963929923944478) (lf 16040468651) (lf 16040468651)) (node (lf 9003002018649834406036) (lf 1071972722542493758) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192107185) (lf 1062952877561839658) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14027071625) (lf 1008913530189774888) (lf 14027071625) (lf 14027071625)) (node (lf 16443220117) (lf 8855446056262632734764) (lf 16443220117) (lf 16443220117)) (node (lf 6510321749) (lf 846754804666581004) (lf 6510321749) (lf 6510321749)) (lf 17114816755)) (node (node (lf 156136825323532) (lf 1080980469741125716) (lf 156136825323532) (lf 156136825323532)) (node (lf 565315) (lf 1144046255204073548) (lf 565315) (lf 565315)) (node (lf 7852564517) (lf 8707800032884510294036) (lf 7852564517) (lf 7852564517)) (lf 3473693))) (node (node (node (lf 1597587) (lf 3473751) (lf 1597587) (lf 1597587)) (node (lf 128104447385737) (lf 9298239960631389061144) (lf 128104447385737) (lf 128104447385737)) (node (lf 100949364644900102929465358) (lf 950367284655325222) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057823917) (lf 6494019616045590200356) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 13624254603) (lf 734173610880778264) (lf 13624254603) (lf 13624254603)) (node (lf 16040583311) (lf 8855301938875533361192) (lf 16040583311) (lf 16040583311)) (node (lf 1827033) (lf 1099009165123027054) (lf 1827033) (lf 1827033)) (node (lf 68727329415253) (lf 7674728336952530599984) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 5704425491) (lf 1135001675037114412) (lf 5704425491) (lf 5704425491)) (node (lf 35737953443865) (lf 1080969471202000960) (lf 35737953443865) (lf 35737953443865)) (node (lf 1040479) (lf 6493992581253686394892) (lf 1040479) (lf 1040479)) (lf 1139548160517701820)) (node (node (lf 106113677910169) (lf 1144037461594194016) (lf 106113677910169) (lf 106113677910169)) (node (lf 954873085387358340) (lf 9298240000213807661152) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7986798631) (lf 103365234393126) (lf 7986798631) (lf 7986798631)) (lf 3211559))) (node (node (node (lf 10000375941) (lf 3195235) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131685) (lf 7600833264370896437278) (lf 26941055131685) (lf 26941055131685)) (node (lf 62127843418185) (lf 950367285460631602) (lf 62127843418185) (lf 62127843418185)) (node (lf 13503521126143666995278) (lf 1062952877159186468) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 43432789794823) (lf 1080953530968047640) (lf 43432789794823) (lf 43432789794823)) (node (lf 1369155863667154984) (lf 8265096200508301541416) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 5973385289) (lf 1044923083607834632) (lf 5973385289) (lf 5973385289)) (node (lf 2007269) (lf 12752224318) (lf 2007269) (lf 2007269))) (node (node (lf 188423) (lf 1135012667535654947) (lf 188423) (lf 188423)) (node (lf 8523358271) (lf 9372026958916594040896) (lf 8523358271) (lf 8523358271)) (node (lf 1013431976714698912) (lf 1044938477039058956) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3252619)) (node (node (lf 1400995) (lf 9297870665461944008728) (lf 1400995) (lf 1400995)) (node (lf 1646665) (lf 1062965519663857672) (lf 1646665) (lf 1646665)) (node (lf 108807456308923179341512744) (lf 801737501433020464) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3424567))) (node (node (node (lf 13356032135) (lf 3162479) (lf 13356032135) (lf 13356032135)) (node (lf 103915728511141) (lf 9298059819944828796958) (lf 103915728511141) (lf 103915728511141)) (node (lf 1728595) (lf 1728568) (lf 1728595) (lf 1728595)) (node (lf 1974385) (lf 1044926379994841126) (lf 1974385) (lf 1974385))) (node (node (lf 10805698701) (lf 954852741804097566) (lf 10805698701) (lf 10805698701)) (node (lf 132504104607917) (lf 7822320301741961707564) (lf 132504104607917) (lf 132504104607917)) (node (lf 1007709) (lf 792708304966385672) (lf 1007709) (lf 1007709)) (node (lf 135256306680024) (lf 114361960628286) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 88520954912905) (lf 116561319460940) (lf 88520954912905) (lf 88520954912905)) (node (lf 1441187619047669808) (lf 8855446071655795523656) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1892547) (lf 882808890587643918) (lf 1892547) (lf 1892547)) (lf 3293455)) (node (node (lf 11342766215) (lf 9371720692151699734552) (lf 11342766215) (lf 11342766215)) (node (lf 128106595131529) (lf 950356288330924052) (lf 128106595131529) (lf 128106595131529)) (node (lf 1925227) (lf 104464342564920) (lf 1925227) (lf 1925227)) (lf 3195205)))) (node (node (node (node (lf 1138821) (lf 3490127) (lf 1138821) (lf 1138821)) (node (lf 31339370061833) (lf 7822347312344609701912) (lf 31339370061833) (lf 31339370061833)) (node (lf 59928551661581) (lf 950363985986175012) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722662989) (lf 1099005863165591656) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 13490135177) (lf 3416479) (lf 13490135177) (lf 13490135177)) (node (lf 12819243151) (lf 7379472340983537303592) (lf 12819243151) (lf 12819243151)) (node (lf 729159) (lf 1062957271447396420) (lf 729159) (lf 729159)) (node (lf 132507057856689) (lf 103365904629808) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 936836692953890952) (lf 1144021519011135528) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 134153036513428) (lf 9372026947921477763116) (lf 134153036513428) (lf 134153036513428)) (node (lf 6241820749) (lf 765699906978791436) (lf 6241820749) (lf 6241820749)) (lf 14020088513050675347548)) (node (node (lf 1288081174635470862) (lf 1135023667417153620) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1663171) (lf 9298113889528636407886) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 792723705108496420) (lf 15638241477) (lf 15638241477)) (lf 3408159))) (node (node (node (lf 2483101701) (lf 3440987) (lf 2483101701) (lf 2483101701)) (node (lf 8560081976655523119240) (lf 7084306415907579953182) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8191291231262545068174) (lf 1071972720931880998) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9298240007368016167084) (lf 792723698129174564) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 13624500363) (lf 864780748853870616) (lf 13624500363) (lf 13624500363)) (node (lf 1071961176731369614) (lf 7600959370658021179432) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 1728711) (lf 846753704886501384) (lf 1728711) (lf 1728711)) (node (lf 1675403390463279188) (lf 130853695766576) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 10182981044251920580612) (lf 900825489529700416) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 172631513350194) (lf 8265069192104676802624) (lf 172631513350194) (lf 172631513350194)) (node (lf 2089183) (lf 8707601870102859120652) (lf 2089183) (lf 2089183)) (lf 14093884496544902529118)) (node (node (lf 123708011454623) (lf 1144046259834699888) (lf 123708011454623) (lf 123708011454623)) (node (lf 1630279) (lf 116009617580070) (lf 1630279) (lf 1630279)) (node (lf 16577798375) (lf 1098969579281874982) (lf 16577798375) (lf 16577798375)) (lf 3162411))) (node (node (node (lf 13221666949) (lf 3457383) (lf 13221666949) (lf 13221666949)) (node (lf 59926403964965) (lf 9297933719155262193694) (lf 59926403964965) (lf 59926403964965)) (node (lf 12396716465226540220488) (lf 1071972721737187378) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 16175194343) (lf 8707718976887310499876) (lf 16175194343) (lf 16175194343))) (node (node (lf 10671480971) (lf 1135014318682636312) (lf 10671480971) (lf 10671480971)) (node (lf 1450157) (lf 9371954888128416448552) (lf 1450157) (lf 1450157)) (node (lf 5973286937) (lf 6125057697579801018376) (lf 5973286937) (lf 5973286937)) (node (lf 16980549845) (lf 13154877508) (lf 16980549845) (lf 16980549845))) (node (node (lf 10671546515) (lf 1144019869408149568) (lf 10671546515) (lf 10671546515)) (node (lf 516127) (lf 1008916274136842312) (lf 516127) (lf 516127)) (node (lf 827459) (lf 7231979437793722482700) (lf 827459) (lf 827459)) (lf 3350935)) (node (node (lf 10773348923201055662114) (lf 756688305382555672) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 44535120437257) (lf 116011094343692) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175145191) (lf 936845490254381104) (lf 16175145191) (lf 16175145191)) (lf 3359035))) (node (node (node (lf 40133852209157) (lf 3408241) (lf 40133852209157) (lf 40133852209157)) (node (lf 130304812884133) (lf 1008893184392658974) (lf 130304812884133) (lf 130304812884133)) (node (lf 1745107) (lf 116012436914256) (lf 1745107) (lf 1745107)) (node (lf 62129856913489) (lf 12617826342) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 11879440521) (lf 1080953531370700830) (lf 11879440521) (lf 11879440521)) (node (lf 16174817457) (lf 9371846803936382615596) (lf 16174817457) (lf 16174817457)) (node (lf 12765696389844770111562) (lf 103363220275208) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 16510681304) (lf 114362363281476) (lf 16510681304) (lf 16510681304))) (node (node (lf 972861642219094152) (lf 138551552344140) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 175926222979120) (lf 1008919572671742028) (lf 175926222979120) (lf 175926222979120)) (node (lf 1925283) (lf 747685509006147604) (lf 1925283) (lf 1925283)) (lf 3227925)) (node (node (lf 26940786663461) (lf 7822284261949826400280) (lf 26940786663461) (lf 26940786663461)) (node (lf 8560226109437932765320) (lf 950363984912433172) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449960491) (lf 134151156957240) (lf 7449960491) (lf 7449960491)) (lf 3342661)))) (node (node (node (node (lf 1138823) (lf 3391829) (lf 1138823) (lf 1138823)) (node (lf 97318121824421) (lf 9371873814539030609944) (lf 97318121824421) (lf 97318121824421)) (node (lf 100344827939109294114947084) (lf 1062965521542905892) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68726792429645) (lf 15973220462) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1006739467) (lf 3359103) (lf 1006739467) (lf 1006739467)) (node (lf 11476983951) (lf 8855211866882985787432) (lf 11476983951) (lf 11476983951)) (node (lf 974931) (lf 1062965524495695952) (lf 974931) (lf 974931)) (node (lf 8892402629997261095088) (lf 882808892869345328) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 936845490254872712) (lf 107213927055404) (lf 936845490254872712) (lf 936845490254872712)) (node (lf 3825623079) (lf 7822320312737077985344) (lf 3825623079) (lf 3825623079)) (node (lf 761933) (lf 103364831576076) (lf 761933) (lf 761933)) (lf 14020088513050675347548)) (node (node (lf 105014166282395) (lf 1144030866671910996) (lf 105014166282395) (lf 105014166282395)) (node (lf 42336097181701) (lf 9298239990318203011150) (lf 42336097181701) (lf 42336097181701)) (node (lf 15906676901) (lf 1044925284241702948) (lf 15906676901) (lf 15906676901)) (lf 3522847))) (node (node (node (lf 4630618117) (lf 3375457) (lf 4630618117) (lf 4630618117)) (node (lf 3020251147) (lf 7822176178857304195102) (lf 3020251147) (lf 3020251147)) (node (lf 1712209) (lf 14161362986) (lf 1712209) (lf 1712209)) (node (lf 1135039063399366828) (lf 8707655926492527198244) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 5167489029) (lf 107212584878104) (lf 5167489029) (lf 5167489029)) (node (lf 35737416605737) (lf 9298059825442386935848) (lf 35737416605737) (lf 35737416605737)) (node (lf 2023647) (lf 738678308946083848) (lf 2023647) (lf 2023647)) (node (lf 16443662549) (lf 129754989428792) (lf 16443662549) (lf 16443662549))) (node (node (lf 10268876933) (lf 927847087293972544) (lf 10268876933) (lf 10268876933)) (node (lf 12953559213) (lf 8265096213702441074752) (lf 12953559213) (lf 12953559213)) (node (lf 12986944728738600517712) (lf 7010528436916257636364) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 1148555360443678942)) (node (node (lf 15101075617) (lf 6346391613663047041048) (lf 15101075617) (lf 15101075617)) (node (lf 5302181895) (lf 950349690455752712) (lf 5302181895) (lf 5302181895)) (node (lf 16577781927) (lf 93469226237994) (lf 16577781927) (lf 16577781927)) (lf 3326251))) (node (node (node (lf 2617319431) (lf 3260777) (lf 2617319431) (lf 2617319431)) (node (lf 59926672416781) (lf 7600923336363444011038) (lf 59926672416781) (lf 59926672416781)) (node (lf 132506252353743) (lf 104459175182392) (lf 132506252353743) (lf 132506252353743)) (node (lf 140203773485263) (lf 127554355527716) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1171591) (lf 878296495940796446) (lf 1171591) (lf 1171591)) (node (lf 16174686377) (lf 864785691555921964) (lf 16174686377) (lf 16174686377)) (node (lf 14564368537) (lf 8560027915313891016712) (lf 14564368537) (lf 14564368537)) (node (lf 1040503) (lf 13960183888) (lf 1040503) (lf 1040503))) (node (node (lf 31337759285257) (lf 954873085252239432) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953575583) (lf 8265069196502723313736) (lf 12953575583) (lf 12953575583)) (node (lf 876611) (lf 738678309348737038) (lf 876611) (lf 876611)) (lf 3227913)) (node (node (lf 11611218085) (lf 9297915701458217795608) (lf 11611218085) (lf 11611218085)) (node (lf 99135164195684672269221896) (lf 950357387439915022) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16175145189) (lf 11812470832) (lf 16175145189) (lf 16175145189)) (lf 3350935))) (node (node (node (lf 9740205152082650513412) (lf 3178869) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 8707709976289488486564) (lf 7822347315643144585246) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1744981) (lf 134154580099188) (lf 1744981) (lf 1744981)) (node (lf 62129722695729) (lf 130853024677926) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 14027202703) (lf 1144003926154002462) (lf 14027202703) (lf 14027202703)) (node (lf 133052920774802) (lf 1080958476085723180) (lf 133052920774802) (lf 133052920774802)) (node (lf 1728715) (lf 882808890184990728) (lf 1728715) (lf 1728715)) (node (lf 8389615731) (lf 130855843250256) (lf 8389615731) (lf 8389615731))) (node (node (lf 10671579275) (lf 1008919579315667022) (lf 10671579275) (lf 10671579275)) (node (lf 106115557105825) (lf 1008922871206674508) (lf 106115557105825) (lf 106115557105825)) (node (lf 7315726437) (lf 87970862792724) (lf 7315726437) (lf 7315726437)) (lf 3375385)) (node (node (lf 31339370061863) (lf 9371810764144247308312) (lf 31339370061863) (lf 31339370061863)) (node (lf 1663051) (lf 1071972719723921428) (lf 1663051) (lf 1663051)) (node (lf 15906726091) (lf 114361827065936) (lf 15906726091) (lf 15906726091)) (lf 3457353)))) (node (node (node (node (lf 1204363) (lf 3539285) (lf 1204363) (lf 1204363)) (node (lf 128104984289447) (lf 9371900836136794882072) (lf 128104984289447) (lf 128104984289447)) (node (lf 61028331806791) (lf 950357389050527782) (lf 61028331806791) (lf 61028331806791)) (node (lf 139104396091627) (lf 846768000416923684) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5033517067) (lf 3473791) (lf 5033517067) (lf 5033517067)) (node (lf 16040419471) (lf 864783492532666408) (lf 16040419471) (lf 16040419471)) (node (lf 581655) (lf 15570985064) (lf 581655) (lf 581655)) (node (lf 7852679219) (lf 12617908272) (lf 7852679219) (lf 7852679219))) (node (node (lf 10403094675) (lf 1008900885470511148) (lf 10403094675) (lf 10403094675)) (node (lf 11437512784544570589206) (lf 9371846814931498893376) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 16980353237) (lf 1062937482385784844) (lf 16980353237) (lf 16980353237)) (lf 139104664527037)) (node (node (lf 8191210140627843104910) (lf 1135030259721961507) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 97926681115943859833552900) (lf 9371954912317672259668) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892455) (lf 765703206855852070) (lf 1892455) (lf 1892455)) (lf 3260709))) (node (node (node (lf 9463472261) (lf 3490145) (lf 9463472261) (lf 9463472261)) (node (lf 15772000427) (lf 9371702681051725103134) (lf 15772000427) (lf 15772000427)) (node (lf 53331750412361) (lf 14161412144) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826572574799) (lf 855787294299766820) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 11610988677) (lf 954870333587488792) (lf 11610988677) (lf 11610988677)) (node (lf 1369129474381414440) (lf 1080956277062467624) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 2023575) (lf 801728703729385480) (lf 2023575) (lf 2023575)) (node (lf 16980549861) (lf 1098992666072973368) (lf 16980549861) (lf 16980549861))) (node (node (lf 1237015) (lf 1008911880586788928) (lf 1237015) (lf 1237015)) (node (lf 138551351550124) (lf 8855446067257749012544) (lf 138551351550124) (lf 138551351550124)) (node (lf 123709622460577) (lf 96766418878476) (lf 123709622460577) (lf 123709622460577)) (lf 9408965512754617893054)) (node (node (lf 352291) (lf 7600770210677578252312) (lf 352291) (lf 352291)) (node (lf 13490512007) (lf 116011094310920) (lf 13490512007) (lf 13490512007)) (node (lf 62129454243881) (lf 1044928582776586282) (lf 62129454243881) (lf 62129454243881)) (lf 3260721))) (node (node (node (lf 9597689991) (lf 3195245) (lf 9597689991) (lf 9597689991)) (node (lf 95119232770189) (lf 9298023791147809767454) (lf 95119232770189) (lf 95119232770189)) (node (lf 15101206729) (lf 127557509644344) (lf 15101206729) (lf 15101206729)) (node (lf 17114718439) (lf 7674638259462424887334) (lf 17114718439) (lf 17114718439))) (node (node (lf 1695887) (lf 878307491057238046) (lf 1695887) (lf 1695887)) (node (lf 106114751766697) (lf 8855301941074556616748) (lf 106114751766697) (lf 106114751766697)) (node (lf 1777865) (lf 846767998537875464) (lf 1777865) (lf 1777865)) (node (lf 2023655) (lf 1071986466303623276) (lf 2023655) (lf 2023655))) (node (node (lf 10330573028832560988180) (lf 1144024267454660680) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 139650863194270) (lf 8265096218100487585864) (lf 139650863194270) (lf 139650863194270)) (node (lf 1990885) (lf 846766899428884494) (lf 1990885) (lf 1990885)) (lf 3195149)) (node (node (lf 15369347237) (lf 7822194189957278826520) (lf 15369347237) (lf 15369347237)) (node (lf 128106595147973) (lf 1071972719321268238) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175145129) (lf 1044932980823097394) (lf 16175145129) (lf 16175145129)) (lf 3506497))) (node (node (node (lf 10268778631) (lf 3309941) (lf 10268778631) (lf 10268778631)) (node (lf 8707709976289488437388) (lf 9371900839435329765406) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 102762089264516544363790356) (lf 1827004) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13577312605488242360368) (lf 855787294702420010) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 11879587981) (lf 864783498371137576) (lf 11879587981) (lf 11879587981)) (node (lf 12013838485) (lf 8265096202707324796972) (lf 12013838485) (lf 12013838485)) (node (lf 1663131) (lf 104462731952136) (lf 1663131) (lf 1663131)) (lf 1007723)) (node (node (lf 156136825323532) (lf 1144027568137027662) (lf 156136825323532) (lf 156136825323532)) (node (lf 869299194305052832) (lf 1080987063388209228) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 7852630117) (lf 97866467393556) (lf 7852630117) (lf 7852630117)) (lf 3522841)) (node (node (lf 57728185999399) (lf 9298059816646293913624) (lf 57728185999399) (lf 57728185999399)) (node (lf 13893197963) (lf 14161510560) (lf 13893197963) (lf 13893197963)) (node (lf 16040943787) (lf 1062953976402378814) (lf 16040943787) (lf 16040943787)) (lf 3375437))))) (node (node (node (node (node (lf 90117) (lf 3408207) (lf 90117) (lf 90117)) (node (lf 31338833158153) (lf 1080947480969445400) (lf 31338833158153) (lf 31338833158153)) (node (lf 59928820162629) (lf 950357388916310052) (lf 59928820162629) (lf 59928820162629)) (node (lf 68727060930667) (lf 1044949473497514064) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13490004101) (lf 3219847) (lf 13490004101) (lf 13490004101)) (node (lf 12819243175) (lf 9372026940224896368670) (lf 12819243175) (lf 12819243175)) (node (lf 9002984002601856041108) (lf 14161526846) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507192074449) (lf 1071960076816597034) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14027202697) (lf 1080956277062393896) (lf 14027202697) (lf 14027202697)) (node (lf 16443023509) (lf 9298167914032467279916) (lf 16443023509) (lf 16443023509)) (node (lf 6510321741) (lf 720657313635139596) (lf 6510321741) (lf 6510321741)) (lf 17114816747)) (node (node (lf 1302559) (lf 1080980466318344259) (lf 1302559) (lf 1302559)) (node (lf 614467) (lf 1144052852273938508) (lf 614467) (lf 614467)) (node (lf 6778560549) (lf 129752305074196) (lf 6778560549) (lf 6778560549)) (lf 3490077))) (node (node (node (lf 7158066364012550996100) (lf 3490135) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128104984289417) (lf 9372026936926361485336) (lf 128104984289417) (lf 128104984289417)) (node (lf 100949364644900102929432590) (lf 950373881725190182) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104396091565) (lf 846770199440212004) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10403045515) (lf 878288798956634136) (lf 10403045515) (lf 10403045515)) (node (lf 855780697633505422) (lf 9298023796645367906344) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 1777863) (lf 15973638254) (lf 1777863) (lf 1777863)) (node (lf 68727329300565) (lf 8560226095687728234544) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1677893637) (lf 1135014320024813612) (lf 1677893637) (lf 1677893637)) (node (lf 1405158271937216536) (lf 1135012667535753280) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 778271) (lf 846766899294666764) (lf 778271) (lf 778271)) (lf 9335178535360133824700)) (node (node (lf 123705863954585) (lf 1144037463741677664) (lf 123705863954585) (lf 123705863954585)) (node (lf 1026930679425286276) (lf 9372026976508780085344) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 6912794663) (lf 936839992696242214) (lf 6912794663) (lf 6912794663)) (lf 3227943))) (node (node (node (lf 11074117765) (lf 3228003) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131661) (lf 7822194193255813709854) (lf 26941055131661) (lf 26941055131661)) (node (lf 62128917192781) (lf 936846584598626354) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203907735787) (lf 1071960076413943844) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1215988393071165446) (lf 1080947480969371672) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 11216124835161333661736) (lf 9371900844932887904296) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 5973385241) (lf 1062937482117349384) (lf 5973385241) (lf 5973385241)) (node (lf 2007253) (lf 936856487249707076) (lf 2007253) (lf 2007253))) (node (node (lf 10268893331) (lf 1135012670153392192) (lf 10268893331) (lf 10268893331)) (node (lf 4362592287) (lf 9372081002112122585152) (lf 4362592287) (lf 4362592287)) (node (lf 1013431976446263456) (lf 1062952875548573708) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3285391)) (node (node (lf 1466531) (lf 9371657641756916432920) (lf 1466531) (lf 1466531)) (node (lf 40136939708425) (lf 1071972718918615048) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282128667113555558440) (lf 96767761121328) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3227961))) (node (node (node (lf 7305658333200028598407) (lf 3285391) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 97318390243469) (lf 9371846796239801221150) (lf 97318390243469) (lf 97318390243469)) (node (lf 696403) (lf 116011228954686) (lf 696403) (lf 696403)) (node (lf 62129856946281) (lf 11140530214) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11879440525) (lf 954870333990141982) (lf 11879440525) (lf 11879440525)) (node (lf 16174686381) (lf 8265042159511796252716) (lf 16174686381) (lf 16174686381)) (node (lf 680011) (lf 846773496096096264) (lf 680011) (lf 680011)) (node (lf 16510779624) (lf 130854635290686) (lf 16510779624) (lf 16510779624))) (node (node (lf 720660063086346376) (lf 123158389325900) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 175926223028280) (lf 9298239987019668127816) (lf 175926223028280) (lf 175926223028280)) (node (lf 1892515) (lf 1044938477173276686) (lf 1892515) (lf 1892515)) (lf 3326223)) (node (node (lf 15503532199) (lf 7379562404179991855128) (lf 15503532199) (lf 15503532199)) (node (lf 128107132035209) (lf 950357387842568212) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449976939) (lf 114359947362360) (lf 7449976939) (lf 7449976939)) (lf 3227973)))) (node (node (node (node (lf 1204357) (lf 3244369) (lf 1204357) (lf 1204357)) (node (lf 57728186064937) (lf 8265069170114444247064) (lf 57728186064937) (lf 57728186064937)) (node (lf 100344827939109294114947140) (lf 950367284521107492) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68727060930637) (lf 15570567272) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13490266249) (lf 3441021) (lf 13490266249) (lf 13490266249)) (node (lf 16040583345) (lf 774711499985092648) (lf 16040583345) (lf 16040583345)) (node (lf 974937) (lf 1062965523690389572) (lf 974937) (lf 974937)) (node (lf 132507057660081) (lf 1044931877552980016) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 936845489046913160) (lf 864785690750451747) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 134152365310100) (lf 9372080991117006307372) (lf 134152365310100) (lf 134152365310100)) (node (lf 8389369941) (lf 792721504743063564) (lf 8389369941) (lf 8389369941)) (lf 1711436586065756268)) (node (node (lf 10551960982613777367054) (lf 1144030862041055267) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1613893) (lf 9371900865823608832078) (lf 1613893) (lf 1613893)) (node (lf 15638241445) (lf 90170691354660) (lf 15638241445) (lf 15638241445)) (lf 3440927))) (node (node (node (lf 4630585349) (lf 3490139) (lf 4630585349) (lf 4630585349)) (node (lf 1044931881915957384) (lf 7379454321087469649950) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 8781650092566125297806) (lf 1098994318696153126) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1080994218402152620) (lf 846773497975144484) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 7453250302387237781643) (lf 878307490654584856) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071961176731336846) (lf 7822320299542938452008) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 2023635) (lf 7231754255613330292744) (lf 2023635) (lf 2023635)) (node (lf 13724936101522781798484) (lf 12617924658) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10268876947) (lf 900827140743299136) (lf 10268876947) (lf 10268876947)) (node (lf 172631513350186) (lf 8855365002464456196160) (lf 172631513350186) (lf 172631513350186)) (node (lf 1826975) (lf 91268860657676) (lf 1826975) (lf 1826975)) (lf 14093884496544902398014)) (node (node (lf 12953329817) (lf 1144052854756982908) (lf 12953329817) (lf 12953329817)) (node (lf 5302198343) (lf 950337595827666952) (lf 5302198343) (lf 5302198343)) (node (lf 15638257863) (lf 11141382182) (lf 15638257863) (lf 15638257863)) (lf 3195179))) (node (node (node (lf 13221798021) (lf 3178857) (lf 13221798021) (lf 13221798021)) (node (lf 59926403964941) (lf 9371720695450234617886) (lf 59926403964941) (lf 59926403964941)) (node (lf 123709085573321) (lf 1098994319501459506) (lf 123709085573321) (lf 123709085573321)) (node (lf 140203907735759) (lf 104464611000356) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1171595) (lf 1144021517937393688) (lf 1171595) (lf 1171595)) (node (lf 16174686381) (lf 9372026945722454507560) (lf 16174686381) (lf 16174686381)) (node (lf 15101272277) (lf 6493992579054663139336) (lf 15101272277) (lf 15101272277)) (node (lf 16443547861) (lf 1044949475376562256) (lf 16443547861) (lf 16443547861))) (node (node (lf 10671546503) (lf 1144021520621748288) (lf 10671546503) (lf 10671546503)) (node (lf 1040447) (lf 1080973869248512072) (lf 1040447) (lf 1040447)) (node (lf 876647) (lf 8707718963693170966540) (lf 876647) (lf 876647)) (lf 3514795)) (node (node (lf 88255274378863047984037892) (lf 7822176175558769311768) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729259970569) (lf 950340894765252622) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789404841) (lf 1044931881311469616) (lf 132506789404841) (lf 132506789404841)) (lf 3391803))) (node (node (node (lf 40134926082057) (lf 3457393) (lf 40134926082057) (lf 40134926082057)) (node (lf 130303739076749) (lf 1080950779504328734) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728707) (lf 127557510332520) (lf 1728707) (lf 1728707)) (node (lf 62129856913457) (lf 8560226090190170095654) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14026924169) (lf 1080971123556745246) (lf 14026924169) (lf 14026924169)) (node (lf 1466419) (lf 927836086473424940) (lf 1466419) (lf 1466419)) (node (lf 1810635) (lf 1044909887320424456) (lf 1810635) (lf 1810635)) (node (lf 16376463576) (lf 129755526299716) (lf 16376463576) (lf 16376463576))) (node (node (lf 972865490711134344) (lf 139648916504652) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 106115691421873) (lf 1080977167783411788) (lf 106115691421873) (lf 106115691421873)) (node (lf 1990851) (lf 765699907515662356) (lf 1990851) (lf 1990851)) (lf 3277077)) (node (node (lf 31338833174565) (lf 8265006119719660945432) (lf 31338833174565) (lf 31338833174565)) (node (lf 8560262138234951729288) (lf 950367283447365652) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7181262891) (lf 1310776) (lf 7181262891) (lf 7181262891)) (lf 3375433)))) (node (node (node (node (lf 1204359) (lf 3424597) (lf 1204359) (lf 1204359)) (node (lf 92919941079177) (lf 8265096191712208519192) (lf 92919941079177) (lf 92919941079177)) (node (lf 100344827939109294114897932) (lf 1071972720797663268) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68726792233005) (lf 16375873652) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 2885787659) (lf 3383707) (lf 2885787659) (lf 2885787659)) (node (lf 16040419495) (lf 9297933724652820332584) (lf 16040419495) (lf 16040419495)) (node (lf 679959) (lf 14161674320) (lf 679959) (lf 679959)) (node (lf 1085498367919390896) (lf 936852088397889584) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1543675923) (lf 927848737165393964) (lf 1543675923) (lf 1543675923)) (node (lf 7986421811) (lf 8265042170506912530496) (lf 7986421811) (lf 7986421811)) (node (lf 1024093) (lf 882793497290637324) (lf 1024093) (lf 1024093)) (lf 1711436585663037532)) (node (node (lf 105014166282391) (lf 1080987063388209187) (lf 105014166282391) (lf 105014166282391)) (node (lf 97926090784102505085681668) (lf 9372081009808703979598) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443547845) (lf 1062939682751217700) (lf 16443547845) (lf 16443547845)) (lf 3178789))) (node (node (node (lf 2483200005) (lf 3408225) (lf 2483200005) (lf 2483200005)) (node (lf 7181017131) (lf 8264898036627138740254) (lf 7181017131) (lf 7181017131)) (node (lf 44535523156041) (lf 950357389721616432) (lf 44535523156041) (lf 44535523156041)) (node (lf 1957999) (lf 96768029491236) (lf 1957999) (lf 1957999))) (node (node (lf 5167751181) (lf 927831143637172248) (lf 5167751181) (lf 5167751181)) (node (lf 62125695672361) (lf 9371846801737359360040) (lf 62125695672361) (lf 62125695672361)) (node (lf 1826967) (lf 747685508200841224) (lf 1826967) (lf 1826967)) (node (lf 2007283) (lf 1540152) (lf 2007283) (lf 2007283))) (node (node (lf 14295441557) (lf 927848738507571264) (lf 14295441557) (lf 14295441557)) (node (lf 16980123837) (lf 8855392024062220468288) (lf 16980123837) (lf 16980123837)) (node (lf 1585320401457348696) (lf 8707628891700623392780) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 1148555360443547838)) (node (node (lf 1008911880453079192) (lf 7084261376612771282968) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 6912794631) (lf 950350789967396872) (lf 6912794631) (lf 6912794631)) (node (lf 15503777959) (lf 103365502828586) (lf 15503777959) (lf 15503777959)) (lf 3178801))) (node (node (node (lf 4764803079) (lf 3309929) (lf 4764803079) (lf 4764803079)) (node (lf 59926403915789) (lf 7822284265248361283614) (lf 59926403915789) (lf 59926403915789)) (node (lf 15101206735) (lf 116011227922488) (lf 15101206735) (lf 15101206735)) (node (lf 17114718443) (lf 846770199574429734) (lf 17114718443) (lf 17114718443))) (node (node (lf 13892706439) (lf 864777994168983582) (lf 13892706439) (lf 13892706439)) (node (lf 1581233) (lf 7600923344060025405484) (lf 1581233) (lf 1581233)) (node (lf 15101272265) (lf 90169080578056) (lf 15101272265) (lf 15101272265)) (node (lf 974951) (lf 1062977068025610344) (lf 974951) (lf 974951))) (node (node (lf 48932092846089) (lf 1008916280780783688) (lf 48932092846089) (lf 48932092846089)) (node (lf 17114341567) (lf 8855365006862502707272) (lf 17114341567) (lf 17114341567)) (node (lf 106994141370981130044981282) (lf 747685508603494414) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3293449)) (node (node (lf 11342749829) (lf 9371702677753190219800) (lf 11342749829) (lf 11342749829)) (node (lf 99135754527527676485877768) (lf 103363623149582) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638241481) (lf 97867272749106) (lf 15638241481) (lf 15638241481)) (lf 3375425))) (node (node (node (lf 79791760605869319544422404) (lf 3195253) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8707655931444491223180) (lf 8265096195010743402526) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 64327672045589) (lf 1540179) (lf 64327672045589) (lf 64327672045589)) (node (lf 62129722499121) (lf 846773498377797674) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10805682313) (lf 1144021518340046878) (lf 10805682313) (lf 10805682313)) (node (lf 12685041829) (lf 1135001672419475500) (lf 12685041829) (lf 12685041829)) (node (lf 2056403) (lf 936852085713534984) (lf 2056403) (lf 2056403)) (node (lf 1024123) (lf 130857453863016) (lf 1024123) (lf 1024123))) (node (node (lf 86871821664394) (lf 1080977173353726030) (lf 86871821664394) (lf 86871821664394)) (node (lf 869299194305052832) (lf 1080980466318344268) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 7852597349) (lf 103364831641620) (lf 7852597349) (lf 7852597349)) (lf 3408153)) (node (node (lf 26940786663433) (lf 7822320290746845429784) (lf 26940786663433) (lf 26940786663433)) (node (lf 5302231115) (lf 116009483894820) (lf 5302231115) (lf 5302231115)) (node (lf 15906726059) (lf 127555966599272) (lf 15906726059) (lf 15906726059)) (lf 3490121)))) (node (node (node (node (lf 1335435) (lf 3359063) (lf 1335435) (lf 1335435)) (node (lf 128104447402121) (lf 8855446045267516456984) (lf 128104447402121) (lf 128104447402121)) (node (lf 61028331806735) (lf 116009617260582) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507057873069) (lf 7674593222366639472676) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9597722763) (lf 3506559) (lf 9597722763) (lf 9597722763)) (node (lf 12819161231) (lf 7600923341861002149928) (lf 12819161231) (lf 12819161231)) (node (lf 974871) (lf 1071986467847127148) (lf 974871) (lf 974871)) (node (lf 16443662515) (lf 7674701315354766327856) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013707411) (lf 1008913530458210348) (lf 12013707411) (lf 12013707411)) (node (lf 4362543145) (lf 927847081589702720) (lf 4362543145) (lf 4362543145)) (node (lf 138553499295956) (lf 1098966279404814348) (lf 138553499295956) (lf 138553499295956)) (lf 1139548161054703836)) (node (node (lf 8191210140627843072142) (lf 1135030262339436640) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 125908377215173) (lf 9298239993616737894484) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449944167) (lf 792724804620124198) (lf 7449944167) (lf 7449944167)) (lf 3309861))) (node (node (node (lf 10000343173) (lf 3514795) (lf 10000343173) (lf 10000343173)) (node (lf 15771984011) (lf 7084324430306089467934) (lf 15771984011) (lf 15771984011)) (node (lf 62127843434569) (lf 116010422566962) (lf 62127843434569) (lf 62127843434569)) (node (lf 69826438324303) (lf 882808892064038948) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 94567463469188) (lf 1008895936929988632) (lf 94567463469188) (lf 94567463469188)) (node (lf 11216124835161333661736) (lf 1144006672785178664) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 9076798002143725928598) (lf 87970057486344) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16980549845) (lf 882809993186279486) (lf 16980549845) (lf 16980549845))) (node (node (lf 2080579607) (lf 1008913531800387648) (lf 2080579607) (lf 2080579607)) (node (lf 1564735) (lf 9298167925027583557696) (lf 1564735) (lf 1564735)) (node (lf 1013431976714764496) (lf 855787292689154060) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3162371)) (node (node (lf 417827) (lf 7822131139562495524888) (lf 417827) (lf 417827)) (node (lf 15503843527) (lf 950363984107126792) (lf 15503843527) (lf 15503843527)) (node (lf 62129453998121) (lf 1062942981286101034) (lf 62129453998121) (lf 62129453998121)) (lf 3309873))) (node (node (node (lf 11208302727) (lf 3244397) (lf 11208302727) (lf 11208302727)) (node (lf 130303739125925) (lf 9371810767442782191646) (lf 130303739125925) (lf 130303739125925)) (node (lf 16174948553) (lf 129756532932664) (lf 16174948553) (lf 16174948553)) (node (lf 16040911055) (lf 8560081975002093977638) (lf 16040911055) (lf 16040911055))) (node (node (lf 13892706439) (lf 900827138461597726) (lf 13892706439) (lf 13892706439)) (node (lf 11879686313) (lf 9298023798844391161900) (lf 11879686313) (lf 11879686313)) (node (lf 14564270233) (lf 8560036922513145774088) (lf 14564270233) (lf 14564270233)) (node (lf 17114783987) (lf 15839232108) (lf 17114783987) (lf 17114783987))) (node (node (lf 10330573028832560988168) (lf 1144024269602144328) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1581121) (lf 8855392028460266979400) (lf 1581121) (lf 1581121)) (node (lf 1876163) (lf 846767998940528654) (lf 1876163) (lf 1876163)) (lf 3293453)) (node (node (lf 8412490009117514285188) (lf 8264916047727113371672) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 110514274869385) (lf 14161133582) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789159081) (lf 1098976176351641650) (lf 132506789159081) (lf 132506789159081)) (lf 3522881))) (node (node (node (lf 11342520455) (lf 3342709) (lf 11342520455) (lf 11342520455)) (node (lf 11879669927) (lf 8855446048566051340318) (lf 11879669927) (lf 11879669927)) (node (lf 102762974726248130400632852) (lf 936853181668393022) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13577312604388730732592) (lf 882808892466692138) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14027071629) (lf 878307491728326696) (lf 14027071629) (lf 14027071629)) (node (lf 16443138213) (lf 8855392013067104190508) (lf 16443138213) (lf 16443138213)) (node (lf 2056347) (lf 114358336749576) (lf 2056347) (lf 2056347)) (lf 17114833147)) (node (node (lf 19059671060) (lf 1008922875703066708) (lf 19059671060) (lf 19059671060)) (node (lf 106115624206496) (lf 1135030259721961548) (lf 106115624206496) (lf 106115624206496)) (node (lf 7315693637) (lf 9932570644) (lf 7315693637) (lf 7315693637)) (lf 3375389)) (node (node (lf 57727112241161) (lf 9371846792941266337816) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928820162635) (lf 114359947386960) (lf 59928820162635) (lf 59928820162635)) (node (lf 16846250155) (lf 1098982773421408318) (lf 16846250155) (lf 16846250155)) (lf 3391821))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3440975) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57728185999397) (lf 1134990677303197720) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535388872717) (lf 116009483042852) (lf 44535388872717) (lf 44535388872717)) (node (lf 68726792478797) (lf 13959954512) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 92919001325701) (lf 3375485) (lf 92919001325701) (lf 92919001325701)) (node (lf 11879637135) (lf 9372080983420424912926) (lf 11879637135) (lf 11879637135)) (node (lf 9003002017000365523092) (lf 14966833214) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192074417) (lf 12617859114) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14027202721) (lf 1134999476013858856) (lf 14027202721) (lf 14027202721)) (node (lf 103366039732372) (lf 9371954890327439704108) (lf 103366039732372) (lf 103366039732372)) (node (lf 8389402717) (lf 738678309214519308) (lf 8389402717) (lf 8389402717)) (lf 1144052860663513322)) (node (node (lf 1288081172555022350) (lf 1080980471888609364) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1614019) (lf 8265096221399022469198) (lf 1614019) (lf 1614019)) (node (lf 15906709733) (lf 747687708834709540) (lf 15906709733) (lf 15906709733)) (lf 3522845))) (node (node (node (lf 872488965) (lf 3359067) (lf 872488965) (lf 872488965)) (node (lf 792726454291169416) (lf 9372080980121890029592) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 131405666967751) (lf 1044951123167608870) (lf 131405666967751) (lf 131405666967751)) (node (lf 139104127590573) (lf 7010528450110397169700) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11476787339) (lf 878294296514854936) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176731369638) (lf 9371810772940340330536) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 2023641) (lf 16376291444) (lf 2023641) (lf 2023641)) (node (lf 1675407238955417700) (lf 114361021104176) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 5704458261) (lf 1144008874291871788) (lf 5704458261) (lf 5704458261)) (node (lf 4228276267) (lf 1144019866924712000) (lf 4228276267) (lf 4228276267)) (node (lf 1843423) (lf 7010501415318493364236) (lf 1843423) (lf 1843423)) (lf 1139544861982818492)) (node (node (lf 12953329823) (lf 1135039060579942512) (lf 12953329823) (lf 12953329823)) (node (lf 8412670170696942895236) (lf 9372081019704308629600) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108203214782563847118569510) (lf 1044926383753330726) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3309863))) (node (node (node (lf 13221601413) (lf 3309923) (lf 13221601413) (lf 13221601413)) (node (lf 59926672416811) (lf 8264916051025648255006) (lf 59926672416811) (lf 59926672416811)) (node (lf 62128917192777) (lf 1044951123972915250) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194347) (lf 12617809956) (lf 16175194347) (lf 16175194347))) (node (node (lf 1216014781350232070) (lf 1080971123154092056) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 11879686313) (lf 8855446054063609479208) (lf 11879686313) (lf 11879686313)) (node (lf 6510288969) (lf 1098966279136378888) (lf 6510288969) (lf 6510288969)) (node (lf 139104664461525) (lf 1044942878306795588) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10671562903) (lf 1135012667535679552) (lf 10671562903) (lf 10671562903)) (node (lf 8523358271) (lf 927851479636213832) (lf 8523358271) (lf 8523358271)) (node (lf 843877) (lf 1071960074803331084) (lf 843877) (lf 843877)) (lf 3293443)) (node (node (lf 1351717) (lf 6346436649659320827928) (lf 1351717) (lf 1351717)) (node (lf 57729259986953) (lf 1098994316682887176) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282160193960348811304) (lf 103365905481776) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3277113))) (node (node (node (lf 1122313) (lf 3342703) (lf 1122313) (lf 1122313)) (node (lf 130304007577765) (lf 927828389892030494) (lf 130304007577765) (lf 130304007577765)) (node (lf 942163) (lf 116011631607876) (lf 942163) (lf 942163)) (node (lf 62129856946257) (lf 882808892198256678) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14026924173) (lf 1008895937332641822) (lf 14026924173) (lf 14026924173)) (node (lf 12953460905) (lf 8855337969871575646252) (lf 12953460905) (lf 12953460905)) (node (lf 1007699) (lf 8560081958509419560968) (lf 1007699) (lf 1007699)) (node (lf 16510779608) (lf 8560226106682844512324) (lf 16510779608) (lf 16510779608))) (node (node (lf 7969714099905612644488) (lf 131954482479180) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 175926223028272) (lf 9372081006510169096264) (lf 175926223028272) (lf 175926223028272)) (node (lf 1990891) (lf 1062952875682791438) (lf 1990891) (lf 1990891)) (lf 3391763)) (node (node (lf 1035920284480454790) (lf 864774696439644184) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8560262142083443769540) (lf 116008409301012) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315742795) (lf 127554087092280) (lf 7315742795) (lf 7315742795)) (lf 3260741)))) (node (node (node (node (lf 1335429) (lf 3342673) (lf 1335429) (lf 1335429)) (node (lf 57727649128457) (lf 8855364980474223640600) (lf 57727649128457) (lf 57727649128457)) (node (lf 100344237589254090412032012) (lf 950373881590972452) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68727060930605) (lf 1099008062188847212) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 110512261243017) (lf 3506557) (lf 110512261243017) (lf 110512261243017)) (node (lf 16040468623) (lf 7822194198753371848744) (lf 16040468623) (lf 16040468623)) (node (lf 729111) (lf 14161576004) (lf 729111) (lf 729111)) (node (lf 132506789224625) (lf 1062946276330897456) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 936845490254889100) (lf 864785697394393132) (lf 936845490254889100) (lf 936845490254889100)) (node (lf 134153036398740) (lf 900825483691229248) (lf 134153036398740) (lf 134153036398740)) (node (lf 761941) (lf 801728703997820940) (lf 761941) (lf 761941)) (lf 1711436586065756252)) (node (node (lf 88521357615255) (lf 1144030864524427348) (lf 88521357615255) (lf 88521357615255)) (node (lf 46734412161093) (lf 8855446074954330406990) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443613413) (lf 103365100175396) (lf 16443613413) (lf 16443613413)) (lf 3473695))) (node (node (node (lf 1409392645) (lf 3539291) (lf 1409392645) (lf 1409392645)) (node (lf 1044931881915941000) (lf 756691603917439006) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 8781650092566125265038) (lf 14161330214) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1135039063399415980) (lf 7674638258362913259556) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 1155085) (lf 900809545872900120) (lf 1155085) (lf 1155085)) (node (lf 1071961176328683662) (lf 8265042157312772997160) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 1728663) (lf 720654014831771656) (lf 1728663) (lf 1728663)) (node (lf 1675407238955302996) (lf 114361826410552) (lf 1675407238955302996) (lf 1675407238955302996))) (node (node (lf 117108257235091) (lf 105564055633984) (lf 117108257235091) (lf 117108257235091)) (node (lf 172631513251882) (lf 9298086860234290741312) (lf 172631513251882) (lf 172631513251882)) (node (lf 1843297) (lf 6494019602851450667020) (lf 1843297) (lf 1843297)) (lf 14093884494345342271550)) (node (node (lf 15100813465) (lf 1144052856904466556) (lf 15100813465) (lf 15100813465)) (node (lf 6912811079) (lf 950340894362599432) (lf 6912811079) (lf 6912811079)) (node (lf 15638257831) (lf 792727003643379754) (lf 15638257831) (lf 15638257831)) (lf 3244331))) (node (node (node (lf 1105927) (lf 3211625) (lf 1105927) (lf 1105927)) (node (lf 26941055082509) (lf 7379562407478526738462) (lf 26941055082509) (lf 26941055082509)) (node (lf 132505178595529) (lf 14161428530) (lf 132505178595529) (lf 132505178595529)) (node (lf 17114734831) (lf 8560226089090658467876) (lf 17114734831) (lf 17114734831))) (node (node (lf 13892706443) (lf 756694358199435294) (lf 13892706443) (lf 13892706443)) (node (lf 12953460905) (lf 9372080988917983051816) (lf 12953460905) (lf 12953460905)) (node (lf 14564368585) (lf 846766899026231304) (lf 14564368585) (lf 14564368585)) (node (lf 2023543) (lf 1062963873886077008) (lf 2023543) (lf 2023543))) (node (node (lf 711652314142883974) (lf 109964249628744) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 8523341855) (lf 1135017065582264392) (lf 8523341855) (lf 8523341855)) (node (lf 942183) (lf 104463000387596) (lf 942183) (lf 942183)) (lf 3547567)) (node (node (lf 10773348921001831055364) (lf 8264898033328603856920) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 57729796874249) (lf 950349690858405902) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257865) (lf 1062946279820984368) (lf 15638257865) (lf 15638257865)) (lf 3506491))) (node (node (node (lf 9740061028098481635332) (lf 3482023) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 130304812884109) (lf 1134993975838081054) (lf 130304812884109) (lf 130304812884109)) (node (lf 1990867) (lf 129756533588076) (lf 1990867) (lf 1990867)) (node (lf 62129856716849) (lf 127554489745446) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 11879587983) (lf 1134996726899245086) (lf 11879587983) (lf 11879587983)) (node (lf 417811) (lf 954857684640301100) (lf 417811) (lf 417811)) (node (lf 2056413) (lf 9127264264) (lf 2056413) (lf 2056413)) (node (lf 2056315) (lf 127557308317776) (lf 2056315) (lf 2056315))) (node (node (lf 972865490711117960) (lf 139651063988300) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 106115691421857) (lf 1135020364117164108) (lf 106115691421857) (lf 106115691421857)) (node (lf 1597603) (lf 792721505279934484) (lf 1597603) (lf 1597603)) (lf 3293461)) (node (node (lf 22542605918217) (lf 8855301930079440338968) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560262142083443769480) (lf 1044951121959649300) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040960235) (lf 104466222415934) (lf 16040960235) (lf 16040960235)) (lf 3408201)))) (node (node (node (node (lf 1335431) (lf 3473749) (lf 1335431) (lf 1335431)) (node (lf 128104447402149) (lf 8855392002071987912728) (lf 128104447402149) (lf 128104447402149)) (node (lf 1695823) (lf 1098994318561935396) (lf 1695823) (lf 1695823)) (node (lf 110016824881924623630630956) (lf 6494001601647080685604) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 5033271307) (lf 3408255) (lf 5033271307) (lf 5033271307)) (node (lf 12819193999) (lf 9371720700947792756776) (lf 12819193999) (lf 12819193999)) (node (lf 778263) (lf 1071984268823871592) (lf 778263) (lf 778263)) (node (lf 1085498367650955440) (lf 1044938479454978096) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 3422724115) (lf 954857689941966892) (lf 3422724115) (lf 3422724115)) (node (lf 4228325415) (lf 8855337980866691924032) (lf 4228325415) (lf 4228325415)) (node (lf 15101305045) (lf 936836692819181580) (lf 15101305045) (lf 15101305045)) (lf 139105067245805)) (node (node (lf 8191075032088930599054) (lf 1080987066810892384) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 97926681079912863791333380) (lf 8855446078252865290324) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547813) (lf 1071946882005975076) (lf 16443547813) (lf 16443547813)) (lf 3195173))) (node (node (node (lf 4630683653) (lf 3440993) (lf 4630683653) (lf 4630683653)) (node (lf 10994736873683535806474) (lf 8855193846986918133790) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 53331750412365) (lf 103365904850992) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856929871) (lf 1044925280483213348) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 9887797121270128132100) (lf 927848735823216664) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 62126769446957) (lf 954855485617045544) (lf 62126769446957) (lf 62126769446957)) (node (lf 2023623) (lf 765699906710355976) (lf 2023623) (lf 2023623)) (node (lf 139104664576213) (lf 12751192120) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14295408773) (lf 954868685058244672) (lf 14295408773) (lf 14295408773)) (node (lf 139101174472877) (lf 9298113881832055013440) (lf 139101174472877) (lf 139101174472877)) (node (lf 1585320401457348688) (lf 846773496364531724) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 1148555359906676926)) (node (node (lf 303139) (lf 7379409281792660979736) (lf 303139) (lf 303139)) (node (lf 13893181639) (lf 950357387037261832) (lf 13893181639) (lf 13893181639)) (node (lf 9076870068535266164902) (lf 882798996190953514) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3211569))) (node (node (node (lf 2617368583) (lf 3342697) (lf 2617368583) (lf 2617368583)) (node (lf 130304007577771) (lf 8265006123018195828766) (lf 130304007577771) (lf 130304007577771)) (node (lf 16174948559) (lf 116011630624824) (lf 16174948559) (lf 16174948559)) (node (lf 16040943823) (lf 792724797640802342) (lf 16040943823) (lf 16040943823))) (node (node (lf 1302671) (lf 864780749256523806) (lf 1302671) (lf 1302671)) (node (lf 16174817457) (lf 7822284272944942678060) (lf 16174817457) (lf 16174817457)) (node (lf 1843417) (lf 6494001586253917896712) (lf 1843417) (lf 1843417)) (node (lf 2023667) (lf 1071984267280367720) (lf 2023667) (lf 2023667))) (node (node (lf 10330428896601853558792) (lf 1135017068199903304) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 140200686117023) (lf 9298086864632337252424) (lf 140200686117023) (lf 140200686117023)) (node (lf 1892581) (lf 765699907113009166) (lf 1892581) (lf 1892581)) (lf 3326217)) (node (node (lf 15369314469) (lf 7084324427007554584600) (lf 15369314469) (lf 15369314469)) (node (lf 99135754527527676485861384) (lf 116011094360078) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638241449) (lf 103366039699506) (lf 15638241449) (lf 15638241449)) (lf 3408193))) (node (node (node (lf 9740205152083657170950) (lf 3228021) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 8707709976289488486540) (lf 8855392005370522796062) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 64327135043605) (lf 1728700) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129454063665) (lf 8707655929791062081578) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11879424137) (lf 774711505823563816) (lf 11879424137) (lf 11879424137)) (node (lf 12685041813) (lf 1144008871808434220) (lf 12685041813) (lf 12685041813)) (node (lf 1728667) (lf 1044938476770623496) (lf 1728667) (lf 1728667)) (lf 1040507)) (node (node (lf 6241296397) (lf 1135020366734786638) (lf 6241296397) (lf 6241296397)) (node (lf 106115624304816) (lf 1135023662652096588) (lf 106115624304816) (lf 106115624304816)) (node (lf 7047258181) (lf 1044923084413141012) (lf 7047258181) (lf 7047258181)) (lf 3424537)) (node (node (lf 57727649128487) (lf 8265042148516679974936) (lf 57727649128487) (lf 57727649128487)) (node (lf 7181295691) (lf 116010423418930) (lf 7181295691) (lf 7181295691)) (node (lf 16846282987) (lf 129754989854828) (lf 16846282987) (lf 16846282987)) (lf 3539273)))) (node (node (node (node (lf 1597579) (lf 3408215) (lf 1597579) (lf 1597579)) (node (lf 97318121808009) (lf 9298167903037351002136) (lf 97318121808009) (lf 97318121808009)) (node (lf 100949364644900102929465414) (lf 116011094556710) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104127639725) (lf 8560036937906308562980) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10403029131) (lf 3539327) (lf 10403029131) (lf 10403029131)) (node (lf 16040583335) (lf 7822284270745919422504) (lf 16040583335) (lf 16040583335)) (node (lf 103367511432038938879508502) (lf 1099008065611399276) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 9224480056519836713138) (lf 8707718983484380266544) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1220629) (lf 1080958479508570156) (lf 1220629) (lf 1220629)) (node (lf 4362543129) (lf 954868679756578880) (lf 4362543129) (lf 4362543129)) (node (lf 794719) (lf 10738565132) (lf 794719) (lf 794719)) (lf 1139548161054703804)) (node (node (lf 8191210140077751713934) (lf 1135030259721961539) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 117111478853765) (lf 9372026969911710318676) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047274535) (lf 801732003874881574) (lf 7047274535) (lf 7047274535)) (lf 3326245))) (node (node (node (lf 11074084997) (lf 3539297) (lf 11074084997) (lf 11074084997)) (node (lf 1053936882281627786) (lf 7379472335485979164702) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 62128917192783) (lf 116011094655026) (lf 62128917192783) (lf 62128917192783)) (node (lf 69826438291535) (lf 936852087592583204) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1171471) (lf 1008913529116033048) (lf 1171471) (lf 1171471)) (node (lf 1369155862660481064) (lf 8855364989270316662824) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 1777753) (lf 103364831543304) (lf 1777753) (lf 1777753)) (node (lf 2072821) (lf 936853188714823742) (lf 2072821) (lf 2072821))) (node (node (lf 204823) (lf 1080969474624847936) (lf 204823) (lf 204823)) (node (lf 532543) (lf 9371954901322555981888) (lf 532543) (lf 532543)) (node (lf 8302034753247350751392) (lf 882808890453426188) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3187075)) (node (node (lf 1351843) (lf 8264852997332330070040) (lf 1351843) (lf 1351843)) (node (lf 13893165191) (lf 950367282642059272) (lf 13893165191) (lf 13893165191)) (node (lf 13282160193960349040712) (lf 1098971778305130538) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3326257))) (node (node (node (lf 11208351879) (lf 3309933) (lf 11208351879) (lf 11208351879)) (node (lf 130304812884139) (lf 900806791993557022) (lf 130304812884139) (lf 130304812884139)) (node (lf 16175079633) (lf 130856044576824) (lf 16175079633) (lf 16175079633)) (node (lf 17114718415) (lf 96768163708966) (lf 17114718415) (lf 17114718415))) (node (node (lf 13892837519) (lf 107212987531294) (lf 13892837519) (lf 13892837519)) (node (lf 132503030833321) (lf 9371810775139363586092) (lf 132503030833321) (lf 132503030833321)) (node (lf 1777817) (lf 91268592222216) (lf 1777817) (lf 1777817)) (node (lf 17114783975) (lf 15973449838) (lf 17114783975) (lf 17114783975))) (node (node (lf 10330573028832560971784) (lf 113262784528460) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 35738356228145) (lf 9298113886230101524552) (lf 35738356228145) (lf 35738356228145)) (node (lf 1876131) (lf 846770197963816974) (lf 1876131) (lf 1876131)) (lf 3162383)) (node (node (lf 1368103) (lf 8855211858086892765208) (lf 1368103) (lf 1368103)) (node (lf 128107132035269) (lf 950349691261059092) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638012073) (lf 11946688562) (lf 15638012073) (lf 15638012073)) (lf 3547567))) (node (node (node (lf 92919001325703) (lf 3252619) (lf 92919001325703) (lf 92919001325703)) (node (lf 12819243179) (lf 9298167906335885885470) (lf 12819243179) (lf 12819243179)) (node (lf 9003002018649834406084) (lf 1062953972912513086) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192107241) (lf 936852087995236394) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14027202701) (lf 954870334661230632) (lf 14027202701) (lf 14027202701)) (node (lf 12684927125) (lf 9298113870836938735660) (lf 12684927125) (lf 12684927125)) (node (lf 9224371956932425629850) (lf 127552476479496) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 16980599027)) (node (node (lf 19059671052) (lf 1008922877850550356) (lf 19059671052) (lf 19059671052)) (node (lf 106115489988768) (lf 1144037459110920268) (lf 106115489988768) (lf 106115489988768)) (node (lf 7315693605) (lf 12617678868) (lf 7315693605) (lf 7315693605)) (lf 3391773)) (node (node (lf 31339370061861) (lf 927825091357147160) (lf 31339370061861) (lf 31339370061861)) (node (lf 44535388921869) (lf 1310803) (lf 44535388921869) (lf 44535388921869)) (node (lf 15772246187) (lf 12751994942) (lf 15772246187) (lf 15772246187)) (lf 3457357))))) (node (node (node (node (node (lf 1106053) (lf 3457359) (lf 1106053) (lf 1106053)) (node (lf 57727112224777) (lf 1143997876692156440) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928820162573) (lf 116011094540324) (lf 59928820162573) (lf 59928820162573)) (node (lf 68727060930661) (lf 1062977066146562152) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 11342651529) (lf 3391869) (lf 11342651529) (lf 11342651529)) (node (lf 16040468647) (lf 7084324435803647606824) (lf 16040468647) (lf 16040468647)) (node (lf 729171) (lf 1044951125180874820) (lf 729171) (lf 729171)) (node (lf 132507057856721) (lf 8707718980185845383210) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 792721504878035080) (lf 1135014319756378152) (lf 792721504878035080) (lf 792721504878035080)) (node (lf 134153036513444) (lf 9298239971626505338924) (lf 134153036513444) (lf 134153036513444)) (node (lf 794717) (lf 747685508469276684) (lf 794717) (lf 794717)) (lf 2072701)) (node (node (lf 1288081174635470870) (lf 1135023665269669972) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1630403) (lf 8855392031758801862734) (lf 1630403) (lf 1630403)) (node (lf 16443580645) (lf 765702107344224292) (lf 16443580645) (lf 16443580645)) (lf 3359007))) (node (node (node (lf 1409359877) (lf 3391835) (lf 1409359877) (lf 1409359877)) (node (lf 1044931881915957412) (lf 6346436652957855711262) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 8781650092566125297862) (lf 1062965521677123622) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1135039063399416036) (lf 8707628904894762926116) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 11476885643) (lf 878296495538143256) (lf 11476885643) (lf 11476885643)) (node (lf 1071953479747289230) (lf 900812289551695912) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1777815) (lf 720652915320127496) (lf 1777815) (lf 1777815)) (node (lf 1675407238955417684) (lf 127555160834096) (lf 1675407238955417684) (lf 1675407238955417684))) (node (node (lf 5704425477) (lf 1144021519279570988) (lf 5704425477) (lf 5704425477)) (node (lf 8254808107) (lf 7822347334334842257472) (lf 8254808107) (lf 8254808107)) (node (lf 1827023) (lf 7231862344203410636812) (lf 1827023) (lf 1827023)) (lf 2089087)) (node (node (lf 15100813471) (lf 1144046257687216240) (lf 15100813471) (lf 15100813471)) (node (lf 1026937276495052932) (lf 9372081028500401651824) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040927463) (lf 1062940782262845478) (lf 16040927463) (lf 16040927463)) (lf 3326247))) (node (node (node (lf 11074183301) (lf 3342691) (lf 11074183301) (lf 11074183301)) (node (lf 24741897609229) (lf 8855211861385427648542) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396644407632502292552) (lf 1062965522482430002) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 140203907735783) (lf 7674701308757696561188) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1216014782356905990) (lf 1134996726496591896) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 12953460909) (lf 9298167911833444024360) (lf 12953460909) (lf 12953460909)) (node (lf 6510288921) (lf 10738532360) (lf 6510288921) (lf 6510288921)) (node (lf 16980549861) (lf 1062957276816310340) (lf 16980549861) (lf 16980549861))) (node (node (lf 10268893319) (lf 1135014321366990912) (lf 10268893319) (lf 10268893319)) (node (lf 69823350956063) (lf 954873077803089992) (lf 69823350956063) (lf 69823350956063)) (node (lf 876645) (lf 12617613324) (lf 876645) (lf 876645)) (lf 3318163)) (node (node (lf 10773096719422698307588) (lf 7084306412609045069848) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 57729796874309) (lf 14161084424) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282160193960214593576) (lf 882802294725836848) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3326265))) (node (node (node (lf 22541666164743) (lf 3375473) (lf 22541666164743) (lf 22541666164743)) (node (lf 130304007577741) (lf 954849988058906654) (lf 130304007577741) (lf 130304007577741)) (node (lf 679955) (lf 114361826435152) (lf 679955) (lf 679955)) (node (lf 62129856946225) (lf 1044938478783889446) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10805698697) (lf 1008913529518686238) (lf 10805698697) (lf 10805698697)) (node (lf 16174686377) (lf 9298059827641410191404) (lf 16174686377) (lf 16174686377)) (node (lf 1007691) (lf 96766150443016) (lf 1007691) (lf 1007691)) (node (lf 135256306680024) (lf 8707800059272789360708) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 972865490711134356) (lf 138549404860492) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1441187619047669808) (lf 954876376337989708) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1925315) (lf 12617629710) (lf 1925315) (lf 1925315)) (lf 3195157)) (node (node (lf 1384489) (lf 7600923333064909127704) (lf 1384489) (lf 1384489)) (node (lf 7969930299079227113608) (lf 116011094409236) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7315742763) (lf 129753110380600) (lf 7315742763) (lf 7315742763)) (lf 3293509)))) (node (node (node (node (lf 1597573) (lf 3375445) (lf 1597573) (lf 1597573)) (node (lf 57728185999369) (lf 9298086838244058185752) (lf 57728185999369) (lf 57728185999369)) (node (lf 100344827885064449117683724) (lf 1044951123033391140) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 62129722466349) (lf 15839002732) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7379454317793297612932) (lf 3539325) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12819194023) (lf 8264916056523206393896) (lf 12819194023) (lf 12819194023)) (node (lf 680007) (lf 1062963868517163088) (lf 680007) (lf 680007)) (node (lf 1085498367919587504) (lf 11811618864) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 936845490254889096) (lf 878307491996762156) (lf 936845490254889096) (lf 936845490254889096)) (node (lf 4228325427) (lf 7600959383852160712768) (lf 4228325427) (lf 4228325427)) (node (lf 8389369933) (lf 87970325921804) (lf 8389369933) (lf 8389369933)) (lf 1711436586065690716)) (node (node (lf 88521357615247) (lf 1144030862041055299) (lf 88521357615247) (lf 88521357615247)) (node (lf 55530505183301) (lf 9298167932724164952142) (lf 55530505183301) (lf 55530505183301)) (node (lf 15906676933) (lf 936838893184614436) (lf 15906676933) (lf 15906676933)) (lf 3490079))) (node (node (node (lf 2483134469) (lf 3318163) (lf 2483134469) (lf 2483134469)) (node (lf 1400875) (lf 7600815249972386922526) (lf 1400875) (lf 1400875)) (node (lf 8781650092016033906830) (lf 792726998475997226) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1135037413930598572) (lf 8560081973902582349860) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 5167489035) (lf 900827138058944536) (lf 5167489035) (lf 5167489035)) (node (lf 1450033) (lf 8855337967672552390696) (lf 1450033) (lf 1450033)) (node (lf 1827015) (lf 720657313366704136) (lf 1827015) (lf 1827015)) (node (lf 16980549875) (lf 127555966140472) (lf 16980549875) (lf 16980549875))) (node (node (lf 14295408787) (lf 107215269232704) (lf 14295408787) (lf 14295408787)) (node (lf 1414197357364789290) (lf 9371873836529263165504) (lf 1414197357364789290) (lf 1414197357364789290)) (node (lf 12986944728738600517712) (lf 846770197829599244) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 115457101795695841518534718)) (node (node (lf 123708011454617) (lf 6198817661073102192664) (lf 123708011454617) (lf 123708011454617)) (node (lf 6912860231) (lf 116009215262728) (lf 6912860231) (lf 6912860231)) (node (lf 16040911015) (lf 801734202898137130) (lf 16040911015) (lf 16040911015)) (lf 3309867))) (node (node (node (lf 1006706695) (lf 3228009) (lf 1006706695) (lf 1006706695)) (node (lf 59926672416805) (lf 864777994974527518) (lf 59926672416805) (lf 59926672416805)) (node (lf 14027448521) (lf 14161510456) (lf 14027448521) (lf 14027448521)) (node (lf 16175194319) (lf 114360215797796) (lf 16175194319) (lf 16175194319))) (node (node (lf 10671480967) (lf 878294296917508126) (lf 10671480967) (lf 10671480967)) (node (lf 1450153) (lf 7379562415175108132908) (lf 1450153) (lf 1450153)) (node (lf 1777877) (lf 7231862342004387381256) (lf 1777877) (lf 1777877)) (node (lf 8523800679) (lf 1071971073140834384) (lf 8523800679) (lf 8523800679))) (node (node (lf 1253401) (lf 927851487487967304) (lf 1253401) (lf 1253401)) (node (lf 8523341855) (lf 1144024264971223112) (lf 8523341855) (lf 8523341855)) (node (lf 843843) (lf 114358605185036) (lf 843843) (lf 843843)) (lf 3178761)) (node (node (lf 10773348923200854310916) (lf 8855193843688383250456) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 99135754527527676485877828) (lf 950350790370050062) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638257833) (lf 1098975076840013872) (lf 15638257833) (lf 15638257833)) (lf 3522875))) (node (node (node (lf 9740205143286557491204) (lf 3506545) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 6936768500368374268044) (lf 1144001175227039774) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1728659) (lf 130856045215854) (lf 1728659) (lf 1728659)) (node (lf 62129722695761) (lf 129753513033766) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14027071631) (lf 1135014319085289502) (lf 14027071631) (lf 14027071631)) (node (lf 942131) (lf 1008900880974053420) (lf 942131) (lf 942131)) (node (lf 1810587) (lf 855787292420718600) (lf 1810587) (lf 1810587)) (node (lf 8523849851) (lf 129756331606096) (lf 8523849851) (lf 8523849851))) (node (node (lf 10671579283) (lf 954876383787122766) (lf 10671579283) (lf 10671579283)) (node (lf 106115691323553) (lf 1144027563506122828) (lf 106115691323553) (lf 106115691323553)) (node (lf 8929278100447367282850) (lf 801728704534691860) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326229)) (node (node (lf 57727112241189) (lf 9298023787849274884120) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560262142083443753096) (lf 1062965520469164052) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16846266603) (lf 107764757299268) (lf 16846266603) (lf 16846266603)) (lf 3424585)))) (node (node (node (node (lf 1597575) (lf 3490133) (lf 1597575) (lf 1597575)) (node (lf 97318121824393) (lf 9298113859841822457880) (lf 97318121824393) (lf 97318121824393)) (node (lf 61028331806795) (lf 14161313828) (lf 61028331806795) (lf 61028331806795)) (node (lf 110016382146554406048989228) (lf 747687701855387684) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 2885804043) (lf 3441023) (lf 2885804043) (lf 2885804043)) (node (lf 16040583339) (lf 7379562412976084877352) (lf 16040583339) (lf 16040583339)) (node (lf 974919) (lf 1099005866588143720) (lf 974919) (lf 974919)) (node (lf 1085497268139327664) (lf 1062952877964492848) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10109185075051545919507) (lf 954870334929666092) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 7986470969) (lf 9298059838636526469184) (lf 7986470969) (lf 7986470969)) (node (lf 16980386013) (lf 1044923083876270092) (lf 16980386013) (lf 16980386013)) (lf 139104664527069)) (node (node (lf 8191210140627843104918) (lf 1080987068958376032) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 97926681115941660810297348) (lf 9298167936022699835476) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15369543845) (lf 11007164452) (lf 15369543845) (lf 15369543845)) (lf 3227941))) (node (node (node (lf 4630814725) (lf 3473761) (lf 4630814725) (lf 4630814725)) (node (lf 11611234443) (lf 9297915704756752678942) (lf 11611234443) (lf 11611234443)) (node (lf 62127843434573) (lf 116011094638640) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856897103) (lf 11006312484) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 11610988683) (lf 954852741401444376) (lf 11610988683) (lf 11610988683)) (node (lf 62126769446953) (lf 1008898681950797864) (lf 62126769446953) (lf 62126769446953)) (node (lf 1630359) (lf 792721504474628104) (lf 1630359) (lf 1630359)) (node (lf 16980549875) (lf 1062963868517138488) (lf 16980549875) (lf 16980549875))) (node (node (lf 954846693886673028) (lf 954870336271843392) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 16980091053) (lf 9371900858127027437632) (lf 16980091053) (lf 16980091053)) (node (lf 1585320401457315920) (lf 8707655913298387664908) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 1148553160883421374)) (node (node (lf 319523) (lf 711652309108768792) (lf 319523) (lf 319523)) (node (lf 15503794375) (lf 116007603994632) (lf 15503794375) (lf 15503794375)) (node (lf 1908841) (lf 936842191719497770) (lf 1908841) (lf 1908841)) (lf 3244337))) (node (node (node (lf 4765048839) (lf 3178861) (lf 4765048839) (lf 4765048839)) (node (lf 103915460059301) (lf 8855301933377975222302) (lf 103915460059301) (lf 103915460059301)) (node (lf 132506252353737) (lf 114354779979832) (lf 132506252353737) (lf 132506252353737)) (node (lf 140203773452495) (lf 846773498109362214) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 13892837519) (lf 864777994370547742) (lf 13892837519) (lf 13892837519)) (node (lf 1974449) (lf 8265006130714777223212) (lf 1974449) (lf 1974449)) (node (lf 15101272217) (lf 747672308692598792) (lf 15101272217) (lf 15101272217)) (node (lf 2089207) (lf 15570796648) (lf 2089207) (lf 2089207))) (node (node (lf 10330573011789929414664) (lf 1135017070347386952) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 17114325151) (lf 9371873840927309676616) (lf 17114325151) (lf 17114325151)) (node (lf 1925349) (lf 792721504877281294) (lf 1925349) (lf 1925349)) (lf 3178765)) (node (node (lf 11611185285) (lf 774702703892070424) (lf 11611185285) (lf 11611185285)) (node (lf 114912455614661) (lf 950363984509779982) (lf 114912455614661) (lf 114912455614661)) (node (lf 16175145161) (lf 936846589766008882) (lf 16175145161) (lf 16175145161)) (lf 3440961))) (node (node (node (lf 9740205152083657170948) (lf 3277173) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 8707709974640019669132) (lf 9298113863140357341214) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 102762974726248130400632900) (lf 1540191) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13577312605488510992464) (lf 103365501976618) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14026907785) (lf 878296496611885096) (lf 14026907785) (lf 14026907785)) (node (lf 16443220147) (lf 9298086849239174463532) (lf 16443220147) (lf 16443220147)) (node (lf 2056395) (lf 12617580552) (lf 2056395) (lf 2056395)) (lf 1007731)) (node (node (lf 19059081228) (lf 1135020368882270286) (lf 19059081228) (lf 19059081228)) (node (lf 106115624304800) (lf 1144030862041055308) (lf 106115624304800) (lf 106115624304800)) (node (lf 7047258149) (lf 10738630676) (lf 7047258149) (lf 7047258149)) (lf 3490073)) (node (node (lf 31338833174537) (lf 8855337958876459368472) (lf 31338833174537) (lf 31338833174537)) (node (lf 99740291179273090748661770) (lf 12617777235) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943819) (lf 1540256) (lf 16040943819) (lf 16040943819)) (lf 3244363)))) (node (node (node (node (lf 1335443) (lf 3424599) (lf 1335443) (lf 1335443)) (node (lf 128104984289445) (lf 9371954879332323426328) (lf 128104984289445) (lf 128104984289445)) (node (lf 100948774286038799349235726) (lf 950363986120392742) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104396091621) (lf 91270471270436) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11476770955) (lf 116561319460899) (lf 11476770955) (lf 11476770955)) (node (lf 16040386703) (lf 8265006128515753967656) (lf 16040386703) (lf 16040386703)) (node (lf 1777875) (lf 15839420524) (lf 1777875) (lf 1777875)) (node (lf 2007157) (lf 104465416306736) (lf 2007157) (lf 2007157))) (node (node (lf 1677893651) (lf 1080971124496269356) (lf 1677893651) (lf 1677893651)) (node (lf 3825541145) (lf 1008911876090331200) (lf 3825541145) (lf 3825541145)) (node (lf 778319) (lf 6272631652368769122316) (lf 778319) (lf 778319)) (lf 1139548161054572732)) (node (node (lf 10805829785) (lf 1135030264486920288) (lf 10805829785) (lf 10805829785)) (node (lf 1026937276696404162) (lf 9372081013107238862932) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7449927719) (lf 91270202982438) (lf 7449927719) (lf 7449927719)) (lf 3162407))) (node (node (node (lf 13221568645) (lf 3162467) (lf 13221568645) (lf 13221568645)) (node (lf 1417261) (lf 774706002426953758) (lf 1417261) (lf 1417261)) (node (lf 53331750395977) (lf 950363986925699122) (lf 53331750395977) (lf 53331750395977)) (node (lf 13503584177088541573222) (lf 1044938478649671716) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 43432789794827) (lf 1080947480969109528) (lf 43432789794827) (lf 43432789794827)) (node (lf 1369155863667154988) (lf 9298086847040151207976) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 6510288981) (lf 936836692550746120) (lf 6510288981) (lf 6510288981)) (node (lf 16443547861) (lf 1044939579771912254) (lf 16443547861) (lf 16443547861))) (node (node (lf 253975) (lf 1080971125838446656) (lf 253975) (lf 253975)) (node (lf 4362592287) (lf 9298239982621621616704) (lf 4362592287) (lf 4362592287)) (node (lf 1013431976714764448) (lf 936852085981970444) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3227907)) (node (node (lf 1368227) (lf 8855148807692109463576) (lf 1368227) (lf 1368227)) (node (lf 8486430125394151096454) (lf 1044951121154342920) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282160193960349040680) (lf 11409817642) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3359031))) (node (node (node (lf 11208417415) (lf 3342701) (lf 11208417415) (lf 11208417415)) (node (lf 130303739125901) (lf 7822320294045380313118) (lf 130303739125901) (lf 130303739125901)) (node (lf 1080987069898670280) (lf 134154579509304) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 9372026984762366017742) (lf 103365233541158) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 9597722761) (lf 927848736225869854) (lf 9597722761) (lf 9597722761)) (node (lf 12953460909) (lf 900814488574951468) (lf 12953460909) (lf 12953460909)) (node (lf 761931) (lf 846770197561163784) (lf 761931) (lf 761931)) (node (lf 16443580633) (lf 16376103028) (lf 16443580633) (lf 16443580633))) (node (node (lf 88520954929289) (lf 116559171977292) (lf 88520954929289) (lf 88520954929289)) (node (lf 1441187619047669808) (lf 9371900862525073948744) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1925351) (lf 846773496498749454) (lf 1925351) (lf 1925351)) (lf 3244303)) (node (node (lf 10847144904496058220550) (lf 9297933715856727310360) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 114912455598217) (lf 950350790772703252) (lf 114912455598217) (lf 114912455598217)) (node (lf 8855486620552901755048) (lf 12617777208) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3178821))) (node (node (node (lf 10268778629) (lf 3449251) (lf 10268778629) (lf 10268778629)) (node (lf 11879669903) (lf 9371954882630858309662) (lf 11879669903) (lf 11879669903)) (node (lf 8117540287063797563540) (lf 1062965523287736382) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507192107217) (lf 1044938479052324906) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 11879587977) (lf 1008898686447255592) (lf 11879587977) (lf 11879587977)) (node (lf 16443220133) (lf 9371900847131911159852) (lf 16443220133) (lf 16443220133)) (node (lf 1810525) (lf 129751499767816) (lf 1810525) (lf 1810525)) (lf 16980599019)) (node (node (lf 156136825323532) (lf 1080980466318344227) (lf 156136825323532) (lf 156136825323532)) (node (lf 1597507) (lf 1135039055815114828) (lf 1597507) (lf 1597507)) (node (lf 7852564549) (lf 104463537258516) (lf 7852564549) (lf 7852564549)) (lf 3440925)) (node (node (lf 26940786647049) (lf 954846689524023320) (lf 26940786647049) (lf 26940786647049)) (node (lf 42336231399437) (lf 950350791846445092) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224444023324234301610) (lf 1062957274937262148) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3490125))))))
set_option maxRecDepth 524288 in
private def p32812 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a7c0d88a8f097e3ed408e8125138a1af435986c115261bcc7d65017824a3ed62318fb4a02b1bcc3865013990a37da808c7310c87190c323856ea01f147477c883111261e1c77b500d89ba059a7dfc5211f7d402e44988309fcb1b343744fbf8a6620c4449878711223efa7dbc5211fc93eae7f790091f56271434f84631f6d40262868513200f2a3435d8a929fb314947f54fc182e203240ca4fab8dea148434f86bd0d862a4c546850b1f822a1c7ec8fab151d3f063618a8d08c61af4549850b0d82137437a8c850d3e23d41a08fc11f123f1c5138885111a122c0a2889310761f2440b832908f60bac08e8169060a00f40ed50059df2400e1b19001907220ec3ec4fff89b2175c3744ffd87fe13a27fdc8311ff3224c4484ff78dde3be4418889311223fc27ecc5251fb13fd63778ff38a421b441a2872a9fe31484368834f0e5532166428fef8d862a327f6c4c70a653fae26785150a7d3fa63958fe79122224c3e983629fcb14147c48fc7110e122c44488330a653f8e36883451f8d3f862928fba9fbf0ed41f64fdd9112221a7e8c523067e061a7e4c8331df1321634f8fc9190a3f445478fd99fb2135428684631f6211ec26184c1138a2a240d78fdb88b2150a7ecc4d50a1a118c08e8125138a06bc0b381630a8612e4032843115161ba42db83e3151213041c684771faf0f547eac8111fa722243f64fd18a1a1a7c35e8a931f9f1bcc7e6c70d1f973c5477c4fb9823a04944e28fb389ba3eca642c50d08c61a7c2928a8f097e32147da481390fe204a642c52b144e12cc2508fc91f722a5408e8125138a059c1b6834d19093f265438fb9152a0d147e44fc1868e3f0278dc50d08c63c6a7e4c50d0d3e1b447e38fbc9e3712fc23d8f1b1df13f1e29086ef1f121cac7e2c887111222527e1c81111121dca7e0c50d0d3e3ef429086ef1f12221c4448789112a3efe0c3849b0e553ee67dc8fbd8d7a2a4a7ddc4d51f353ee628684630d3e1c1c379833906021acc3608fad138a3ede26181251f6b11ec7d8c81310fe1dfc0bd4fad8dae23d447b84dd0dd23e9c7d88a8f1f5a289c7d9c1a1028a059a7d8c529035e150c29f816307c613b42ef8faf8b4e1cc27d6c5230a1a3eae25f8fa98e1a14cc78acf15110d3e9e36b85290b9215bc38186430e613e9634f870c9f471abc35c856e9f4320ec3c74f999f423e645134fa189ba14ac0a28167023a04cc546850d1f362a3c77c8f9f9e2e05ea7cec8890ef93e6e28b853e9f332a1c7c9831d138a3e547cc811d02663e1c2868a8c9f3313740b38f9789721b927cac6bd06713e4e1a18f919e020d8c7c7c7871f1b224c3e94f8b8a521b5c3994f898dde1c327c3cf011f0b05ec7c1c7871f03224c3bd46318a4a18c27bfc6d71efb1b0c3cfc4cf0dc9072e01b81ca8b6701c43cf88810e9d16c62d985b109751d260df85b30e913dee02080ba8eef20ec3bb4f798b0a18aa7bbc35b06713dd62f9809f04be08f27a0c2b91e821e523d5c5e91ee5072602a81b50f56077c2a2854b03923da47b947ab836a1e7c3d0888111061e4c3d581c90a8e3dca29cc4a3094a14e27b9c09704693dc628a84809edf13642ee86e69edb0e0420483989ed7349c05d4f699e621e4a3f3c82f0fcd3d9e3d187929ecb0e0423a83969ec71e547a082ba9ec3161c2ef487b8cfa177a3a4c06103c91bae3a4887a8dc71b8c25286ea9ebf1edc427c87d109d1d6644187589ebb1eb43a08f2a8e771cec0024f5b8f3e22043d982b89eb316443144f578b363d5633585be90b721d443e885a9ea721cc441884c9ea33cec1604f4f870215fc23a83988ef31334240474d82b61d1e3a687788e4b1d1c43c471d8e3a13b439243a7870a0e9a7a6c5a70bbd3d2e3f2887790c621da30ac61505763d267a088589e8f1a643a1c7e50e8621dc354473d8bce06e439e4f458f5222043ef4f438eb23d0644187b48e7b024c204861710ae1cf43d4823490bf1d2442f47a391021e7a3a0c7410f45211e2a98749108d3cfe2f785f109f93cf615d8f3b8f3e22043d94f398f423cde44187aa8eaf3cc43ab4f35870a012c2cb83a29e670e14025859707491db626784828e8f1d1c3b64f3191021ea2797c5f30c553cb602681e48eb720bc3ad47e390fa1f8a3cbc1bd0096165c0ed45fd90fa1e5a019c57d0066073a054c5fd015208f2421c7411086154a318c515099614f2136c26d0c5b18b42ab86309e5706e402a81de9e53224c3c34f27893a1e2c43f881e9e4b01442ce81de8a73149429c873109ee109a3f8c86d0fe13c8e29284d308b214f2668c1f503d23342790c52509aa14fa788c5271e2117d62fa865e8bef3c0c0ce83ef82e2008a1f4c3ef09460fa22fac5f70bea13f278fc4db02d13c7626d816a9e3720cc2e3c889102117162e385450b893c66409887f0efd3c5e3be8f15911220ca404c3f308191d2e3a588089e2704cc0b44495893612543954f11876a10b2787c3b50a4a112c2144f0d99aa33840fc8ce49e171e1c44987709e1313740b54f078e5605b63c7883b1135058e0b684a702c5029e053823c9e0b166c2f486409e0705240b7819c9e03148c77e4eff8c3a18942b74efd86863bda77dc6690cca3b4a77cc51d097e14042994ef7827e061a77ac4c70a5d349e04e80a109f9333e0da81ca9957333c01780291955333e6938025199d) (ReplayFast.packedGroup 6 0x36451350418a560ed42279040950f141c28e84e908c62a1c56a50d989a22a1a86bc3570e6943562318478a1a714ac28b84d7034614fa23ec145033e14ac19d80d503350e6e23e839b0c554346292845d0a750d861a1904306c1433e7ce87d4a19b0eac1e950cb91261e1c85450c9823a431e2679052a18b0d0c85850c3a0661c721b3c31b056e0d9a860c1bd060d42fe37485ab097542f636b86e48903141c3bd88311df22b5423486bb090142ee29190a91dee2b7419d8f8aa173110c56850a3860e428c18450b788621a542eb8ad1087e2b3a85ac089021d1d16002882f0e8942ce18d8366a163141c544c52315112a1e3648a86a15f16142b750ada08620c2855c67d0e39120628c8480a153148c1a78ef6890305ec08e8480a14f118c08e847aa14b20cc444877d02f9428e02381da902f04740568178900320ec40b415d912620020aac15d091a0552850c4e102f5427e0ac90570fad414e234905290d721b44354f97894e3e5a84ec6d90b921b821dfc4bb0dc2175c1df509b827a416a84cc15902b60474092806b15aa2b3c3bcc4690a321b243bc50978d7a425638e90950dc9414e35d90529fd7130c7f54a8788d214645435093828a14ac0cf819502d6059c06490929e1b396c1078f0ca12b187c30c9054a12704ac83c5091907220ec3ec8368a11f0cfc09d908d86c63e3c7e8508b9fba1f52844c6f5069a3c1e2908f069fd314847f45087826a04bc0114a938a3a14143778a92a10b1e0c41d888c9e0f3c1c0c3508389a2059a815c529205542067c783669f1b3e341b2507f823a05ea81dc0bd207541f63be817aa0f7022478e507980fe01e4011507785d20df283ac8890f951efe44987bea0e7194c83750718756206e449881b093941be36d86dd0add419e292845709a614ea3edc7dd0fb5414644c880790da201a815c6fb0e653ff636485190e3d3fae09281589f73148c1a79050952b0ccc1be4a938e563fec2994a8f867a0d8a543c133090114be26284450a5d289e22a842c938b1bbc7f848f5a0562a5429088f5150e271454781a9144e0d3c77b878f1076226c37a8ff0951b1744835856e938b419c4e2902b152a14848378a271fde419c4e2813b20562a542908fb8951712640ab48f5a0ce27148158a950a4223d45139071151e149426a8feb0a7e3eec54684ff1526118c09284c315161bbc1a78ef70f0e1e2444988890ef6203c41381791ffa11e2838d067138a23d4513813b20562a54836c5210a0e3fb47dcc83111261e1c1a7818691eb2a1c47a852b20de2a3c26a8feb0a7e1b9454684ff1f7205ec3be8889112a41b2837ca8720ce2714283902b152a14847f6883111262244836883311121df447a86e5099e2a347dc817aa0db40ac54a85210d9a1bd41a5872aa0d7186437f871a9f0305ec7c08890a0cf40ac54a852120ce289c1a7906b1526414637790511ded41ae54381ab20562a542909067144e23d426e86e5069e12c477b878711261dec25c81671f76047454790698a0e05ea833ca8720562a540d0906386960d446fe50538a3212027f9c89311223fca7f7c5071fd93e663e987d9112620ec3c388391fde061a7b8c4691ee12a267f6813b107a061c3c8c7dd0f212a1e5438a89138a0c748314a8995122a3c7cc8a8720562a540d19053144d2a26543902b152a2a244e29065863a412a544c8f50a0e2a1c371902b152a14848328a271e021e1c44988310a6a2a245455065833e3e62831d02b152a412c5434f999f32418619c8df69f332a1c6f58f99063a27127cccf991bed417e27d871ea0bb21fc3e0505b8a0e131c7f6815920b320d482bc87f0ee9415636c86d50add414e37a8f0120a305b47f8504f9112221c387504d8dde3f9a825c6f51fcf0d147f38ff29f1b3e3444843618fa60d8243ac87d10e940c6290850720612a462948355032e13ec3994a89888610fc54885d71511402e8058786a093131c28e8f0b030d411e38187010add411623687010d391db6234876ca087224c3c38f00a083035c214503f88d2120281ec5050a3a1f4c418888506ca14d4339870ea07702b408350398c161c4a81bc46908f940d641d8838a05723d436b902b0dc940ce2f6867d1ef140c626390030a6540be2618125203e1df44448773205b04f40ac501f8a1a407a815c4dd099e13544e28a8d20462a3a814c17b204f3e743b9502582763e140c34f0b9e160562811c5011df220cc444877d203d408609d8fd0a03f04940bd50198b123baa809c52906ae40263268736a00f052c1dc84ba9f5b14a41ab87329f57145c38f4fa782760cfc7e8878711261f4c18e8362990b17447d348f78f0e224c3e9836490f7169c2c2887a91eb23dc51385231f562a5447a86fb152632144e28fad150e404c34f81ad151e402480c888711121e244198fd11fdf123429948f7990a27140cf901291eb3eac54a86d70a521cc47d58a9511ea23dc329865920393ef632986590add32167f784c3190a2a4c28584630d3e3ef4092847a9f7b321454988171076223480f4c859f562a547de8a8f09aa1b5c2948c8511ea23dc37d85170e421cc42f68fa30b4e1ba27decfbd0a0214148034fbd898e147429988331112221c7de901f8d3e405280ec6b30d8215ba80dc64d0e614066376870ca0231b5c29486af0d721bec8084fad9fde3eac54a90092026)) (q (ReplayFast.packedGroup 6 0x1b8c24184b90b6e2b441c58169087e01941ea4dffa0ea1e223c3c52b1f8111e656a8fd313aa059423c878709b22b6c6ff81a714763ed434f86e50dae38327dac4c3024a144c7da4fd38f0e06b46ff4e0d9f722b726ffc4790f0e242e29284d91fb51e1e56a88f515ae1e1c4ea81251023147418f909a8f0f059456d8ad508f22b5c25f851d0a2614cc41888930f0e204408e8839033e28ec0448f1f02720d240c348578a26405241cc08902c5204656b84bf15b61df6289851d0a6620cc3bac8890efa179223ccad502ca2b6c28988f5159e11e426e84d513aa2b5c092806b0a3a1dd22f2c51302f511e656a8acf02ca2b6c28988f50bca2754092901b00d613042318479102222243b988568bcb2b542f281ad15aa23d40b285e5121620e4567890b15b216ec6ff47ff90761ffa41ccadb0d3e2b6456788390dc61b64568862d0bbe182c1c690189c0f20044464dff95b22b3c56a8adb121e2b44316860b071a381c7068dff0b0e0e7a485c1ad0a4a11742a148879fa61fea3bacfed106a21fc3ba8857863e05522f2cad7159e13040b28adb0a26179456c878f1066222444386f30e1e182c56847a98b16177a2f2cad70a3a2b3c260846302ca2b6c289890b0cc214cc4188833112622243e488250efa221c19c86f309d205ec386870f02fa047434f86a30bca0254200861710ae0c2444082eb0f5208d419650498dde144c386501b871a2b427d4c51d1f513fbe36b8ae38dca1ba43598c8490731a7c37247cb9faa0f3a067c51d1fdd032606480cf00451e3e28e8532830322243be818082cb23d423e87cb02ca1e3c26784d509b22b8a152c5230276061a0b2c7cb054a1bec0b2847d11ea3e2c19d8839097a133c26c831b0a0e147480d82b706be4004299501b93ba2bec8818ae490731bec7c5833b0a0e147418d901b06be1f543ec888910761df441c817b023a414c7f78ef913b1406e18d86fb1f160cec15b89dd06ae291c09d9049023a04948298afa923b10e486647cb89ba1e3e15286fb1f1614a436b8731051611f447a87cb0f1e0adc74c478f82ca0a9448e891f0df614a436b87310ca619647d186e489031af437242a588fa23d4152878f097a133c26a84d909022b8a3c7c8f508fa0c6c23e82a511ea05943c7904b16122c1415b901b067a0d7a80dcf9b0fa6224c3c38f01034e292a3c7c31b0a3a1e3c58489e1056e42447f74361823a40fa152c47d11ea0c6c23e8165054a23d480d8b09160a0adc86983611495406e825847c854b137423e88f506360a927cac6ff0dfa15ba152c50708fa059447a878f16120adc1b487d50fb2222441d877d107205ec77c811d0549059623e88f502ca128425284bd09ba133c26a84d915c6120437d901a9dfb21fc3f74ae9a1561b8a571cae315f2276c035832122011206574832109022782574c78f2209059685b81648f973e5437247c18c3e43f20b2d0e302c90a968298afe82cb11f447a816506361f04152847d11ea43d43e549259112047483e47cb86820c6c57189db00d6440457c9053023a05543ba887f0fae0d8a3e0c5070f1e2ba44f0910500d6414c08e90fe8f1f0d04883416588fa23d418d88f508fa24940b282a5a1ea2c120b2c8f508fa24940b290f50682148452282a51dfa0abc84042a5948a0d0437a852106b21b4477e813f0f121e2c3c7888910fe20ec3e587c111360cac18c872f045e077431982a482cb11f447a892521a6246448d8164924b0c6c19e85070a3a24948838ae914961314884843f15e944268568530924b44242628481124e24940b2510995d2441e37a848109163fa23c2c7dd0f0944164f08ae915fe440e03591018a1a049487fd02902a943f630c856ea1f307cc18c50d78df63fca84cc6fb21312246449852111221caa7cdc5251f354266294864d21ad3fce294901a8903141c28e86f50a663fcc418447d89022b5c292851709aa14ec22c90f909022b5c29284d50a2e11f437d86d70e621af438d86e10b0a3d3223ec8f5159e11f484c8adca1f7415c0aa509993aa132418f813d2132439c3b850f989022b5c87bc4d521eb145c868448191ea11f42408ad913aa131c283851d063e04f484c877510fe20d485c8ef4a1e714748788fee8903120456e90b78df62a1e29486d72035120637a89d5098e141c28e834b063e1b4409e90990ee21dd4449887f112220d43978ef50c660b5c85b447d950e11f429486fb0dae1cc42408ad70a2e3bdc7ca86b90e4243962f6862a9def1374372448188fa1bec7c583571476147437d8f8b0676137477b87871126120223ecadd21ca2a1c23e8ad8a1e320c4873c8931122437e37a85210696437a23ed0ef1476051428386f509ba067c23e90e7159e02240b550ef8a0e43b637a90eb869a3efe7df90e9891a122c78350e78a4214bc41888931122437e368872a950f243448790df150e439656b8fbb8a4a06b47dd50df89ba1b5c80886e4950f2b7486f8a3b150e2b3c871c5d721c12a1e26e84c5069a1bd4283851d027e1b4485487870f121e2c3c78893111221fc41d8831104e207c44d8531150e1cbc218843907e2138c3198ad3093a149c1d48426a1c31af437150df89ba24344878165833e051429582d701aa06540b7817120f205947bd8106a1bb067c0a2852b05ae0354087819500f201fc0b783eea1b714a43258731096a) (ReplayFast.packedGroup 6 0x289c56b4c4395ba2b6c40d8a93061e310a82dc4cf1fb704747e0c6c3207d2a2e4ea8ad5098614340928fc1151604040828ad11fb614c456b81a708b228ec567813b071a055c67fcfc321a92a2e7e089d515aa049428684c3077e2b4467f808b159e0e3486a881510321fc43a38a8b07a13f064ea8ad5024a1434261846300ca2b4467f81051fb614c456b81a708b2114c51d8acf15a6148c09d838d0756435440788191e52206c3a38fc11fd53f6e56889d515aa049428684c3077e20cc2e390d508f63f6c1c6869f159e409626c85dd07d6405e25a86e699ff2754092850d09860efc80b90d5101e20642e38f290f0a20cc2988ad7034e28ec09d818502f202f40568cfea02f0e2c1c69017159d406631c841ca02f17741f44fdb877e3f6c11685dd200f16241cf4fdb83aa074c1d34fcd8676414a7e0c31705493dce267888299ff0b3c0854499899e289a1dfc49908f2133c1df8ad708fb145429f43bf88fa275447a8adb0a260efc567806b19fe10c477a4cff89320efc56784790c622b5c792849908f218c456b88f513aa0efc567806b08fa2b6c2898ef4893327541df8acf11ea01ac23e8adb0a2612642188cff08ba2b5c77ac31f1de933fe24c810113aa0efc56788f500d611f467f4499877e2b3c23c84cf0932289c56b8f25887e2b4224cc49913aa0efc56784c911ea01ac23e8adb0a2611e42678f2501ce03fc5138ad7210220d477e8f990b6e0f4c1ea83a907560e2c5698f7309d610a27ccc6970d2a17b4317858d0dc53dce26786c3206d3db62c783a29e4b01ac67d4499877e2b3c56c8f25077e23d44ea8acf00d62b642dd84c908fa2b6c2898479099e289c56b9081106a3bf482b83d307aa12641c581570d863c4a796c03b007e11fa792c44115a10efe23e8adb077e3c9422d8ad91fb62b42792c3bf08f2133c47a863115ae3c942eb8e0b1c0a2b4421a8ad3076a0f943cb8d9704020b5c6e84f2588f22b643188ad7217238121dfc47d15b6144c23c84cf13aa0efc218845b089e116456c8ad315a22b5c1f9860b210220cc7ce87fb1fba102c1c5870f0e26428434f8f13823a120a1dfc479099e11f451381b30a563c4c2eb83bf01fe1a5434b85ed0c5e16342c786e1096a0f921dfc5d7099e11a448783ed1fda12dc25a83b707721b0c1df4f1388f2133c5138ad708fa2b6c56c90b915a233463169018944f145429d48938da21ca2444c69f0c021c22441c3ed07d23fb41d4838b15a62b441f9843508161074300863305ae1a42440c4370c16102c20e815d0ff121fe1f48fed07163f023f7c4dd0fdd0e6e234839a90fb13747f748738a0a3f32436c51d20b52196291902490c7143480b48618a3a3e6242cc1bf1e5917de29585f68e7b092c39e48558a4e289a0e5c583039521262959006908b06dc7b948418af63db241fc1f319a120ee0fd8f24806706d401947dd89a23c4a0c4c523031114de28e853683bf06dc0ef4235837208d21cac38107290e5e1c0839687270e041c9439987020e620e7c1b5039d107e28f841e88f7118c23d447788c611da29ac51d0a691cae290872a830b148c0c2418b8a46062a394c5210e511cbe290872e8847147c211441d8a3e1072210c51f084107360da81cc838f06d40e347cf8fba1f3a410c83b10411d9641d87648f0720ec3c147f390761fca002c87d00091da643e87688ea321f43a847c390fa1f0a412c883104920be44188728fc3220c3f0476791061d9a3cac8830f2920b644188588b4b21b42d247fd90da1ff23fbc87f0fed2076444881c822f222408b47fb91121fea40fc893103d1f2644987c88fa31f44432482b8fa22152406c7d110191fa63e887e88ec320bc3b04753905e1d4a3e2c8630f891dae431876a8aa722042a9473b91021cea414c88110c11d76440875c8b4b21242d24553907e154a413c8450aa52096420855289d320b42744823905213a2410c82b09d1207e41284e8903b209c274449d904212723fbc81f09391d96411849c8e7f207424e43f78fee0fda08bc765022d001639f80048a5f14742975091827e061e2918186a103131c298c51d0a6141f60a281968e5b14843964e0d8a5238327a7c0351e9d1eae0dc87aa873f0e141cf43a5870a0e9234ec46d0d39029e0e080a683b706f40ed41e5837e07922a0c5250a8114fe292853e8a7b149429e453b8a4a14ea242c469090911fe234847e890711a424143a1870a0e821d1c385074510a629384288a8714942a1423d838208f2215c5270855109e2938426885b149c216442f8a4e10ba39cc5290e711cc629487308e6b14a439a42f183860bc20cdc52b033506562958194832f14ac0cb41998a560662399c5290e651cde2948736a0a71bec7c550458db641127bac1c11ee902a60e080a89e0714ac781504ba1722b62546c6e50dc6427436a8a8c8c8f1c0c3808647190a4074371419d8a560672804c529067640226f3c62d0c16379a67fcad915b62b44316860b19fd40663058eee9fdb0ed422783ec9fb718b47e9c60b1c1d3f065688ad30c160fcc2054ef5827a131c28e815b20b23bd27dac4d91f5f175c3704e0d8dba3eba299c4790a66133c23486c302661b94371848309720f8478f47ef82ce058c25c80650dce16dc1ea453395ae2b3c262851d08f2133c234816515b6144c299883510fe1fbc36181330dca))) (q (q (ReplayFast.packedGroup 6 0x110c441916d911a45ae81a8534a2d30fcc40f5167808a0e828b2c4b902cd458e2ec90e0a2c31374546511d8b260e9280dc3ab07853c9626e87ef8bb21ba21f5d01b07d62b5c79287eea077140425f843f071a40ea069c0d300453c9608e8acf15aa140425f911d0d3e11ec2e388331e4a14c288ecff708f14416882847a947703240ce47ef95aa0fac5678ad1071a2b5c28084bf087e14c441985c708ee1a7c41a8efd14761fbc0ac4a3b95ae28ec80d4f998dae1ba275bc53302b128ee56a8ef910623ca40ac819f14763e6475b8ada90ab193c42a4f9982b212fc486890f09ba44745718f98a2bf402c298515d810e058a8adc6fb22031b5c398501b95ae0fac5678ad9088a440456a85010a5e20cc2e384bf106a3bf480d815921aa11dc08e869f0fdd440656a83eb159e2b5c25f8ad9088a14042988833124a056423c80872201456625184b702d1455e3688cc2a2ab18e4449510182b22b5456b84bf033e28ec56c83eb159e1114280853110623ca48a881392201454e2ea856ea2a313740b4514f8b2e0e9a8a6c4db096e116c1f6511d8dae44741a78adca29712e40b55149900e20da8a3c14502d50fae56b8ad507d611e28a2c1d300450fae0ac808d0a0212fc2ee878f1066171c1f5811d08f6435434f838b2049450e1a49090a2830e2c86a43eb87d63c7a89fc6590ca63e8a89ec4b5085d44ee40388990e593f5e1c685091fae435289cc34d054944de02283a2a26b148409e86d10eca226c39451338c9e109a898c41d20a21ca2897c4b9032d44b634f8ff78bb21b8a7cccff715b90fae26c84b709720fac7cc86e6a2571aec81b51298ffa1e027d6c6fb1f59449e2ee85d50745429e34f90a6a24b12d43745123893a1fc41e951218cba10aa7eacfd508ed0d8634f8360a23f0ed4214509da13a3e5438f511d8d9a1b5c5498adc9f331a7c7cc511b8756107a412c8251099446601f83a0a2131634373504b8b1a18a27ccc38b08ed0efe04d80ba82b3412c0ac8431077e2b4e28b9114877f2b4c1df82e702b210c42ec8f9895a72b448258159077e2b642208437159e2b4c269808b2211445e44d8fa10315445626a853aa2230364215504b82b210c41df8ad720960b9c568843f086a2b3c569808b2222444e06c810ea223056456b8ad1087e2b3c21883bf0116412c2ed83e9086a2b4c17381b32082035c1fc810b008a02ea887c13b03094436283878f10623ca40c2504b95ae412c0ac510b8116442a7fdcffb0f1d442e26c91098bba3fb2883d0d5220b171c419878ea1eb0e3486a840b102b1ff440a503ba1aa171c41985308f9714241c687cb21a91d2e20e86770e9621ba4eac41f20761042443c3cf110e102a0acd0f513aa117456881591fc218b456c8fe11fa62b6a881c1490045330e377872a93ab2b5c661850713aa3e7e7cf8a269ee703540834de786ae414a661c3bf13aa04740928ad5099e431c36184831986022c79a83390619330e4ea812515aa04748638ad7144e20d477e8de702a2131c0ac83bf1ee60b9c5688adb15b218b43058cc29bcf04744ea84c721ea05641df8a27024a20d456a8efd099e431c36184831bce0e2c2ec845b08aa0b9c5678f3515a608b41d5806507a144061a481869bcf2b4456c8de715b543fe3fb88970e5d43f62db86e6a1eb056470250e389aa150a869cf63199d42ee40d880ea173190c34a50ab890a3cd41864cff8a2204947f5838d19fd209e3a28826a13716241d1505b8cc6107281cc09f01753b963dd82b8951717e411e440d8df61cc21e1c3f3083905661df8a8b07863b941e181050202056454589d5098e289c41a8efd20ae10347b9c4cf077e047436184830716310c5678f3507aa16dc1164a278a0e42021e1ca8b099e289c545909b02b227542639081106a415c1e1840d881a055a1e1c9d51516426c84088351dfa131c0ac84cf077e047482d84eb0d86120c1c583c3159e0f441d483ab19f62b4c07384288787022c2ee901707d9056654583bf02b20f0c772cad70a2a116436184cf0dc640dc81f85d510fd3ade85d90a90df62b721e1ca8b02b204140778065099e0efc4ea852d098e06cc1e185d908b608b436181d519a21b9c277851909721b3436b8adb033a2b7419d8a9287872754283908110662b447ee852d099e0efc56c88831886117c37185b70baa3adc863851907853ade283908110663f745688ad9110620dc43584cf15b6182c33b863319a213ac21784b50dc9334681b903f026a0e8a621c5dd0dc5220e283869f0d7640e456d440d827a27521e2c40b09ce1c3a0acc9d5078a2b5c2638158878b126454543c390fe40da0acc9d5027a0efc20682e70bb22a2c4ea909b210220c40ae88330ff6220c41a905700ca05641168f73159e3cd462183c3078a3b92621d09b210220c428e84cf0d8640dc37384830a321b3436b82f9188521fe02483a2881b0efc16783bf1516019484d89d5210220cc3fd8ad910fe2b3c29681b315a233441d483c307562b4c06b842902160fc4056840c99a30efc545909b13aa420441987fb15b221fc56788351dfa2b4426786c30dc616dc1e7838b206e14646688ada90ff133c2ee83ed10fe12d456d86bb0dcd220e84d8065099e0efc4ea811d02a2431c36184831d6e1764173822d11063cd275bcadb15a22b64316860b1d6d426e2678507144f) (ReplayFast.packedGroup 6 0xe9a00dc00d003602ea66ac58f0b261c72664ccd5040207d41068cc899ab48ac10381ef19a9491e9238e98a45748ac66552479c8a09346a352459cfe38fc1208e94a46b48d472252439c7a091c69f5241861a48fe08d82f0a45f48fc9178d2f0492348a917c24b245d48fe6a18e41048e3a0291ec1ef03ea38aa91dc01d001e02ea91cc59103b50b6616c8374a46f450c47141978342065a8dfc4bf237d48d66a382471d0948ce0d78f9aa46338f469f824d1d2548be1298e22a45b0c946df40a7814e13f2915c1fb1c2948a628880b302fd489e39a87370dba411a912c5030a61488e1aa920ea443140c2218530a43f463c3c7521d8872289a90dcea501f634e28d5d1ab106548662828530830306043c45217a04e17928bfc34f22fe42a290ac45b0bb60fb2909c1e30b693e867d090a887f30fe40115211899a0fb2907d1f907dd48367ca8720893b201c24e43ef819247e40cd819902960fba905d06f0e6d482606580d10045481e040807b0045481682390738e6641cc39a5203898e1e3a900c82b0f3947fe21e8890a3d706948f551fda1be29e28fdc6d1152547e60b78149032d4416280910488f311e41ca51f78b8201c48fac75310a547ce41980cea3e305bc27e442187e61082881c4f70e6943d60a59102a03311041f983ab2031416e22083f320b643d28f7c0d503313c2e09284c31e1547b644a90dea3d70d448f4c0d5033544be897853f23cf12942538a90a25f13bc2768355225e47961aa8732a0e3147c83851238a3e0eac89151e3824a35da8f0c60b23bf1bcc38751dd871a380285dc3ab2175476e2b2862aa3b30d4c39b51d7904222328eac7030e71474e309870ea3a3188c13c51cba396474c8e88e72a3a709041268d2ea3a3091c69a51cb9c56472c71151cf8482093c74051cd84923a5a8e5c2431a45472631182709e1704ec78582a4a1ff18e41d590fe8b5716ac2d484baa38f471c21449f5897e130c26089f4a38f0a8421351ab8ff610428d3c5872355467e3688891912214c28c9c38d21a9381e7038f88a17340d4298509588a21502809c3cb1c013cde873888495c73cdc3da4acf8a2605f2226c3b5089a0fb223ec159233e2b3c0d88afb08fa469a363c6c70e392b8636b9012922b3cc411a447d95f211f44ec82e90a0e245448b8ae315fa464c57f90a91e5220c429886bd122a245c199909509b22bb421f8ae095c7141c48a89171f722bfc36b86f322860d243c48f2910ca41d4418811d065214c417584310c8e2b8c1b683090d821acc36f90b8959f05640d88acea38b1bbc1a688571f8a1caa814d02902ad22464488830a387172437151c18f061f328dfd00b23053f267ce8fc890db049443651bd89b2175c1f246478dae1ccc3238736a377321437151b990ae46de7ee8788a33f05640d8919ea36b207c3bd51b393c220563688814a363130487a4f81824a3e028d7c1250a1a0d3c43251a9a1961dea8cfc159233e2b3c8d45177a2ee1dea8d4caf90a0e11f4330878f10623fe48d490df15fd46a635e91a8a35b210c1fb51ab8b0a1c728d4d05306da1b8c38e85850e3a1bec36b90e50e612b3e0ac919f08fa2b3c8d489db024a40ac5828f818a1a3e0486f51a99df220c47fc902b2046437c4f0502b86aa414a567c50d159e276c52281251f0a450a567c50d1df220cc41a85c720ae40ac4d88125027a204423d886d02ae23d434f8acf147a40ec51f502b9df220c48118f29215240ac36b89e0a3470374217519fa33e05648d191a7834a290a8d1d19f02b2468c0d289b0904b20942e151a3a33e05648d181a51489468e8d18158a34b04948ce51a3824a033c4198f9d034a17945244f598be63d628cfd19f13b22be48d0c3492161467e8cc916f13b546762f2919b9e2e033a8ccc1250a1a0d24432519788a2193c34a519589d614ea8c9c6fb20221b5c829873106da2ba28c8cef9231f432c418518d807e0e9a8c5c38909f94626368834b1525461e3268736a30b45843c751838a0214c28c0c64b084d45fe0b6872ca2fb04ec8bdc6d1211145e61a9865d0e6d45de7949142a2eb169c82351738e661cdc85e86e90e061c048b8c5a70b0e15ba8b7cef922c30d244188f29212140ae85489e12056453619d9090a28307541134adb83c2089256cc69f21792b562c68ad18bda15ba567c06502a24504812490d859a0dd232bc5ad000e0792328c1ff1d1d11f623e89d9098e2be223ec4c3097e276a23cc7e90f390fae32b86510add05660ac847907d6243426b847c88f311e41f5890d02b2135c5688f9b15b6150c56a813108ba116456c862d159e0e84305838d1dd511e64868478902b04fc84444778a12202440a847688f305648ae847895bb1bcc40f4ad7827e2714368890f8fee225a486c3eb035a0562299c593073d0fae299815907d624344878add15ad3e9678b878e9d6f40d43c74925924a20ca56ec5190d76458256bcadb15ae14148a68acf098a1e3c4198fdd1d6e14cc0ac83eb09a217647cc8add0dde3e94371514d9d6e056404685330bb62b5c28283eb09a245348a8811d02f63e7441985351ffe10c425a83ec91070ed4213453382b20fac86c85328fbb139c208453382b214cc56b8ad915b614141f584d122de2b3c29788331fba2b4444186e50972021c3ee516f82b214cc56b8ad915b614141f58c4315a2)) (q (ReplayFast.packedGroup 6 0x4e363078410a12b0b140ac45398c96114484a85390a754e2e1c5869f26154e262298630a70f090472253858d3e0c229a0c50f268116ce41d80510b654e0e2278f10a703022c1f6537f87e6057440f848f07854df6035815aa6c715549b147058ad6159c1c48704a6f7012c8a7449da0320eac24e53798cfe1cc29bbc3f307561fdc4115113889e444a0ddc1b903760cba9bac1d1061949069208306a6e715742b4862aa6e3036c031536f87be3cb41d151db8ab2476a26fc5f30479104e0de81c104dd103e20784df08254db60f1856e81a303440f082a6a6d7074413750ab8d9242aa84dc3dd21354da62c785f10c4d4d9e1668372a6cb17cc31353638abe189a9b0c2e106f94d7e3098b08a6bb078411452d58b2a098c96a535b8ab215943135359858e0dca9abc52315b94d5606c83f8a6a710d491240d387f6207a066c0cd01a54d463008274a69f1e2c854534d8d3e0bac184534b877a10ba9a4c6fb0e414d1e22a864f22214d1678a90148db71b6c8c3534385c20dd29a0c6f323a54cfe30d856ea67b0d4c8c3533b86a60dd2774c38d1dd1475692f91d50c4d4ce61638374a15740fc26690aaa66f06f4182439b899a0e6a99ac5032405422609d90888fbb13843ee53338c161c2a998c1d104494cbe1c3846b09754cb605b80b9004545962529164a6570b5c22a91129fab0fb41f383a78b120e9a03bc4630a12207203acfd5079d000603a800100ed41462208609071e102a210c6390e5a41442105329861a0c1434d82f0a64f23b447780229f5b3e6c2528faca64b036488fc44f223d4c8e06c865d08594c86229853d0946129c21484f90329464e2849192a4d307d4934531f8a0e487a8f0c50f23c13f5e2608fd68f9713043e542558be6095298ec24324cd2d2e5a28b4a969310f45a442d986620b6293bc1ff24ed473612091cc822f119c08b43f787060fda8a4c52922914c6e1999310832f05140cb524b813e492a0e5c4d5217906d60da81ca908300c442051538996454a919c4d7246544be0d4912ea6330bac196822f04ea0bcc1394fbf8dde0d1c7df43f9885a10ac1de83f88cf714bc222883710d619ea36ec1af1fb11b6e36e86db208e190c39a531788720eac20e488187e6143c4405315833e05140b5878720f14526235838709ba1b5c25d4ebd8dea4522756cebd06ba3ab2989c35320a54c4635e871ca61f131c261897ca61b036421749119222248c4b4860f134942e604385de923f42e444649119222182c309891e922325943068910a617132c28a9036a6130e241c3845301b210a2983c2df06620df2982c6d724f14c0e1a9837a8e0b1c1427e52f7843a076a664c45b25f520fe66492f7107e38740ff8cdaa487490c73e5301866a4bfe16f837c929f10c48de894d929a10d421f894e929b257421c894ca5fb140c21a83f32356460a97dc385070e022426d83e6a5f311541c4838723014bde6648ce51c5e07b472d51bd870a0e1c8de50a58a0242948c152f5843e428a979c21f25ad46fe8df818684ab095431552f18d7a4bbe26e90bca5db074418352eba4be189c2f78730a0b70eac28884c9071a049486a87cb101e057482d51538a2a11fa431c5cf22a51c4e26188628e171c2c2708712a5d3463c29a52e7954a0d3c51452e5808a4b8e2c783a6a5c301ec56d52df8c9219142b752dd843e076a96dc29d04554b662ff856e91a3229c46890b112353cee02a8f3a907706dc41d5239808648e296bc58b25ab010c0ed52d39ed249ea968c3010dc94b3e17f86e6a59b240447f9078a597162c11092c9807a076a958c21b25614b1e2ef92c58abe18aa936c24324d94b0e15185af0cbd4b0611b8022a57f16bc0f252bd863e3c2a95dc5ad03c94ae602d8059054d4ade529838d14994ad619e92b386960d2452d473d8af61cf2958c5ad255f016c0f252ad8bce08d2955c5e30c2d4aa657182bea54f013c03852a582021a52951c04f00d905b60b6872e9ecf3d9c94b52a1898a2c4294fc507098a487a875c5130de643aa949c05125254a7604b8234a53717a411a52998cd6166c2e0529780aa4a4a94ac05503bd4a4e2cf81dea52317a4935528f8bd249f2946c66124bd4a2e02a859d03bd4a262838178a50f20c48c152858dd21b942e4901ca30712fc8c152838da212fc54952818b8249fe41587a6a4fb025c935d26b057149ee01781c68a7f135c29f527989ba1ba293bc24124eb00a4667526d812649b2939c02f199d49c679a83a3007e08b2937c3df1e6949b62f482bd24d72b8c11a526980aa49a27a1c2bd1e8602d2934c59d1e770af479d81de8fd315142a586168eab1fa43aa5267812608d28f7c35123dd499637983490a2642443c48f9d20ea3f740be832b04961c42931c96112be008a8f7c1a523dd498625c8731053a1cca5a5d261169610e45b54b4588862d125a4c43708762d225a2c43d088a2d12930c435087e2d4a92fc5ed0c4d44ae267851922550e961f08589007e0e92884c5852211046626284390a61028e08c80a3004548662629218a29310f431c925d0e52122c24b85312292107292ec8991136201c81a841d091214c292dc63920321b4489d52598a0e495e801878ea4ab13142228890a4a734d471582531d2d49462ea86e6a49f00fc2c483e1074549362f9859104b618aa925c2592493010c05d522b8a32) (q (ReplayFast.packedGroup 6 0x125c39454c58c26182c57d540b8a26502aa61c31f1d6553062218534a44b3f148f04f159e2a489202cc059033552fe2839184a97b1bcc194509789ba425aa5dc623288d4f9e9f383649d6f122c75b54b9912a1caaa5bc857023a0baca5ac69f06154de69bc8ad2a9671bbc87454b184ea0bf413953798df61b5c9bc90110e3552be6428701220152b642b94ab8d3e072aa54c6532201529e28284c727ce51f28c7d1430de63ca481e45a98e3e1b8c37285a91f2943a618e8fe68f9f463c874418b81825292089c33f07e61444291881f09d220743bd87910f9e200c0be817b03163f44195901b005a02bc08980c10f5652963a287aea9474ed4821d0430ef552867ce93b4a93f1b042c286e2a93b10d4912949ba88a20c2a4cc0d50339525e15d87b70e824a5a7aecf5d1089525636b8736a5b311ac23684f109e64b627a5c57f1e95524ea1a8738a53b179c94e549188060f241ca548f87ba0e7aa46c4d70a85522e11f862a9e9711d47b28f4b0d591d0e23a87431ec91126332841b08913d9e2d6805f8e92079402f84ba839b3d9c0e654899a061aac68654878cce4aaaa42c1150251520e004823703b552066fb8dfd06d63742a3fc4fb033951f618e8a8ea05b0c74816547b834e242aa3cc45909a614eaa3bc1ad0a7d51d61a7925aa45b05bc0ca4ddd8c16144c3779019209e200a3b5c1af0a7d035e22980d6884310dc21047259bfa48b46ee46ab822a11d434c81290e4a1aaa1ccc1290ed60e62a39c1ed03fe3972a38ccf707963b2289dc437227551be0de81bf044951b6288851316f551ae7ce9469906614d28d5c50f235520e60d58838a3570fcc21a860b235614d2a29c1a71e455146a2894529ba71d541ca4a919bc236c41928dd2814706840a286d71521016626e816b02ce016401d80a2a8cf457404382fd044951961a8837a9ddb3bb475386691d493bb6336866b1dd9518e0a291ea830b04fc0c25461809e517e0128070a8bb15c42ce83cd0cde1702a2dc57510760e543f087a0a4a7421c7b84d23a4a6348aa2cc1af08f917ee2fd823ca8af142ca1d53d98a263e747ee85e5202a04749ec5455840249ca71ac091016938a67148e3503ea385aa29cd891b16082c6c85253a8a6494c1268d42a8a7094c1278d349a4739046919252a8a3514410081fd1bc951466e582051b85513e37d8faaa89b1b4418c544ba5be1a3aa24c14503423c72a23c3372621511628f850322d14c8606a82c9033a042c781814b2659035e06b9321034e13ac2778429096e06527c6c3451f1a3fd2a21c343027e192aa20c7db151d50fe22e90e2a127424c0b793149e4b1b5c792543d8a0e1e3aa1dc12510c950e637d865d220150de36b9178a86b174c2e69046a1d31bd48748536a867141429a543190663f74a17c50528194c860d39320a703116c9c051938982464a7dfc5051f7d4b3604392cc95af148456b4cff898633fa82dc43720b54cf636b933ca27b44f439b542d8b9a1b829a2c505268a4eaaa15c505282144962519124a84704fca115429887a14d233dc5bb0cf5348e1288d22a017402c29a542783c608aaa12c6ef0e1d4ede9db86a4a5c30b3c970506d827641b2a11c6d11e0d50862eb83e8a83f45ac44d4ef580d63bd2991c44f264550762c881d10c5518f605f863d104d1ef63de82bca837184c208518b88d6462aa0cc5050e1d4c5e3199316a82f17f4939533783864cdaa0ac6f3282714149d594119e2a1c3a3b5c76b0fc9503e237846d05e15036379940b8c1a1c3a78fc08d1e3d50263f0884ca72f0eac9cb518188aa4602a03c0fb01f21a5aa02c3b510a94f0e16793c2a29718cc153513b8c7244ec1e144a5894a452aa01c6330c724e0c5945401824a11ea9ffc12520d13c2e1a48f0aa6eb0cdc9ba53fd823a05e29fdc3ff00ed201622090190c720fcc1d58805226213943fb53f9a07e12142668f34a7ef11142218b0ca1b71bec86d53f599aa44da9f9cfe927bf4f7c1b153efa7de37da9f8c2db1ba14fbe15a833713b54fb615a8364a7d7111429b53e98fa21e9a9f3ceb70fb14f9621c91be831704fc1a1818aa7c741fc81f53e1856205929efc7d51f3a42829eed0ad1df14f6e3648f70a7b31a7c7b853d783e64a4a991c3b5264542ae28c90aa90ab036442a47f18fe220da9eac4ed0e654f4e08e85e487a30eac21983d0a7270fcc9c9405d80ba07929e8c58f0b1a40da9e7c2c902b14f3611b9086a25313b47f947dda10a4ed489487dca10b144c8425381896a12942ed9380a10b184c9da90850e1d4f2e996826ea79302f408653c786922a229e2d19b159d4f0e9048106a783223481a852e951314145444dff9bfe0caa9dfc365277b433c0be53bb82f6433c1b253b9810a04c40b153b78aa621c29dac511016605f29d9c2eb06511f3641087cca6bf182c9af538ba36e405247bc0b31a310da615a83688e13102c9c587088c9723dc0c345398a72192c22884eb09da109c25a8730a03710cc80d53b18a1640529d7c4590c614eb626b853ca75714143c74425884a12ea9d4c4010e1d4e9e200817c878b143c1e253a588b61a5a9d1cdd1198e07fc6cb53a1856e0da29cfc1d104594e76326865d17194e6e86c8b98a733163c1cf51d38a1e474a9cbc38b079d4e5679a8278a7270eac4435391a36e450a7b8c4cb1ee14e3e7ea804507cd) (ReplayFast.packedGroup 6 0xbfc1798d1b1a1a11d4a44811507311aae11f82fd005615ec96b82ff043e0bcc6e18d6d1b9e37040a884750b87045435583998c260e622dec035196a092c122823f0b7a170c65b8ca725e633022e1c23f2596372c07a8d168b7b548c6cb454d8622085a01ac035078e0f2c65a824b0a9a16f465381031a2916f607a80fd197d153601a83c7079632d412582451a1632dc07b8dc8806b37dc65a82452a4615346c482ff05fa373c01a8d6c8a9b15346fb8cb50bce06e411f85bd0f4e010c96a81db05fa0bcc2aa87a1255e170c3f08ddb062237a23f0c57b070200d46b78d710d3216740fc88248f4316f46fb854d0f4e0bcc17e92d50fc232ec3d08cc48fc316f46fb854d0f4e0bf496a87e10e86170a3f0c54d0b7a1e9c96a8df705e60a0c3f08dfb1bb60c3c6f447e18b7a37dc17e82f30f422a423d3ccb51bee16f412582fd05fe340c01a8d1a8f4300d46578d6f0d321f922e1cd69006a36a22deccb50496548c68285c31b0a1e841438d950b7a100c07e8d8e8b7b15ec2de83948f4300ac3d345bd8b36198c3f385bc8b87548c2e18cb10e8707ec3a145c3aa4632d41258d188a9b32d412595230a9a00ac3d085c31a0a1e9e07a8cb08b871e8410b859d03ce15ec1258245043a170c65647a183ce15ec12582451b1232dc1098d091b3616742e1d5171e5515366fb8cb5048a548c2e1854d0b3a1e846c48d9b04260bfc6e18cb70fca373a3d0c5c30b3a15346fb9523042e1e841088d9f05fe1f946d447a1aa46170c2ce859b0f4d170e0f38df7196a092c12295230b861e846c48d09195a0bfc6e7940905fa35b23d0c5c31aaa32d412587a10422341c0718d528f43548c2e18d551aa20a146c245c383ce1e8465a95231e56170c42987530fc24a9c10b47e183ce32d412295231b12366c10992a7196d170e0f3857b0b851e9e6c282871b29085e10b8cb3042232c210bc217043a36123d0c57b0f421f843d34d5583ce1d0c65a824b048a548c6568d09043a346607a8d049a13342c06f8d56995b32dc65380e319591d0e2ce83cb005615eca2d883b0c1e4a0201ac0350af635547a587430fce18342a685bd90a616f23f2c57b0056083c3f283950c26183c3528f530b891f963f287e710ee214c352860d0b8932d66d98cb51b6a15ec68483c12a4634646c34d55806a3d9268ccd1905fa00d46b54cb5aa46361c11f87971b6236bc65a82131aaa36626d7cdb12a46361c11f879703ce34241e08daf1b32084410a8dad1b7219c46d985c505fa214c6b5875302a200026d7d5231b0e35561888daf05e636ca68cc2fd05fe35ac6de8f6505fe36f423a8d549a13548c6c38db305fa548c6c38d09196a35ac68c8f351b693466a918d871b660bfc6de857908ea34646aacf4705e636ba68cc0272a46361c6d982ff1b7a15e47a786131b620bcc0a886ab1b5d3426a918d870c0208fc9658db90ae234247838dad1a3219c46d98db703ce084c6cc859d0b7e212c3d1929501be35526dbc23f05fe36f47838d19259636e43cb8db505e60bf46d78d6b0d3200d43a183c701ee36da684d5231b0e08fc9658db90ae2180497b85950b2e36f46da80f52a1e342417982fd2a35535e2ce805529ad54962ce805129ad548e1248dbe8fc31f8441583950c1e1702a87d50f1a21548623a8e00aa3f1a247bc551d8b3a535aa8dcd6b1b5e11d47a38840a5ef00f497b55199b7e091c6cb5517a4fe170aa8ac74f2a271e8c41d550f9bea092c6d9550daa1a34241208d04aa1b09341218d86a19f213c3d64f079e0e09441258dac9e0f36ec1218dcc9a33342c68c82451a1125ae4b6896b1e0e2df419e94e7140e0c74a874f0792da25aca86833d1fc22e0c18e8363219e3c1aa88c0871e11543e4b6896b1db25436a738a068faf0d8c3eb90572059032606485f6aa171e5c2414fdb899e40fa783d01f16ee14542658fdb0bc9124e24984911e0d112e269844b232a220a24ac8950f121bd424a8fd083131e240c45501aa02464aa84c50d024a0cfc43255078cce19c464a5505824a4352a81c519218e1aec895871b00923db2a80c80f02ba406aa7fc1b11e4153f628a84cb0d864c2ca6e8cd086e70b7c0d28372a9f70baca00c1d1061544f62869400a207440c89e535986624d620bcc50d024a05e2a7cc5dd29b553de36b8f6ea9eb06a47cd54f38a421434231901f0dea46d27cfc1250a0e3e7aa78d087207d53be28c84fca9db05eca75c77b1f3a3fe4419872b09161e3aa74ceff288d539e26e9092a9cb058c8b283e324f13bee3718ef70b6e3beaa71c2d306f55386178830a9d5b3ab4749517386a613748b954df810e05a2a6ec5890dc1536e26c83eca7ab1b5c9ea8f20a9b31e8c7988f2b0a962112a6bc1df24fe16fa655c02b195553562c28626a9a70d5c06e873909ee13ec21784b70339473e21f9182a39b050c095900ca00745244a54efba2ca129408e80651fad029e05485f3014d3b6680180ce9dab05140ca4ecf9d9e3622710c24b1c413b3e6d682471a1539060df81c1054d38ae7158efb1d96198c7664e2b9d9e3b543378ed89c47388c8e791cd1ce5388e7158e41048a388aa68c4cf0a3216a2342c685295d533e0b88194a99b002c17846c78c3e1b1aa65c5071f0d50260138573079611d41cb94090b8553262be825324e54de628b9378a98f05747fc83c30e53))))) (q (q (q (ReplayFast.packedGroup 6 0x23dc499834512ba25c40d184d7028a14947f08977265e1b3466188951f3a142c83f81669b7336e46dec145229136e647b893311be3c043c48fdd0dae4bc44bb8ef70d3e215a6dbc34523f5257626e85071b6e237c295814522924cbc4bc86cd12ba23dc4998345070a44ac4bb8fc70d3e248a6dbc8f712660e141a1900f12de36a636189229b4725dc56cd12b12dd248e268892292e7149426a932e92bb14b44ae90f11b4525764a7897308862572489c35506ed23de6d888df1b5225bc286856b00420bc41a4813f11ee25dc19986bd0612061c08e8f8491ef36c446f83491b5225bc2b3855b0e0e1d9c45a81ab260e244c56c8971287e2574488923b0c5e23da56ccdb111be0d246d4896f0ece22d426e90eb24ca2b644bc4db5a1ce1dea6d8c351034a538a6d7c1a5161536a61c2912b099e25dc361930b090625c408e8133233a22d26d2c385023a04948a9896e9b4725bc8c18970923b131448e4d9d8c424cfa6cdc5170a7516f62f185bc9b3313543704d95910236544f1488187560e344404d9588c6143c1f9851f024a46d42f24295852a0dd26c7c5e726390eb61d583ad2359361e28f83f31adb207c6b64d85a06a50ca68cc13321051f863f08385225533067ce8ace98874eac2458cc291131b8c444868e96170ccc58547e1899e1f82585c6bd26364c0483b837d293e1b8c8ed82e519822c1e86090a2908f06dc2cf884696070d44545c52b01aa47bc8f582d3151613d40b884a70972017c2af85af047a0aa2545c0d523de0b4c15182ab02e22a2a57ec1fd1cb92b9e0a29510947b113451e8a41834e3f8251ecae7036228f4573844d148206b426a86bd217a46ca520ca3d1f4e056251ec44d0a2e2904a3c8a3c94832b9c0d689b10362056418e813d089a0f045208a4b0df628fca818cff148529060ac85171482291c57bc4d521a129061a28ad308a628fc92d8a4095cf3f8422649df86b20cf46fe492183d63a2a2a1d13d2a0a15fc9db444d95ce11344ef85431606033c490883095e71b0c24149219ff22482573c44d13be2bf4261850d024a150c58180cf1022441441988f50d3e171c621950515ce0e345794921899e1b0c85e892094933c5c0bb49238266120a490d0df161511364908a490a862c0c283916108992486490946302b1113626e854316061e3c29a84c515ce02245798443086a2c1c2268af69243248c49094e71492150c68c8b029aeb42b429a4d19867e20548a1900f16163ca457e87d310622a3ca1e831b098a1b0c47a86d71ede2b9a2a1c5431a3205640d68d748fdf13543f74d198362150e26a8af3287e2b7c1e08fd90a862bf4229838d1a3220947004d7593be0c746f581a7211e29226b9c6c31ee135c621b860b0dde509431c8d6fa98e22126b6c7f9082135ae8eb91e09ad3051406a81949aaf478418e9441111d355631c86d10e59206640c874720592b7e4858ade9aa7475c3874ae589de47ba56fcfe1287e2b9c572862d1fa62b7a6a8c1a7287d11de34f84769a3716dc7f24d1993be2c1c57e8ae720b62bda2c9c4d520ce115c2eb8fff0a2a1b8c25a8592904b209488c81629a2f114c3d04d15837e06f4113459387ca536c2c9918c80eb13041c68433075601d2689c6e3026a426a687c1af06a64f52686d0691f06061a11dc23b054d342e6d282051b09342636c85c90dd1341e36c86d51a0b1a5c56a86949a07409c0ab4cc585aa5192660d23f05e20c3400592dc997f4bd41834cbb85d232e60d2837a996f146426786bb151932d60d5907699670b549814cb1863a40ba657d0271fd5053600b8021029a4cba656c6d709b250d43744ca79cc2080472a4a91823a20e243cc6d7292a45d439948518dae52bc93c482f8dae45ca412c04907411f960d6943e889b175c22647e1a2561aec28c8cd521391f460cd8199097213ec8f247c5803a00840b9918a8f4f01ac0928fd68f4306b4a4647678a1a50ea356c45d09311aae1af900123051a9682c902c8d03161433e86288beb013c1e5807123ea17122a6c5ed0d0218aa27ec0451ed511ce27e86fb0be9085e2c49136806b548c6cb8035196a092c12286ad042e371c689823f05fe4bcc37142178d5a32d41229523047e1e5c17e82ff05e6085c6e18dcf1ada37042bc869908e637242a68dcb042a1a922a6c57903ce19bc2a68cb704261a961888d9a8a9b1a641e681510b8a2134428882f0f8a1a9419187071eed11ce025823f0f2e079c79a914f24de0f042388cb70d520544000875310f1085e11f82f30f2e092c108821708e603f46878d0d0622341a239cde31bae0c446d14217847e1e5c108821f05e6085c6ec8de50622369210bc23f0f2e08442cb92f705e6079c17f82fd04960914337854d042e35a46d48d9d1b3e0f342e28151004e045442688510ece1f141878129064611cc9df454d83ce1aac65d854d19711aae355945c8d5b00d465a82450c0208fca878def1b8a377c2cb879725ee079c10f8211197a37cc6d0805101fa37c41e6945d10a61d4c1888dd505f235cc039c151004e01ca2e1c59d0b851aaea89884a8b87170493f8f2a8b7b19942cf841b018a19043e8876287331c1c3564035aa46365c2de80351bee0e6417e82ff1c1237940158d7502a2170c1798dd88b8711d42bd85c2873316f40158df70af632d4125824505fa1aac6878d0302a2) (ReplayFast.packedGroup 6 0x11ce1f9851f22721e243c68077100e261480c89508327251c28f83f311561bcc0c9878922720a944a5833b0dae1ccc39b918709da18cc49f88df28f2365449b41938de601dc46f89368233044c08c41678dae053208cc00f0042007400b88b102323f6409b91e324c504660d8892e8227044c08c847302ce064c45a851f027e192c3e283f3120e3c048bd889f0f11241e7c9851106363e1c4838969823a25960d6915c8f8b25a409f85250a2e1f148bd86fb12d9227e29285170f8a1bb437d807712e1192e26a8525029a1b5c40a88ca8227046426a852508e6059c0c98113029a1b5c7dc88ca822704642398167116a044c09f86f3067e227c4b281870c961e244b9c2b51f3a41d47ee832b124f1bcc2898acf0bca1c3c0168093121302d43ab92ac913f198449341138de6147c1f9811300ee124e3c48f008227143c379837f0926227c84281ad12162ff4089895089270e148a9811d1f0d046623981670232064c45a88bd12e6124c4d18909132e3c94480897786363e4a249c6f507e6147c4bb895d0a1e124a4bbc6f507e6147c284849292e704644b149098ad60cfc010813f228620547c982f10c961e244d1831b056a3e747ee92f11202246c4cf81d10bca215c08e94b490b71b5c89444738232064c45a833d08e6216c0cf8dbd1212268c37a852b09ba051499786cd0a3e258c1f98d1912fa01dca5c47758eea2252484cdbd03463f84452851f1212249c1f985111aa20e144d28fe31fea1a7c44a930b00ee2612493c7e512c924266a889a8914b1bd437989ac90b722f46a888c488e704640c988b50a3e11cc45e88df1172118c28681a71fc222c446483f30de635aa239c661023222d42b385611b7a197c23989a321be22743ed836712021db60cf8ae688e7068c7f081451b7a11cc4d686f30a26403408e85e51c223e743c287d5111e0d94333870e88e7068c31c8e1082cf04640c9835b116a0e242358021003a158447388a30a4a0cf43f288eb02ce145c0b987c508e61bec3b688f282cf22d408c819302ce228a3b6c3590c723b8a0b3c017003a003c010932711ce1f94475816711c6142c23186f30eda478446e476d8a3e221440f83f311b9059e1c2813322a5046645a8167114a04641c2876d11de44ac4718ef910623fe442d88eb114e4bc447948a78682355242dd0b70f9f437c479476d916a059c4528119070a1db442d86d7229204e47e88f2910623be42838dc10a6a44ac86b89768edb0cfc45a8167114a04643e790ed087a253c280876c90b70cfc2968385135a44ac4b94119823204fc42d4119914e046487888f2914f452409c86d70a0a216c08c88331fba405434f8ef68233141408c85351b4a236a42dc5050de60cfc7e8864b0f123ca483a8fdd106240f4194832b0e1e405477c85350d32179c1228579086a1aa442d8616914b059c0c988b51146229428290ad0232249c29a48a58326059c451833f070a23246d1912b117204fc8df4167832622d40b38dbd114a379c46448a58a0a1bcc6de856b00420cf4178890924b24eac18d8831106620f445287c91f3a3f743ed832b159e05ec38683650486047434f9401114d249e4578431087a46f44624909890e1bcc45888fd886a5114418943282cf064c1c288fd0a0a059c46583411f6e1a7c86f91fb112a12f425f8f9d1b8622e20b3c5050de615ac01082f102ce20c4419883d1ff23e747ee87db0e1e1c3486f869f067a1414567817b151e0d94128811d0636249c18581d11211370e83f848282cf141437983851df2059c3bd87851ff2223c38690df0d3e248c4c8416789ba14140bd811d028a067c0b348fd832623f44d688c921be226c81a85071b8322d408c89570a6a369621892fa91fb064c1c2912b11fa232c45c86f5068212fc280919f1b4722d421e894f118923f645a83852256368c4b885070dea437c7f3889b063640d447e853522c625da6d1c501028a3be44198f9d02f604740cf900c8edb0e144c2912b1349125622b91bc8327064c3b6449386821254249881c95b3116c8de4979a026382a4bbc43d130925ce4d1900f13211db63b68cb120ca25c61c28991225626b24aec38512e11db665886f30eda52cca5389a28edb237c874899083270d6c0c9895d12de23bc3b68833019e239c46f88f711c51db61c28f9d1fba407c2f288570eda238a4b7c529029e0e1400780210df644ac3e288e3026e145c09281b31aed25761c2833f12ba25bca8490b112e3267c895897c92df1b5c294814f09aa05324aed0210f123f74a56833f151240843c48fdd1f3a0e1480f85e510ae25f43b6c11d0d3e1db20c9ccb1032523dea55871283273dfc36b88f712e60c7419e8a8f0fa61f543e48f9d1fba064c4c486f30a2652f4567885706561c3c1778093049624ce2f38579122b1aa448a88708327414c0c98fe091ef3dfc4be930f11ee25744c448f7a94e25f246fc3850d864c2a45ac38511ee24cc46f88b512de369418e8a8f0faa3e742f2901f1b4525be46f88b511ee24cc4b884c712de25e456c8db712ed2b6646f88b512e2033c4198f9d15b136e6092902c95b3237c45a8385203e2b62579c4cf15e525be4b888df116a23dc499896f294e25da4b7c8df116a131c47b893312bb414c19d831d24b1237e4ae88df1b7220544bc495d92ba25c40d18dc11fb225ba6e0cdb912f2)) (q (ReplayFast.packedGroup 6 0x16967e2870e82cf067c0a281668aa7067c297c14520f512ce28985e50f0a223c80a416786ae47a20a6c19f23d1044e379851f07e635aa010c2431a39005e7428e99048a3b6a007c167002e22d425983f5001e232c4d18021144e20cc7ce817b070a04740928af31321008621c843d12b62b644d4400f9efe22d400b81670226003c01081370a5e154c45c85b90dae14a40a688a309b204fc1a493e5115d154e00b8167022622d40078021026e14bc2a981250b4a16e61aa81a501aa1f422d2c6d70a52053491b84d91e522544418921c8aa7005c0b38113001e008409b852f002e059c08986d70a520fd41a9873309f647bc0a684d902f63e74419894d144d14be45e897d024a14bc6bd830f06a635fa297c0210ad60bc46bc41138966044c4a58167022622ac00b893b116a14bc49584d9019e20cc7ce8fdd0aa6251c829833b21620d5c4b74553870a179442b811d024a1a7c24189368a5f0e1421c8553144e44ac2678833128e3e7429744b382ce005c08988b5070a1bd4259893b1156131c368834b07ea47fc8fd893f128e253c89585528ac320c49a945539f3e24da259c4b321e6154c00b8db111cd154e8be84b28a5f1b0c9e9848289671c9c0b380170ace158445e84b30cbe146c87788a28a37069466244b382ce0b4c2b3801d0966228c0d2835101aa0aa49ac823c89670d2c0b38017117a04fc7dc83851192368c89591bf117112561a9933888e71b5c8ec4423a83e437a1bfc1a1198905ce8af818682cf22d4089801702ce06aca7188b50226005c0b381ab070a05cc1bf93071b522c2c48b899113124bbc051869f24ca238a1bfc1730676108c00b88b50226059c1bf81ab09ba1254239808919923c748a38163027223ac08e8d0c892b22d400b83f508460cec36886f5098a1252239c3851b5225420b9c423097e0cec00b88b50226059c1fa84730dea1b440b9808923220d4429741738e4e11c40d584dd08d6008400e914702d605cc2598b0b0a361c12297c8db092b10e444844738676108c00b88b50226059c1fa837f03561374239914702d6058c09c811d092a343447944958356058c08e84dd228e12fc977869f060211ec1be880f05d23ca48a188ea88e722d4089801702ce0dfc24a84230ac2156c04380890bbe11cc99e895a88e712542db8472892b06ac98289a905d249e4371837d091b0c048b244738872019448e8efd106a460a211c017116a044c0b383f506fe06ac4cb8cc905d2254c1be837b06762c2c4cf86f308e61b0c180897d201a45940b18463098204e493c80650b6e108c99e89a288471b442114473802e22d4089816703560dfc4cb82e906f62c2c4cf86f3067633244a983f509ba0e1497786e31f2e1b9449189a30b6e05ac366897d00ca118c2608423027e0d4447344238756147c89187650fee226c41184170e5d0fd628385130a1a25721bfc37f0a0e0fd21bfc37f002e12544d143f58c9620c4a1488b486ff192c4428831002e22d408981670f8a141c86f8899100e10f48c186390a6214bc92e848d09120fcc1fa84230cc2053c1bf90ef0aa61694044944908e629b22d2c38512a244ac4ab4553a1be225483a834b0dea06ec44b905d11321b4442b940d297a1c3c19582ef0c0e1aa443886eb1e62154c3e38845289a16942dc83228f8b06ac585899f23c2258a325c0171ff2192c24a90df1345125645a8113002e059c33087c525f610c424a464ba1ce192a3e2c1ab0ac2156c98285df05ca4c0a325c0170cc222d40898167035611cc325876b85a64c0a36ec28b0e65192e21e896d135a2294a2291e1090e3c5224ac55b0ace198445a8113002e059c239862703564c1c4888eef08be022478e94e51f2e0c0476d44738356159c2ad93010c564c6a0b3c3851276059c4a3912b126e1404239892b199224bc49f83f31d7a4bc44a54473870a059c4a3912b08e63ca47fc84952286236224ac14521be400a239c93b08724a1c49b419789f61c6a0b3c92f1276059c379893b090e1314a22892b110a33248f0893e82cf10d428286f302ce23640a290030696467a0b3d16126a5005e08988b50a3e005c0b381ad0fca3eec497893f128e0fcc30586f3032e3f6449b41978a1e118c6a94167802e1dac2778167032e2374687881512d9065e00b876b09de059c91988b50a3e0fcc0cb8d0f114a01dc3c4889522861f3a0cbc6dd11c61b7468788151321059e1a88196802f044c45a816708e6237c00b88e3023306a45728f20802f22d40b3811308e606c408c850908c622d40b3811308e6192c1f984d50a3e003c010801d002e3e6c8718495264e049437988231026464c22c88da892b22d4089816708e60464325800f11be008409b84d51f3644bc452850908c60fcc28f85670ab6049427488230f0a204c8c984950c4e049428484c32a0a05fc2048d82892b12542f289568c970fcc46f84d50a3e22e4451912f29ea2294465807706961b44a5c447391b224bc46f8937115600840078137024a159c2ad81a71aa23f84313893f128e10dc305905b1b0211644954167822622d41c2811902ce44ac28b8ad3032622ac49b947908ba24ac82d893e832706c47f041678326237c0c181b1287e242c0b3864b114a11cc464464b8de611cc45c88c5115e232c292c639110111ce239864a82cf135429281668c9726444d4905b12b5) (ReplayFast.packedGroup 6 0x6f4255849f18521ec434f8ad1108e309a568c22f08d22b443398671184630941308c2107ba3cca568c46915a11d5e6308757062230b2568c73d26f630823abc09304864a6c3d78633064a1d5c0ec81d715a216b46bf8c7495a306f4049822f037202b427a84f108d611a423792d904d24b8c5f38c6318ca00b408a83810e8a01346d180228eaf2ecc049824325361ebc3d685e911ea1e5c105820915a24b2c5dc82ff0eae2f12568c09303722fb46358c87005a045417f8ad1192d2ece0f382151a6a0bfc635866b24d92ebe9bd8c6495a31a641c0857f0e8a210c2cc885892130a7462e45518aa208d243ac4f309561cc2423cad10dcd21060df84f509e211ac23785af053e079405591448fbf00bc0fe81c68f63307461582ff17fd1d5e34f84ab093e1b921ccc46908ea276457681510812316a190c469178235545d6426184c2162c6188469055e090c19083990eae2f0420487b103b62bb4023847517591ec65e08409015a09d4a5882f3175a1ec45da4757815a30c412182af08d212b424f875704ea52c417981690fbe08244208bef08ea05444e54841848600c4049840912111f7e62d8be5187610243d8c4751b011d5e23481db11ea011c1048be51aaa316a1ccc3211862090c01880930732316c2048d8f0eae02d21cccc3104c20c840e88399048611a4256849f0f62047423a815102d227623d8cc310b1608540e8839903ce15fc0188381037a11b423587b10b4e15bc2f087df17be0bf460e47df8486024c028931d24d61eb43a8831d00d90e661218469178210245768475175a0bf45dc43219862090c130857f0702024c0de8469095a127c568832103ce08540e883990f62047423a816913b205445d7831d08f91ec610a81e71862090c04987b105fa2fc45d68cd717bd1ec610a81e71862090c0498c6f0bd24a6c3d887df175a2ecc17c88470d322ed23efc2430126335c60e4399976e317466b8c1a864306f45688c31048609841908399189e09840de8ad118620c8412183990fbe2ee447a8031012631bc619929b19ae10143d68c1d18d21d442d688591ad60f0403847df84122ee21ccc2fd04d22f945d6820911e90c8612180310702024c23484ad093e047423a816907320bcc13489d911ea1f7c104832108fa2eba3efc1b9176e30ec62e8067022a529494d4399823a127c256816908d2313c5dc8d290412272a130c57f1862024c0de92cb044208fc130884115a2324423a87df080a31bc634929b07c61a1c6b587ad26c621d41cc47df81263d3c3ef8f31253631ba648c84104c215fc1c08c91080a4b2c11f82211862024c0dc8d830bd24a6c3d68be718d20be41f18c3d1ad61a642cc88429b470a6c0554d83837a2b446374c9190824b2c1308221006230c40498c33837a2b4411f857f0702162c0dc846d08d62f9c63782f90bd230f411a86990f5a1f8c42183950b320f046ce85de90830984965823f186221046278be705f230f49588311183921066368475012621043ef8be19e624ab2130c221259611a413082fd05e609a419892b117c230ec6238be3183230cc204847503e22ad25f0d2b117c211d45f2831117bd2f861108c3108d2324455a8b1d1b022f845f782b70e79324620284091922316c1f18d831b2b0c446134d838442162c0de846d08d616b42b785df0c8a4b626c0c57f1e8e3d3a6bfc49f1af712ac9674d798ea63b926b8c57703de16742e04d6b8b0a1a1c2ef4ad18b4e2b426aac47508122bb2573c3cb15cd2b46236846b0b0a2b4269ac4ab093e1b9a699cbe902a22eea694cbe702a22ee268fc59f252e33ae9f4864099cb3a5c69a824b1ce53386670824d04a2090c7134ce199c234a41208d3299c309141278d1e99b709341288c10811b136c0468fde99af17a49498f39046916f602a80910b79332608d81368a6f50ac29b4cc7aa1a3b3a655c39f0a665372653c34710c12bce0d2922295cf00aca2d4479806e11e2572c0252545208e25f88228a13144ca1240758a1201d256cc4c32a0926962bd949092df0934a2a496d848a4a724b1c25b1eb11a062f6868092bb0194655495b898644f24abc50728d9254e984800e84c7098c979495184d648e231ed2f9001d18ee31d863c900b1484402494f8a3e4dfa4a6c50f283524ae28491b0924713149f549218116485248bd1b9228524466f58dd1041224449588cc6922337446f581f11b5505ce2838172920f04fc68648eb85fe542a23cc58308f206d246fc04525ca48447b648dd91ba237c71681f51c99237e0f781e91d4523767358e590402386a46dc8db11ba3c34105820919b5237646d8cd71caa083473048db91b623740f981f519d5237646d8ce103f63a2a46dc1f103f207dc6724205840a236c71481f103f238ba102c8dd194e07f41028e5a91bb385c70a820b1c39236e0f481ef1241232e2ab8009047923262be9274918b353c77782531c9d22d606a82aa91631974a6948af810e4542452d1e1124d227e1ab865d01ba440a44cc4dd0342451a440c11d2451211681b830308fd208e0929104829b05140a6480f87e6147c03b4807836250fa3e8c1b1121505b61a786d102da42a23e7c35727a91f1e2878d708f8b14d441890cb12951586262901b02ba1582382c5bb21991bae18e886c8d4b131c352464b88ba52322dcd1e10226223424390352441))) (q (q (ReplayFast.packedGroup 6 0xc3c1cc432785f609a402d81c9009a30c419388f504b60e662348c6d18de31aca83859b0ae216fc426882d016a2eba193c4a9095608fc192879717ce31bc6358591064e3194016866b03b616d401e8291177217d45ea432584a231b2187d213064d0bee24f8d7b04d3016c0e4804d186212b424f830f08c231d412b82f305fe4b2c0b4839904a223d410a826917e22fac17d86670bc60c94235426984d2310462a8311184109a6234840915da275c23a826902a22f121ccc49f095a05a4230846917de2f046458c47193a316c23a8151139608546ca432590be1ef2187c58b009a30c4193825b061e172c190c1db0012137a187c04d249a30c202dc05b03d207c4602805b03ea07cc0f8804d18622edc62782572596316202dc05b185902d633385e30812185a02dc1e703920134618830f0642016c19282910b5a0bdc66d80b503fa07fc9588bc317562f0404880330cce1e4c3ca875d0f6a21640618f93057d02d62d682f719b60a442348c13179a02d442e87bb1822199c2f182bf08da302c1d2833d051e0e62236c55108d715ec30b42f7838211b423582f6816b024401681c108da11ac3ad87e70a92302c2a88f4f016a305466d858d0be615ba2a8c4050812303460886870be609747bc45498ec2024423483a50b122ec402780c50836523c606432586420c940fe820118b10c96607820b1809016e190805b0b5a301c1008c6a80b70c840f381e500b60c946034399981207fc5dd432583fe2ee2190c1e7064a4abc0268c31064a0c9c0f3854907322ee45e08bc504ae09443cb832117790e662a4804d18620c94193830f03ce12b424f8209189e095c3cb8c5f02d2316c62a82510731152617f8bb90412313a230c46926f50c9e0e0846d08d617cc2c8856e864b16b41928209041a3162192c5ad064a2efc1058bb6864b15540f3804d18620704235846f007a016c96081da861f0134618830f0392079c1928bad04122f92192c1c109ea13cc235846f095612b401e805b00460a44147823729061ce40ce8be90f2e16445f782fb04a228fc1a68af4861f0704236846b08d200bc5ee824d040207fc5f68bad052216b41d28bcb17d602442c181cf0f361d6c05a82fb05ef17cc857426183ea4a2a0e4cc61009a30c414b804d186207241308311062a318c1798c3e84c30a4c61641c988de4ca4236846f29c2013461882610532097411f85f903820abc17b81c9064a08141878bcd17fe3044607867124d10c3e61881c10bf2072414c87df0f261e8c193830f18324a2c622430f86220c3c14b8c1e864f2f441888bce864b01341498c3085f72fbc2048bea84c3013461885f903820984a07830b05260724157817519b611b423587190b1a4b7c8254261809a30c42fc81c1055e0c3414981c902ea093460341c988da11ac8b84175844e081447a404d809a31d41798175182e318412187df0f263cc46c78c9e805f00bc0168bdc82eb013463a82f7038605d4255849f108d071616187b7109e16fa026c04d189905d60268243012605d40e281c905e6312460c8c3b0bd2167c0f88cd71eba2ed45e880e717e907260268c3d038a05d417d8243012608bc2348c1d18de31c462781f10392335c6358bb904c20e94632426998be11d462a41c582ea0134a0782430126312460c8c03253607a49694175809a090c049817517ce2f8c5f88be505e64a6c1928bdc82eb01340e28243012605d4134846105ee328462f832718291186121809318de313c6038327a5360c967b487de84d30bec1798c7082eb01340e2822f08d209a40ba82f318d609845d7417584d200b41218093064a4a6c3d685fd064e05d4602432784861f7c60b4325837e090c049846d08d631746098c950fbe16b43c98f31046a17842f3856f0b0a326a134c69f0956127c87e41c98ae631bc627929b219e07220e2c243012608bc6248c3d25361eb42fe884f18761f7c60182ff189609a4622859b0ae60712134c2ff189606fc2d682150b16098496c8c4104d21e5a0e4c59b038b082c7aa41758b02073a026c04d0aa20714175824301262f9418587df0f263cc494d8bf106222f7c0df85af0eae4ab45f7404d8aa200bc1218093037204543a7817525361eb43d785fd038e073c0f3820103d215243a2804d18364aec62c41758e9e15444208c5d064a05d464182a117b505d60ba81e9183505d619382430126118493d81c90f261e545d48f310f6a08d415c85eb02ea1ec2420c74f064a314c3a789088f635104274474f8aa2071419282eb0486024c236846b0956127c0fe87df060a0c2c3c987951e621ed494d874f037e4ab411a85e10f620a7464d858d0ade16b437447b1837e320463f85af0eaf11b42358ad48e9f024c121929b255a0c446148c270b1a1c64121928d0579154663085510e9e0c445ff474f8aa22f740168c6105d60c2c1928c090486024c234829d18264a6c3d687af0ea21da43ad874f176208240a88001016a52141e0838d0a66302a3a7c02d0486024c94d87af0eb62fcc0df8325181208bc05684f509e211ac237805b053602ac011803f016a302c20281011819154663087570f620c945688ca30486024c11781b9015a2104026805b053a2fa45dd8d33005a04541048ae50e9e3cc42a8873a95a31d5c3d8832515a20a7c14d8c8095a30c945ec829d17ad1ec663087570622) (ReplayFast.packedGroup 6 0x76a02ec5ad00b91eae05282e917fe472c3838a3d06b60df41ba81a508fa0cec468851917be07f447a87c101ce4ac41ad85730cc20b0c3d98f311ace3a143d5896d29b239c433e8e6e83fb300c0fe92b115fa3a3c0f48e6295fb07ac57e4c039c6e38cc10481f119a64ac470f4bff814a0ba41ad837d247603cc5f8847d0a322f7c3e088f50ca307f471b8e330412334a0fec65119da07f46734651840619423e0d1a70b9608940df87c124192fd606287610f7519062a3864097e739f41208e9297e33a149c38e9897df0e1c1c48427001d2fb607d837c97d70ba454a4be9870e0e24007845522652ee61a4834b14fd128634a81010455127e2519016814b4c6c5dc84df014a007400480111eea186430f81c105d241547ff849f0d0e1764047810a893f1ba4371849f09421c5438b80a697730cd4311871d03820ba41ba829704721a4c3478455001e2ee25f3d14313852f9634985a70d2d2f8e07d94070b4e1a4a5efc5190dfa1ad438f4bdd9ca6090472b4bc5870e2f140074bdb8c9e003c96f4bd9801a007c09b933697af04ec657817897ab1bd440f4bd1887e05ca5e7c6bd23852f361218d46848b33941228bcd0486350a5e6ce81048b09441228d2e977b00645de4bcb88d253ba5e2c45508512f0e78c9228978311041c6840e977f00d45e08bbf1b992f0601a8dba977f09046c948cb99c2232a38cc35100b1121628c84848d733fdc38c86b89197232c5df82531c412efe69082491a592ef600580ba977716c42d58204977317247d14bb79bfe450a35cc6af0d721764a254bb5976a342c6cf4bb5976a37940f58d90976b07bc0fc8d8a976704ec2638172976304749a64bad835601fc0b14baba44a437a467cfb3023a3f242f240598342051402c907c822b045451988cd975a28e45d589af119e233443e8a35145a2ebe28291e1088645b25d6c5050a3a1bcc368834b1986108c8fd94eb112a121c567881d07fa28b25d5c505098e04f45d5918914712eae26386d71efa28c409293ff0e261dfc7ce869f20ae204c41986e502ae435429884d9079228aa55cc2eb10bf41d4a5e476f8802249a235c33109290456383811508d61dbc42f89019f722b2242fc3490de6144c09f8523228634347dc87890f2204747ce8acf10be2b0c23191bf09d20ff455d485f9b521b0c3718f97249e45423b7d2ef0d3e245a235c34910be11ac47a876f06921bcc289813f228634343c4811d1f3a41d47ee8acf297a0bac54483311efe0c244e5869f237e1c4420389c890bf0d2409f885f228634347dc8789023a274c83a8767297a2b0c17584cf0d860c24185833111d5217e4e6917d159111ae1a4846b0edf27343b38f7f158111ae8a187891f3a3f749da942f267a2ae208acbad067208fc08a88ff12022a7c7808791113a3fd456486d702522b1443e89cd1fe654242768ac108d6133c3618fff19a104a637983491e021e2483a832b1fba3e7445241159f7204fc1a48d0d023a045447d88f9154a1b5c0948aa110fa271c7f9876709da2eaa094d1430f123f748f08a98822b04fc1a48d0d22861e2483a94bd022a3e74567802d0de60cac79488311fba144ca53903d2866403c80a870f080e04a42bc85e70c2f185c42f876e975b2eb454f8ba986923c043c49075297a0bac7ee85131f0e04745d44bad8a2604fc3798349228634343c4811d20ea3f7419482eb17512eae54e84cf1f812ea69c2901495c7136c7f64ad583560b94a334ad1884e10a431980bd222e1cba484d0a10e1d21068088840919733847188e75048e34da43fcff9206a310a42ed3bd06bd21666648306909b213442c8e250496349242cc253049234c2426cd4b1c92091c74348479a4e3dea420c4d90dae3eba415c8630dc51f9e985887f1ee11f7e26e84808f9b198c95547bd8af600c41ca47b18aee081c667479d8aaa4b123cac1fb0b651d6e04981ed048e335a2d9c0250b651d5e2c5821f0bbd1d3e26c83e68e8b003c902865e8d7f09144b68ae3057905de283946b02ed17d606f8cf68bc31b2c81f458788a644422c0c7010e063ef4905417584e605d22b9cdd106da3a622a8c03721a515262218f1523c114fe1a48dfc895b50bc452425d84ba3362254c60b167109a613491f288db1e24848446b899e118435f86e088c316242c39036873f131c18e833d24b10e660d1853e86c30a047424327836637da192c6d709aa072c2c386e885f717948e094bc84bb097473342f781263d0a134c5130dda13b47ce8fdd02f60d84386425d840e38620e6c35b147a1c1c0d690608393021c167822c816b1bd41a083631fd23adc3ec405b8742232c1cf404d8de61f34195402f98ea016c134802f05f60c940e4804d18620e6405a8ca3064e09742f981c70f2a1ed42308ca509be02945ed8581039a0af4616866b03c60bdc64c44618e32412a193cca3038e1e744158461064e3262230c5cb05ed02d60e4805b04d200bc17d8325038e1e543da879d10be327c05a950705790e6602d8269005e0bec19281c70f3a20ac42f81c9009a30c447a825d073202d62348ca3193e15f433385e3016a185c64684070b12523c64943999932328c193c5771ead0c961348c16861f0f7c88c42fb84d2093460b42698392013461884a9095609a417d832707320c3c1924399864e0bec134805b0392013461884a90956)) (q (ReplayFast.packedGroup 6 0x141c8c289ba93ff08bc4af49138662069448949618a0e1e3c4188f291ff2450c8fe420583fa0812046cb870bba02323ecd16b0fb110be217800e92bf3e747ee817d0e1e02b49a848999a0e1b8a3bacd85111913fe1989342873312e425385d90dcd0b6636b94950e661964329870105b1088e0d2936681470c741a2903080b30e640d48b7109fe299c02c81a1151227fa02ccaa913fe13fc53380a316ee25844af8fb300b2047419d822316ea1dd48ab422389fe299c4b0895f155227fc7d9889900761f7c8708a9506661af498d86d50db2161411194e903b64902554c1a916e22a2605190f316ed13fe0d48b71155a028e0518a67151227fc977869f03522dc427f8b750a0a4e2c8a14a898146299c5558b1d03522dc427f8b750a0a25844af8a8924060cec41986471fba2dcca068be315d913fe0518a6715564c4c58e439987322c7216cd01d1055028e0d48b7107322c7405189ff098e40ac5ba86f30a0a0d5436b873312c2257c3238cad16e62d1c2228ef50a6e2ad430682d915d90e660d48bc516e106a60d48bdd163906a627f8a67225e2ddc0d490628347068c1cc84ef1ad113fe5548b1d09fe27fc5e68b751a1e2fca27fc4ff156a2aa458e81b112162d1c03584c9027650fc8718b730862114c2dd8b6717fa448c86687eb0fea3ca43a382a5062e056a27fcaa9163a0b940d8837b06762aa458e81b102762f345ba94ff287e13fc5b981870f123f74983940d15d92fce7dc8b7697c70cc424a881516ed2f365208a671552064c58e4bc58a5a2f14533896112be2f8c5bb90f317992f8e5e28a671bce2dd45b88bc514ce25844af94e7294e27fa5eecbe316ee2fcc5ee8b7497e72f145208a6697c72f1453381a717c63eb45ba4be3978a299c0d38bdd0f9e2dda5eecbc514ce25844af94b3179b539c4ff4bc595522dc45558aada1de2dda555caad13fe2aac9788b74955b2aac5ba8aa916e23f348584aab95562dcc5548b710686463a555caab13fe257c4b0887c95572aa45b884c720423ca441893ab216e2dd2554caa916e620545bb885b89aa216c8684aa9902a2ddc7808f290fa60d0c36b84d512c2257c1b38ab503961ba419286b30b9e411ca548862954f1bcc8424a8b84f209bc9e89364921b06c47ec45a58a1e182c37785a51fe1138e89884e322691c2631c86ef0a1e182c1f994c70ff2221438447c1899201ac38246b79a8e3b6c1258e848b973e8c54644a181e609ca01bc03705d206ac54a4455a57e0a8a052c1fd11e900de1748037066a02948e481bd0c4609d438e845501f62f8c07086930f5619147d14455a60200de19982e90b96115401b80430d8e076c1be80fb01e60ba434a8207a5b6243201bc2e9006e081c2e5845509421f0454586950d6e2fcc41f4a8b85d203ec6c447c185d211545f682e9040e00dc2e5845509421f045458ccb014a388c30f8601248a02b434a8bcd178a06c491d801b0c9e4b7c5ef92e507d22a9c5568aa925fa2aaa5e2c2e91b112a2e17486b781e63622103c2e9014a172c22a84a10f824914711861f006e081c1ad86610d6e33341068bc51c322a2c07d8d8c95171d241748695053a237c8298a8b1c720fa45ff4bc5841a3d4441d46b785d249141ad866101e603dc06f83790d2a356414e8e19247a1662103c3c1226e38ec1e383cb1c7a03dc6664037814a0ba42e5845509421f04711861f248a081c1208037078244dc73d83c7079639f407b8cde806f172c22a84a10f82081c12082e9014a49147118661006e116c34a86b717ba1d2414e837901e6237c1f446b7840215dc6b8884b0f464a2c6ae80df19be00a45e240378b960ba4052845509421f049228207040209042bb8e230c3e198489b8e7b006e1adc34a8c0317ba2f146b88cdf1096037c3d1928b1ab9300e14e9053151639e45ffcab3069e28aa35bc0fb1b65081e174845517da0ba405285cb08aa12843e086b719c600a492282070aee388c30f86610d2a2f345e28bdd17e716bc0f28011800e004405d4bcd87820f341e591371d412f16028859d23ed1ade05282e9248a081c711861f0cc203cc07b80df06f21a5414e8bdd1b5a15dc6af8bf30b860f041e391371d21081e17481ef040e1adc5ee47c185d223d43e08bc51d4e07bc1038e5d0d6f1adc6734bc585d208040ff81e919fa1adc73647c185d23944719820d03ea334c70f86b781e603dc1bc829d0d2916667a8928a8943172c174837d0b320dd222ac5cb014a0ba422a91cb09421aec3714599844e08b414e92a489430d6c23e837c88ab1f042ca8599037a172c05282e906b6243436486b706fa11f4122861908aa2f6c250445588aa4db23e0c5cb0dc511561c38389001e11548e347ab87122f122ccc6c703b6011c01e80070f2e0ba42e580a506b619843d581e50b321f045e682e91d312f365ff82431cfe337c5e68e7a97ff32a469e8d41179b0f2c2ba820d0b823d7c16047c186b60df4855847c8f570ba42e586c703b600f43cb87ab11b623d23d5c2e9014a234469c8e9119c6395c74a85ff87961e522e5c2e90f560df48d380a50f824b5c02180e12476172c10a80bb014217fc38e867d054d17fe0de8f951f461adc30c8bdb0bfd1f0617487c1014a2bf674c88d1979a3a123e0c2e90f560df40d2835b0e0e28f423e8375067623440de91a71ffa42ac09a8f950b96) (q (ReplayFast.packedGroup 6 0x286c4128de71439209628686d71162282c231811314010aae36b86c10d663ef439c82ab03c6411a3ebc60b0f830494261850d205a1dcc7ce8fdd12111bae21d87c0809b013437584930fae32c44db47d7a0a60cec3b3900f14011bae0268cb1136e2814501863ba8860ad4094418b827a1baa026c35b009a32c40c589bf092606cc4de8df70886429405983371361062e0c584938d7a072a0c5d05322b60d6c0d9833b0516374480793ef1435062618e87d6809b18ec2868463009a32c44e089bf137a044c2c389b8809b410ca8485230a1a118c412841507e6003c0268a1d118e3c043c4881d03960c9437686b31f7a4402026c3f3276a1434231817b02fa02bc026840710bd01360938121009a192c249404d87e6148c2868463118622fc19f86f3009a217c40785e7046a062c0c44825aa121434231882702fa209420383fd10bf1bcc9ab88850e1d2096a848825104f28742c38a0e904b4ed4a84850d02f63c047c983430f120c6c83a8fdd0c96273c4ee874d83a218da2c3c65d0b0e13dc880464b9fba1fec305933308ea0f1231dc4bf287a20cc7ce88311e52407c78089c1175e26fa31bd4bd296e179231ac1d1035a259404392e1277204ac247d32d2785119e08e94de86d3144c379833d06d22a3c3e987d50f923e747ee94bd06562b3c42b870f05de179c04986071229107ea59839f17310da6289940d21160da2208c7c100d60e463a687f4871f110c21f8b5a84db2d9c25240bf84da02fa1aac1311759064e42f8894817f064c01b80be832702fc0c9838f06aa1c9c1c8819300b206ac20890ef23fa22547ee93072682290a208ca73138a22549838fdd26822be21c8cb71172d0e3e0d7864a86ab064c0d5805906aa2a245cf9085260e2bfa1aac193035632cc05fc0bf04db518c0c9418588864ba205fc193017e03060d58b0a817f064c0d580bf04da29d45cd90eb172a242c5ad8b9b21d62e5437981ab05a6438c1be88250862114c5c3833100b20fcc5cd898312fe14443168afb298a02cc20887f91e52253c9ab818508ca119c64480c107220e3c31d426d817e01641368bab14ed09b605f819303560164136890b21c6114c5d58b5d28ea2e22136d0ef17562e5a05fc193017e48cc9898b99173a016422185112016257a05fc193083e09b40c981af121602fc6878b9c817f06bc1aa805923c222343ff888502ba182c2888d0f14f2262c4c78b8b16be0fcc08984372036446c208905108ca119c31a8637017e03040588826883f26244c3882f173d09b602c8511032606ac169826d1302107c5ae8b97087e123a20fc19303560b4c136898100b214444b0841e93030224889441f9302261420f4961a86e2e645af93c123c109b602c826d170a2e1c5d78b8884db016428888b904da2e5c247c53510623ca455a426d801e0164136808911720b4c0d5851112c20fcc30591e102262214446848f02ba1ffc4ea49619302107e4178b9c84db0b4c0d5845f00b222e428886f304da2e545ad84c517f65272136c3f30c1647840898885091e319c647815d04da4f2420f48b9886a10dc5ca435588a6438a0c9c8b903260d5245cc35502320d5440388b892bf450c53c48b986aa016445c8a77102a450c5cf87891f3a4ed42358a3c92271b5c88492ea91730d540d8930700b218b4a628e0e916f036405482a89083041407c8d4e8f1b074497093ca89ff18b475843558f1a13fc1aa80591b5e22e445b8511137643bc50c914314ce3ca4262883113e614d4420844314290d5650b88b9116e0164489835514322eac5558a1486ab1b5c1aa91e512be52543818aed097a2fca489c6f300b226ec84290ef13b211ac50c478d89fe25846d7878d00b2033c4198f9d276a11344898c0492c31e3402c80cf10623ca455a80cf106e21ac4188f29098e1af498d83330dc618042db896122b618cc5748aad088619da3c6cc0300b11c7e27584f70e3d13fe27f80590f1a36bc539478da28620543c4878d17323e7443586d722b64ed43198af9288e1af424094bb0c021b8c26c8b950b6e2d64220867692bf0d5432344ff972e01642888bff172a2a9c57c82e112be29cc27f8b99066227fa27fc35509fd257e3798349176e450c117895f0f112ffe4be897b00b247845d5888517323ca48a18a73034a2ffa603c0b32719301650b90f3173d300e379851d0a1e0d6c0679085106220cc7ce8fdd159e1c3c200881f18e62ff4198847c95db143c3798549142a033c842883110662bec3e482df15d92ffe36b91e706aa4794a4a870317e52b4637a834d15a12fce36b90bd0dd2169c80e4bcd979a285a5f1cb5f1f722d725eec6ef09c713241d586390da2138a5e6cfb91431205e184881704e92f1640a8b9897633f74a05436f9d320dbc76049ff972e437c289889520ea0b1c4ff4b77845e4d4237cc981130a539a1d8c4e50df2209c0a083b11035185e2bc832b0652179c30b948496eb10f4a344b739f3a3f742564b71973e43bc53b495f8662257a5b3c08921712d1e98c830a963b43cc1cf8b3695db0cc44ff4ab5a28629da4ffcfdd1f3a1bcc4ff4aada28629d24ffc5e50e1a2ec44ff832c95572ab42638aab19762582556ca8905aa141c50c8a1721de0d2c86f89bb112a0d447ce8fdd09fe3a7c567870f04a22762555c35112c12aa69d9830895131bd43798b9e94cf) (ReplayFast.packedGroup 6 0x6243e08889203e0d0437a94f30e261dec3bf83830f923fe4409832b065206ec2f586990986143439586cf0a852226a59888912d525ce407889492d71bbc290850d08c63ee47fa89bf112a035c40e8a0d07e6280a444c50d0e9b0d0441282b5056e2eac4e489d71fea074444a8f9d20ea1d323e0c01f0f821f5e6588a248f83062400f8827003e143423187d702521f0406b81a71422044c4b547d7803e54243e081a70fae25aa0c4c189111223964c088cba1e23be2444c01f119622223b7c76f27cd22263778889068a2392465c50d0dde0cf47fa8bab104a25cc44a4189803e0622372c6e51ec21ba20c4c8270312261a413ccb11445062628686f3067a06244128a1f056a3be481e88330f923e747ee882682eb1db426e94e70aa6451c2ae8563037a07042b480e901be189c2ef88cb02e927667d8919288f7381c23d49658da21484854813f1e4d2416368917f0c66432c3e983450c720d9c0d68f87023a25940b1900d120a2afc03f814308a64d524eac345031227024c7c13d063a33fa325c50d1f0e3e4c08e831b12ca2b2c0d6850d28863e1c15b811d12ca058c55d80890c961104559498b8c6a28e23e0ca8313861f043058a6e930f2e944d589ad097e3be441888351e52415c7808db9150a539c5124985a7ba0d0c3b38a1e92ab29ec54189551501260e4de89c31b6e27024aac3452505062609284c30311239625f91fb200a0c745114889974643a450d464b8a1a3c047c3864b0f11217e0e888198f121f2e7ce907510bd1cde15890b28c870eac21987ca86bb3b041ae8eb282533c043c48fdd281a04a21f7c50d1fd63f0c56c419b86ae066c8fc800f07dd066e1ab88b101ba12e40cd440d881a187483742cb8e6e1cd425c947e809b0d5c154401f809a0b2c3f2804d003e0b2a233c1c1037a059400d88ca803f119c09f835b0dae3bdc7ff84671fe618f443e81c1037a007c376869f25e21434326873706760b5c0c387891e523e747ee883102f605f408e80ad26520ce413986010e22266c4aa91cf12cd119e79292f115c2245431e887d11ca0cf423342cb809a216c165446786364012165c04d08ce206434f86bd0c7a1acc36086430dae3ffc4fa869f0e26060c1ad8ff30dda1af40d985230a1a118c8c3833b059616d409f8173030e1e247948f9d103a20c40be83fd27562812165c6d7230e0cec35986bd06b6377c19c82ff0596401445d89cd190a514240cc6d708e23fcc31e8701026e46ea233c4670099190e36b8fff13ea18f428684630bb21ba425189830c86440437684f71032260465882e723021a5450784310a62526c5024819a2021bb436b8fff13ea143440c8fa9220213dc37686d70bb21ba4251850d08c60b9c8c088891416221428f916914012066092881912b5260e0df81bd05ce089a4c0ccb1143916d618d89cc826f070c006801f037a04dc1854537897e130c4de446795c216d40c588a30dae461c57085b521ae12fc2338ff30e061bb432694af1302128c29b86e28b6b32c44de453788ce1a7c80e85b505061a3c34a860108621c4c4de85371381260657086d721ae3fbc233c8a111ca529c476404d809a25d4233497f8cba003c7de49758dae13743748325039606b4a3b890b09da38345b385df02c605ac1819261059e08924b0d047220123fe08e80ad11cf18045a348a5823a454242fcfdd0c6d1d367ee885e88cf119c3a6804d02ce4bc425f851d0a1a1e3c4188833107a3e747ee87db0f923ca428684631e022a043798acf067a0d9440f832b0e1e1dbe121876e8e9b119c02692f102ce29ec5d0833f06b63c045d48f9306361e2419c8ac51f3a41d47ee874c90c7067c0a28731a0fe403233cc4ef0329196626e876d033e36f484985530aba158c0df81bd11fe177c5da4467809a14342338731097e1e3c419883d106e3f743ed886b09ba1b5c3ef86e50dd21a7c36085b706ca0cec39b87330c66197432c86530dda19e43a2870d087a25d2398c16709ba1b5c3ef86e50dd21a7c36086b328861b5c47288e714fa3ef49d8833d0e62223c38187db10c60d9c519448fa39a021c78493b9028e123a412c6f306ca1f4c3ea87c91f3a3f74195940d1149119e026882527ba4bc441282b7067a059c26e86d70a1a1b94374869f0d821acc4b08115276222144468f290f06061c0bd813908cd258636b899b133e3ef43988ac70e06218a412c2b7056a0abc4b092f1056e059c48a84dd0dae1b9434f8f1b023a1b0437482b5055e059c04388250b9e537c47688ef089a411c930933092c3059c26e86d711ca29144738a33010e1ba42e785d510f2411c998829d2201257e08a8ac6922b045451b4825897e14343c788331fba3e7441887c9056a209a3e7c6d709b2524c37342f1863a37aa026c04d05e20bde0d387ce85e3013428684631962209425f878f106220cc41e87c91f3a3f743ed82f1067a05ec0be8a8f06ca049c18d86d71bce22c45108a0d0de60cac38788fd04960bda484c6bd26e90bc625f850d0f1e20f43ed88331f3a20c40ae87c90dae0d5c06a8de711623c0c00788c3118e283c19e817b27da22fc1b2811d089a274415781d1055653dc18589f905d60bc4194870109ce4c5c39c48c38a1a12fc3c788331fba50347ce88310f92209a45fc31b2741217e19e8636904f2ebc19e89270de60caa412c04d1962)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcf41ad83590312014c23883b306ca24521d9c14f0cc2079c2ec82e7010e0d1c11683391d7e33bc1d983c107963ccc75d434785c617641a34467803e014c0a0818909ba0d6c35c86bd297643848b18bcf0bae0cf43558ad30a2e1144343868d20d6003c23385ca8d570d6c8b194bb02ca1aaca51834115751aae1ad91632976059453f8a6314720c6c1588a6f087e1aaa35cc18900a61f9400f81410d720cf4807833d174a18de78087891fba41d47ce835b1f262ea431b831b0672074408a46b9803e05045428a7f0a1a007c3798ef910663f743878f9d159e20c43e484bf067a40149f386370636094446681d1149514de82a9284868f021c9cf43419e023e3c39b418ba96629f20c4c0530282007c0c4818b06820d1c658835b21ee06cc1ac88cb1bc2458c2da434199620d6c87b87c10d7a3fdc37185d7140e27ec21f94bb214a02cc0b2418b86b643dc0d9850d0a6e062c65888a3114226f41a093e71bee0abc35c94bb27c226ba0c5ccb11385062600f8053028206240c5876f2a123ee43d5c97713a11dbe4ea904d2966123e18d89ae8317062c24784ab8686230c7c8448f94fe164c4444189891e007c0a0818b0a5a06220c5c52d0315123e00f8053028212ac02985d902820b4468a818909aa3fdc8cb8d090d66003c22e8d048313007c0c4848e895717641688d151fee1b043598bdb0d2a117453f834314fe2e94a2b8a1e8283014c0a084ab0edd1e1e5ed83892346003a255c35b22c652ec0b287df095652ec0a284dd0a56067c3c380d505ae473480691470f5606546fb907905fa13bc27d81c1108e331a3b7c0531aa21dba478cf9d121d1dbe3b788f10281243e1a0835b21be3f8c44a869f11d341d47ee88e891e314346da88628edf050400f88f10ede26ac26e89ad21251dbe231850d097e4eac4198fdd1f3a20c43e4851d0de605f419e832b103e1dbc38748f1803e05044d189a129cd21761a293be876717148fa80008283014c6a8814086cb1bbc1b2414180a6007c0a0885d11961af46588a0107662172472c5d71f6a116c9d286950daa187c96f43b386821434a5d8ff713b616d41d989cc90bb32c435e8a070a1a0cf43ebd4bb1fee27844e988c3076702cc158885c8283007c3eb4005800a210c0a083b30fed1f5e3eb88e5068a14341ad86ef1fc652cc7fa869f1fce225444d8f9d20ea3f7481a8ef90b6a23a6413863703a20ce23ebc7d70a1a32c450f86f3067a12fc9d5900527ce20c441988c30f923e747ee832b159e18dc12181d113c1230e18e831b13a5209e37a8341118605ea395c6d122fd014e02988271f761cac00f88f111d232c440a89be91e3209c520805291d3288ca848a82904f1cac00f88e9104e23c44658909902a29ea478c8cb132e2654a7348e98e56007c4138cb11196286a413cba3104e3be44188f2909ba269c4d490931e022a0a461c11d15511f063e08a1e914f0a3c1124889938629bc4c78a628e57014c3958fbb00a61cac00f88a71df220c47fc90df11111dfe098877e9113229c77c88311e523c044538ef9107a1f6c4198f9d10623ca435e850d10c605ec08e833d11124dd49f68a4a914f143445388150a1a229c35e94431f0e0adc15a811d15924dd458248a7914e1af453f86f50682437c7f38895113a0c6c7ce87db146605ec9f6811d26ea2912453c14509ba05340cf87870676451c80691cd259a047415b93ba82d7051c03c816a91133c0445f8a388e57014c00f872b15a63f84520810506b61c1c1ac833d1d823a7c15a833714791f06a848a7e8e57014c00f8cb10e551dfe19b81d706191cae286877f0e551e6e19b92ec8eff3be441e87db10623fe445f90df1df220f43ed88331f3a14344e9833d02f64fb408e890913c11cae50f833d21be1bd444a889d1fce3e743ed85b50d7a05ec9f6811d26ea276a0c5c98514fe062c4e146cfa14e0c12325c2c526d5150e13f8e84891f0d144ea9509201e28720c4d4b31f7214dc4c14053803e0624029848f035a254c1ad817506b20cf42a1864b1bc2205434cc31b146d192e0d6835b1bda021c19c82db28de18d22a1c33d06b60d642868a851f0e04748ae8acd063637820bac14501ae06b44a984dd29ce451c2b181bf0ad205d432f81951c8213bc0818540891f192c00f818900a60d042a181ad12a60d6c1ac8ded067237842478fb9063623a431a8a34891f0d042868825055e0adc7dc848f175628b2247c08728de123a325c01f0312014c2a181ad12a60d6c1ac833d1bda0ce46f086990c962a0a34cc01f0a1a04a418d88f113150d9618d8fe680a706241b280530a8617ae40a88cb14f9014e1b2801f0312150c0298fb912a9014e0a7850d0682209415b8fb9056a148400f846306b60d6448a8ec1010e0ce467c81d11c9600a40e3879b0ea601b40008ff50da2050402984c1121d150e26e819f028a37dc8068301228e3bdc37186d916ce156c2ae94e686cb007c0c484dd0a1a17ac5d28ba71df2150c4188833107a2a147948f9d0fb60cfc7e8817b06ca04e408e82b729be2b322f5c01f0312150c2f58ba327ba2a0a2f5c01f0a1a04a44618a7e8a871374286819f0eda05146fb900d023a0bf418091471bd605ec6cb86e300f23e7495d88331b563be40f58ac883131f040c488890a8628842f58815138117ae37a80d7141e229c4b98a048a87) (ReplayFast.packedGroup 6 0x2f6c14e91408c2f19dc3a5886909ce413a051c9c101462a120c5c9bd031629fa1d8c3470d860e641d8448992ee04521e1c6f30a0e147424443b18762141c058835b0366185c1e18637218a289451083450e56329c97493ed06ce19b422693f113a118de2838fbf218a04a4511461781620ec41a383c30a0e1b0c31b813f068642c4430818714420d9c79489d1106253dc49189f887870f0c1cf8611937e2ebc4db43c3873e27021d8c3470d860ec41cc83c30c7613a67d38a1c87873e9c50d43b1868e1b0c1d883999f2e0e621d8c0b1137a29f41b48a7a868f02c400f861107860164283835b09d20d1c58e83b1143113a602c85070a3a1b5c31e8ff30dda185c78087891e521e447ce883102fa50f429a848707fa13a230bca7711c221f4a5389ba87871844539897d07860d0c30b8b988c23184433c80590d7218de1a186368d732ebc53a46798a2629cc0948b948cb340747fb461794e625ec09f887d211a0c74509434789ba016428383471f0e3c0408e8f29106250f429a84c508622f8c04485d722b20fb21a3ca7714f23fd41b28895146252841a38a428c2329dc5cb80591736141c304c4431ae916d628a91150d863dc4689930a8a5f1b0c28a84d50fce1184371449b899e1b0ca7843c3972e144c86f8365112a23c456043998d8604cc6d49151249e1b8a0d4d04512fd05d692786e6816b0e7424140b1816202d48328175034e4ebc06b8a411aa206a41cc815d14410e660ae8a0f140a0f0c4fc41a99fea4f6444a4175803e02d452080b120ca354439381a902ea285a0d4c0b5003e06a42888a41016241946a8872702ea1d341cc43c3868a496a05ac0b1003e0f0c24d80b509421426863811d068a141c37a94ec894343648958385218e047435d8519099e1bd445d83450da24fcc86f85b5112a227454690750fb6286c19493ed05d61e6c4ed40b58786057425085070a5e14244e8831b0169142628383450a421bbc7c68fe31fea47eca7588951ff2121c0bd817d084641d47ee903d103a00b4195850907fa090c30b452f8942141c1a286c306b61bd486f94eb112a05ec83a811d104e0ca4a7d833889430d1450e904d091616d224dd0650161125e27793e286c70d1418e83628917144c361835b1efa1b3466188951f3a23a220fc4b91ef90d8e9ef8fe906c6126c245909e878741941e180590a0e0d141d888630dea53aa1d8c423016a10fc21a831b07610f0e832897d12f6539c50943b19412272c88589f287331be450a40b181620e640d38fd88733007c05882f71482354402c8b9f173a0e6450c876d158622fc3e087d4873302c46a8801f05ee2e745208369173d02c600f80b107321c1c4b883b10786133c863811d083e04b40cf850702f63e74419878f098a14bc35c441fa18e047435d85070d4a05ec5038f9d067a20cc3eb85350886288a1e1c70712e22634a73835b163a28621d8cb992736431c08e8b7d0a22287c0bd8f9d108d0ebe21f8ef4873302c400f83af0762107c4ab815d07860e641cf851d144a1bcc19e88c309132a3c92c87d50fb6121c7ce8fdd09d24ea4567439982ba1b0c267895706b6176417383990dce4e0435588331f3a05ec08e80d5207e120c27792711e6a52640ca858f061a089c1168339051e128220fc0b112ae007c1d8815d07862e9450f86f3210a007c19e831d151e1f4c3ea87c91f3a3f74194832b159e215c38782ef012618443548be110e10f0e5be839f140d0ec65cf8991131a539c20f8a18875f007c05883af02ba0ec41e1839f144a2ebc51143c39706529c50343b18162007c1d7815d0cf2287a1d7cb9f00b22e645d78b9c8163379c05842b7899e1aec85e40b195c202c432c415d828a067c68c40b18dae22c4007835702ce1b0c267895701620adc1d7815d14422834460833d0de610d447e853518f620c422f894f0c661f3a0aec957075e003c26784430a6a20cc41e8f9d0ff63f743ed86cf118e4ed40bd88bf089a04744e8903f09061b9c7b784ef249e05721d7ca05140627f419e86f3087a40f429a87c910662dcc19542b792ae1b5c50e8a1b1402282c19e860b0226209463e82b723aa49444e640b18dae22c41ab839f0161057622f93208163255c3b780b117422e3418e833d0de60d8c3e98c51031102c636184cf12ae1b5c6ab8999133a2e3c19e831d0a3e0fcc21b83630fa61f540ae8f9d0ff605f40bd80af0162047408f903f090613b41c58739081618cc30483c3129e122424b83af0dee0ec2423c7d528f91f067ee91e08edf2dec1b48b788d9f182c367870e8e6f10a400746cf878a42841c58f128cb3007c32c81670d9e0e7c50b46cf80b20e7c5d78a148cb3007c5ca8b970cb20da450942a3837e070415146b992b24c52352c6a5019d1aae28380cf0f1e13144fd4679974a2e8c1b4c01f063a0da22f5cf3f0c51172e28689d88a7b19e429e44678c725402087d15d02560b5c04393b928de4cac087800f24110ece44281898a3e45a20a0c6cf060d014e044845b29b5007e02981890fca119c0a080530a1a0d6c19e801f0b960ecc2f594bb02ca3c043c48f291f3a1f4c9da873721da2ada2e5c01f0282119c02983b322c617aa1d9cfb908cd007e0a0801f067a0d6c1ac846700a614341d985eb21c2175c8b185cb06363ad22e5ca33145628b421f84228767119c3838141003e)) (q (ReplayFast.packedGroup 6 0x13c06248c3862a3b02460c0e71bed1fa614c8e848f53037c6b3435d84b20a5c1ae43e387c61ea215ec6731e760af47a487e8917f0a5c76048b9853a1d12451d2950f992286a4383670af615e476b8ec91dbe012c1ee86c322390d7674c835d06ea056215ac31505423b02132c59104ca153476e924b12a2098c07e8e8501c6079c1088ed71da217a46b38e690cd20ad244ec0ed1bed10262048ec907ba3cd20fbc1f71d651ea634187a8911303bc6fb486984123aca431d29b0006333a430c5ed0d2915d667b8ec928e200ac2ba92a723ea4a6242ec20b1d6511e62018478908f0a1c76e483d8b22099497b482785323b723d4c5a704421ea2412c2911acd201611f835e8a87024c048854290071f5476847e7a49e3b2210bced11db61a5c20182168fb7163c89b4217842e3b223ecc0ff1bed1f5e07d8df68fab04146fb47d3815a3b6c13c84090f81150e2a18d668f9f101c2048ed107be3b223e6c2991acd1f0679a8ec88b4720ec67b40578b46015c0ef47bf83e2082473492af19ed1ef658f8b31071a2c4a3d8d4711dad0eb676483ad1a8d1eae5a48b5108822da23cdca6f14f20e345314791850e39a23c3d1e1236e0a923b7c50f28491db6527860b14b10cfe1a6833f16491d2e3a58b82895312a458f474d8ce215c4a8e474b869a29b2397c60d0c262e02394c5590aca18a2384c01f0a22144c59146f9a56e293a367c3f30c7210dc20e43ff824a118c28991e1110a223440f8783100205fc1ff83448d73007c52b8bab149d064e86f834b03250fe686f834b07f11076290881d10062254394841c8d5703e46fb424d9b8a34441268d8c8d4b07cc70f4531847e14c234cd1a9276919e633c8a210c26280a33cc60d0c1e281231ac6350c1a183c5914635967e184c5904609962a0e3459045819c8635141238e828a63348c8e593d11e5d115611b8455055114261a7942289d302b45bb437386a20dca271cff922a912ae21d84e2894310dc38444919f8a4552247c60b13c912260a4816f2931107e1c4800f12fe4c321fcc7cb11290f0e7b6827887631bbca0543ad88123b6a0c5c50d03150e7e09285ca871f2fbc1fc4383856243721b4c6c124a10d9e2b887cc86cb0bf4475436383f65172158c38705610d7e01487b0868f10243de43458a1a2b621a1c02b13490d062bb896e867b011484d431d87060eb218dc6bb29a10c668ed871c856b106c68f408d8da21bd43df87c91ff20c64195808d0e5d0ac62ad856b0f0d0596823873881630e1c1c4842e81471604839408d83ba08bc8a5401f803e02c404680a30fca135486884ed150e1ab487b82b102ca26eca598a768563135486884ed150e13ac356818b00b243dc53c8991131a3c043c48f9d268e0b5c22e93b517162bfc1f982b10d821acc96f86950d2617246ce42b19e021e241a18a19063a3ca43e9835f0f16417482b813b0a463fdc5618a89103a121c24890f902b507360d6938882531454a3b40a3814616d404640a3811a028c7dd801f01620234051812906b63f8402c8ad301f61c1c249834306b235340598a3d066e3b02094c05915a6114c28b947914ea26ec52f8a71027a13242498a790da22012051c08d0162007c051812912ea0d0c0e68b9b13122e7ca1184e1120907364bb85131f723e1c4b48ac2825329d453b88e311c225d453c83651f1a28c415a86350399028e00f8129014505967d38bcc8253062c7d38a1702522852051c0b1003e29d453b83691375023605880a3011a059486c82b085e344ac1c28cb685630d6c0d9835b216e277a0b2c0a3011a02c400f81648317144402c416586b652ec8b181650316016485b94a300b202cc2838a310562217453c418b94e62b041a18340811b02c4051801f011906160669382811b062c178808d030a431c08e94ca830b431c08e90d90a121a944e1408d85e2062c2838059011a061419e88151739061653a8a791462110c1a287d906cd02360c582f100b2141c18d83432162061419e8b9d25d210c445c808d071d0cf6283860900b1061650c818514290c6e02c850714ea29e4221842285e31b5c7be835b25e206cc829833b0316141c02c82f10636141c8588861142a0d9c4e5431b94ea28c44dd844306ce400484042f180b24bc428386bd29ee42f41c784bd0a6220c47948f0105e226ea0c5c18b06360cf486c83471f4e12821a3cfa7143d0cf686c90c7023a29fc1b189bc8637062c5e28a7283173dfc9788b9514e6284c780831d1e521f4c1ad92f10366414c19d835f056a2be419b8dde82eb137436181331b52058c8b2817481470d1c05883b11efe028c0998957073e062c029831b091225dc566929f15610c6e029831b150a1a645308345098a495a029c0890bae4564029431b86363fd43688365068a226c5498a2d206a131429a8a2b086a02242eb8ae3145d0c6e51c8a6f06360cf41e1418b9efe0e7c20f818a87331b0c1cc441f883e122e40a8ba4883f25dc480439f8266133c20f94de831729f453f834506ca122c51940a3868e02c41d88f7f0316028c1cf848f095643143d544ab9f7e12aa247d3811ef90e7e1cf90c5144a4a7c4fc439f9f7e42b435540a39efe028c1cf8f7f067a13a418e848e873f3dfc7be9381073e26d4262898289d33b6482689c2831702c41a38f7f031613a47c9831d0c773ee450f46379a2a) (ReplayFast.packedGroup 6 0x359c14f8edb1dae15c474c81e7003e3b742cd81c480ab009c76d8e85003e3914124815905b609c2013ce85003e3b6c00080271d32005c02a8073853e359c954896c80ab009c00f801702b209d4759801f1d32000402a8aa10416082402bc8e11dad01563eb8692804f009c742801f1db601546a3824b279d015613192d50dc5009e00f8e851db63914124815904e2007c4b58eda804b23ac74a8e89041e338a000c00103ce3b6c734801f00e60f8474c8027036a351c12880251dae19c44ba809a804b3b6c74c8d47013609440db801f18e631dc0f3805501220ae43db87b30bfa1d043a8875d29924a5402b80c31c8a153c2d0813f044233dc759802515ca0c4439d815302a2045c39f41b59cd23b6c0da81e71cd23a6476b8671042e359c06f822a842f007c2cc41b5813e3a6476d81e7042e199c3398edd1da217e410e835d1d320cf4764801f036a391210ec23f0479085e74c831501370a546b3402787c23a6400f8edb0002079c74280170bce009c6a3809324d5009e1f080171d32007c7348edb0002079c04d83e1004e09c47348e99002e01cc00f8edb0002079c1108cf706ea168c10b8d6705423b72013c3e1002e3a6400f8e691db600040f3802701373b5c338821d12ea1ea467b402787c2005c74c8e691db6000404d86731da2009c0f385a28137007c0f382bb062a1edc6b385fd01be026c67b88c924923912039c01f1cd23b6c00081e7056a3b5c2ce857100e63a64338825d1a8e09440e2425d856a3b5c76d80731d3219c400f8e690002079c12e80df0b32359a12ec2b51dae3b6c0398e990ce215c4734800103ce549467b421d9db63a64338801f002e1f62039cedb056a3b5c734859d003e00040f385c31a8e01cc10e8e4504a653240ac879304ee1e8c12e866311463b7212ec25304b901ce73482b51dae3b6c00084791d6633dc0f38073100511e62e18d47003e3b6c00084791c89170e15a8edb000203d476b85711cd2079c0718d670bea170c33785be8b8716742e185c11d0a212c14087a3252e3b722faccf7079a16fe07e8ed0856b007c76d800103ce17741f08e99056a199c76e85bf1a8e09440ac827904ea088414c8cf71ace009415c87b50eb21f4c71a45bf9db60f8474c82b50ce63b4400081e70b7e492c01385a39d32007c76d8e85002e179c93e42b587c23a6400085d9003e3b6c4ac82b51a8e09440ac81d104f10ad62ee801f0bb22c5474c8e691db6079c18a85a31ace08847598cf7056a0a640728edd1da2178c21c8852856b3a6400f801711e20ad476e45bf867a3b2474c801f1db600040f38e45049e06d67a081b48b473b6c7348e99062a359c00f81e71c8a093c0ac82710bea093c00f8217104d0c5600f81e70b4639141108cf71d661afc74282c10f6e1d049eb8edd062a22fa2d1c01f049e15f415d87b70bfa49d40da87e719ed11e6129909487c30b3c000428985123aca165cf5127ad0af62628bd081d70b2c5a040018d5639a40008ed701d60af474c8edb0ce249a44608d66857b1aac73480011dae03ac74c8edb057a005c191c2512496351a15ece9903ea3b6c338801f1c8a093c47a827905761edc06f874104c2359a075ce9919ee07d4028874d1db500063558e6901d63a6476d897312ee000467b82bd058619cc3338ed107c63b72161ce99003e2a8456282bb26761edc7598acb0f8643cc19142bd800233dc76d8e9912e603ac4bb88f51c8a09e415e80f71da10af64b98673158a0af41e083e108f23b2215ec673155e037c21f82bd1acd00060758e9912ee3b6c4b9801f0b46000476882171dba25541e083dd1d920b0c6a389710eaa0d1a161c0011da2007c4b9897711ea096474285e724fa009e0728d66800301444bb8973003e19cc56288f105863b743db89550ea2230c1e080710002009c52480ce8b473b6c74c897312ee007c7228f411191085e33388f081d73a6476d866101d63b5c34b868f0b3a15c40fa94d70b7e359c42587a31e62168c14c80f71d0a363c6a340eb9d323b6c00f85d712e625dc47a87c119ee03ac3418ed1042e351c13a8407057a1f3210bced11d323b6c06f8d67042e0af23e0c5d712ee25cc33088f11dba1a0c76882c30f6e17f43f188c906861f04722497783e23aca4bacf3d04c103ae76d8e9912e6198400f86931dba525c0758d6692e708fc128824f1a8e4b5c72247d99e7a20ea355c7d90d560b4c76d801f15420b240ac93110c1a2a8a355c7d9003e1aac6a382e305d205640598a9892e30144a2f47d99cd207dc3ec8cf692df4bdc96585950dc51b7636b86dd220125ae12493ce92d3007c5504959803e2ce2141c287050652524aac58b1e9910be2b5838912fe10ba4a7d12529f124164828ec5079a33c2482c3c7079233d20f7c1ef1da515de4828ecc84bb16742bb85bf240249ca0f6c1ed04b9243e6b28d0104a635620f7ce3f049239fa0f6c1ed03de07ec66641ed9c7e33d40f68e66920b39f41248e3c840f084c103479f837a14da358c6b10f3d240696b81db0d821b8a47ed0f5033900be0178bc891e33cf49eb48eb91d633d41048eae91d708341058ce88007000c062442f870e10ba474c3c10745238e147837490a7167c675929286c72b9c764407380a20d8c1e688530ea601cc1888d7d05f23aaa461c3c10ea2517a144c289118523869588cf6919b))) (q (q (ReplayFast.packedGroup 6 0x177a146c28d1ace0b0e14d8374851b026c76e80010b0a16b474c801f04c6177c01587530f760ae411f838712a218ac2f981f684c708541ba828f03ef3a6400f8e8517e24a3a0a9c1f705aa07dc3308e6919ee007c74c81f302a60b2c76e41539cd233dc0fb8e9904c63b5c2ce81f30cc2014400f80010b32359c0a981de84c707cc00f80010cfa1a1c76e822b1da107de7348cf704c60b0c0fb8ed7051a3b741c48d6704fe3a141b180e31a8d0d8e0fd85430eb6335c722823f01661e5c1b1438983f6014494b87d50f4a3b443a983cd06790a361468cf703f601446b383671da20f34a8a833c86cf03f46a3854319ee07ec028883b0b661e941e08761058f0314144c41508bd07de1618e69051200042c282c31cd233dc6b382c71dba1f5476881f70836014400092930f4a1d84062809704aa3a12163c0010b0a0b0c163854c8587098c7348cf7003e3a640f982c306ce3b742cf822b1da23a640f98051003e077c072838780022bf4926924686cf39a413182c319ee3a6400083671dae16740a981f300a2007c0efcf5b03bd054e14c8bf102a623421b3ce9903e6014400f80010b0a21ec1e083191af20cf6000945f00e2351c01489511c890b0e67b8e9903e6007c0008d67067a3b5c2c282c31dba4f5c11587a50f463b443a987b300560ae41aec5df068f08fc3ce433d9d3233dc0f9801f000209843d287a30ea61ecc15c832112a20c8e7ba8bf0864308fc67b8d47248e51843cb9470858700042f68d671d3233dc2c2887b0b4e0c44161825d836a13642f683b50852439492f83e70e3e097435d92e508250c460f9801f000200ac3a987bb05720a8611f903284c70b3413181e719ee39a400f8e9906223b4411582a11db90c660008315847e4392150c2a106e90c4613180ef06f90b0e99d865e84c70b3410d422b8cda0b2a015c3c107ba4a9c0158ec884370004112946f0456173c131821b054d098e2f9825b047a0074131896285770a6c1bc420f920a083a12ecfa30e3d017e2f6858504ba16bc0df887b089e447c26c81b509d6017a15acd5d048e356208bc117087e10d45874295832206ca142c5af037e197445c42178b22085c2b7426381d63e8c415425d8bda535212ccb4b16c22de42198b8c84934cdc80e42218bda06f42c88744843717b4a0e8224842f3e8c18c420f9d9633cc1e58ec284033e5434e8efe838b2d143d541b9803e24e20dbc149245906d61c383890e6d05de12d85850bb20c82017c02f186d054e115895082a307c40fa8eae822f2c4c2198b2881d71abc18c405f9f4616a2019c6250819009e2c29383258d0006000802705260004013827b11c600cc000805f042a3b5c76d802704f61a3c74c8671104a007c49f82151dae3b7410981e704f63a640df85750b2e0a3c9138ec106962d0202fc02700020a3c0008027006609ec1ba8293022e09646a3823f003e3b6c13d8e991dba199c0758aa104720afc3da882d00be3b5c106836719ee1f3c3e9405f803e24fc63c8c75037e16b42c585df09b2415402f4117803e3b6c13d8e9906460562075cedb04f63a6476e8667003e1a3c349897302b209646a382bf0f6a20b420488a0806700cc069c117004e238c0004033804e000414981171db63a6401380011dba199c0198057803e0a441478ec106920d2c0758a5680673b6c08b8e991dba199c01981e71c8a093c00f80010d1e086c67b8f63119100ce7228edb022e3a64127802700020a4c76e866700ae23d413c80ad02a22b142838e99049e15f41498edd0bc6199c00f8c7318ee0aec30a87b70f6a17f441686f3159e00cca43877b01a605da0a8cedb1d3215f412782931dba199c00f815080af015c72241518d1e1a4c19e85511d91015e02b8e98822f009c13d800080ab094c6a34027803e3b6c0008e850bce009c3308055022e3a6400b86730ce2199c7688ed71dba0f8c10a8955053e33dc1e083dd1ace013c764809712da49f42bd802b0f5a1ebc10487e30ea21d841a3839700de2f5c061411780aa009c7428edb0002211c33085e70cc6199476b8ed10b5a0a1413187571ace351c1e083dd012e092c76482351e8a0d1a02ac0271d0a007c76d80011c8a092402a8e9904e2199c0a8815880ab0b4c7428edb1c8a0924013801f0002056413b88470cca16fa013c001004e01540f3811704220dd42d1829b1acd045e02a81e7004e3b6c742801f00023914124857d05ca3a6408b815181363b7208bc2bb0f6e1ecc2fe8f3110c5026e14e837480e71edc2fe927680ab3a1400f8edb0002015474c801700e60a7c6b3896d01363cc476b87b310ba0aea039c0551db63a1474c801700e6179c0dc801f18e63b7404d8ed70ae2166c08b8ac51206185415d87b70f661ed44278843105220b42e086f11e0a521c262949c822f217474c409b8002015474c801700e616b416187bf1d6501ce02a80171d32026c0138e85003e3b6c000811700e609d474c869301ee3acc1ba8cf7053608242d18d66822f3a6476d801f00e61e5c7648edb0d1e4b5c0a840559db63a14013809b022e01541638eb30f2e3b240a98ed7041e25bc67b415384c6054639e8d46822f3b6c742823f0496351c021890081373b6c74280011c8a092404d8e9904e223d402bc1ff0402015a04dc2d3004d015616388f4804f000401381e700aa084410a80170b46) (ReplayFast.packedGroup 6 0x836261901f024a340a103c2a308aa008a0fdc01f125907de00f8a5283bf007c52641b58d461a8423184c1063a2b5a062cb370dde03120bbc50f232624ac40984e711161c3a063c9f113de27944f384a1018d054e5a18b35162e2cb42338b22818b2cdc02c80c5164d031e4f889ef13ca278c4f4852513cd031631c8d6f0051030e35c8a5a80e73cdc1d84071891e27ba036cb43069a296202fc9f11e16296a02ec81514ad015e21d841080a3049490b8fea80570e2c3fd8fdd078900a6305876e804f0eac23184c115ad000e8d78a58800300ac44e802b013633dc00f8d6700ae3b440008ed7079a000c76e841b0cd20172001c287050239a474281fb0051000602b8ed11ace014476e841b000200ac001809b003e0b240138b2b1652110c58d40518056000416490328007000c44e802a800700ac04d8cf7003e359c0018e6904323b5c0288edd00ae3b4433483cd0836017658a8f11165501460158791000733dc6b3804f03ce00ac0288ed700ba3b7494b87d50f4a3b443a98761079a106c001807080bb359c0158cf700ba3b441b08029879a167402780011e5616cc3d28d4704ca1d4c722802900e101766b383670055014667b8d67009e079c015809b043e391401480571da2014476e841b252e1e943a9876100da031c0a78df7030606ca028c02b06c200ac10f8e450002161404d80511a8e099c2a640578faa00aa028c01f048e4252015c0511d32026c67b801f0056015c734829f1dba017476b820d0cd62a8202ec02b00a2015c02e8e6880af026c00f805119ee3a640f98a9f154200ac4448ed1087a036454d402b80a23a6404d8cf7003e00046b3804f00ae00ac76b820d154219ac76e85ed052616bc039859112a20a146a388d10cbe10541c4402b9d3233dc434802b1da2015c0288e990136007c0008aa1153e19b421e8edd00be2a6a015c0510002161402b85ad0bbe359c74c8cf710d2014474c8cf7003e000401581b50ea6254492687bb11a20ae202bccf71ace013c0288e990136007c0008e6903e62a8402b8ed704c219ac2ce87a51dba077c3a9823f064225448728e450b1e00a4a38807080af33dc74c8e6903e6026c00f80511ace23e447d804f000216140a985ed0b4e21ec0bb8297062209743a2405180a2030c7688e991dae19d404d801f19ee0f344a78b1480a3015c0f38051042a0a447228e9919ee007c5f88f410052071a028c0010b0a030c768805703ce3a6404d8cf7003e39a41158edd063205643f48051003e000415c81df0f6e1ecc2a2854b0bfa3cc493b931d1c8a09ac6a340c39112015e02b8ed71d3233dc6b3804f03ce026c00f8001018a3b7433585750b362ce4160858f0f6e1ecc2fe875d10520a3474285e9012e18fc87780c2818b086c67b8d67052616bc00085ed009e079c039859105961054142865e80af359c0f38e99013633dc0628edd02a6085403981b51da219b402b41b5800201cc2f98585036a097c31541b59d32013c00f8d47248e0ae41c487b7082a1d44015845e82a73a646b38edd0002161467b804f003e39a494b822b0b3e1e9476881df0ea61d8411f802b1e5e3a1404b82c6818b33dc6b381e7018a39a410a829300e7391474c801f1d0a2fc493e82b90a8e01ca062c5a7000217b42c28e9919ee359c02781e7018a06d40bb81c102a615bc075868082ef169c00085ed1d32007c7428177047e2fc434081bd042d05de0ef854b24f9031674c80010bda33dc02781e7062203148198153803e000411f825f04b6077c15c8d471c8a1514a0b87b6818b079c14482ca81370b4c0a98cf7003e000474c809b0cc2081c0fb81ff041a391476b89510cfa1a1c6a38edd1da203146b382911d0a23442f492a924cd03164a88661003e013c048841b018a1d743d982bf02ee23420fbc2070136054c0fb8d6705760a7c02e80ef0d2907de103809b0cc23a6467b801f0002088476e81f705821edc3d985fd0ea21d741318ed70aea0b0c722802906be4a9c1c383208587096c3cb4263809e00042c286871da2106c19e80c507820f240488ec9226e351a110c04f0cc2007c000867f0cfa3b4476b83cd067a1d4c3dd82c0840f054c16181e70136198474c815319ee007c0008d6704423b5c1038edd0d2a15d416087b70bfa1d441318e4500520d049538d47070f0f043ed426388b63cd2103cd67040e08860f380010cfa098c76e409b9d32054c67b809b1dae08341cb8221017a0a7c15d8edd0cd62b140d281ab146a273c1b1c13b098e4432110c3971d3233dc04d8ed7041a054c00f80011ace088476e866b0aea0b042c787b70bfa07dc146c3e1000107de74c80011d0a07dc93689511a8d088674c804f041a007c2d78293053a3a1404b828d1d32007c000895104420e1c20a8362872f054c1618e9919ee026c76b820d003e359c1cb8edd0b3619ac2ba82c10f6e1ecc427882907963b441e6841b0c824a621e5ce99041a007c33582c10f6e17f4000858f07960f862f9924d0c56201472243cb9d32007c742809725222fb4468439799ee026c1038152871302441b1cbf505710b2e74c801f00023a1404b80c50eba1ecc15c941d17e1081e74c8ed7041a007c1498207051b2fc47228f4106bd026e74c8cf710d2054c67b809b051a0b2c161815285973a6476e8ed10cda00042c285ad1ace106c1318abd1e22)) (q (ReplayFast.packedGroup 6 0x20cc41a8f291f3a3bf48a1901f02f6296459a811d15c222c436184cf167e0a147b786e709062d1458b85b7272d086628382c503a20cc4379821904ca27a425f8263275509963798507019e098e41888330f923e747ee85e5159e215c387811d015a1a7c47342198dae0b140e883310d863dbc10c42579df21f2c41942198de6141c10c883110661f247ce8fdd159e179447f870e8433033c9d584c513c5073e00f8b3a835f3cc43cc87b9046a073c15f8c2f04ae30020d1c4630a1620720bbc505285e10f448f41199bd65204488820b1c15044e0d5876a816b04d426680b4818f143c08940c3816610dc1f9894c80eb4e44a054035806a383a02fc0ad233605f2013d431019d000e013800303621daa02dc01f1366295c0fb8a5120b6077a013c05b066e000c37d8517004d016e02d800300be06b4a3b80c309da099488081cb064a3d34180915c80bf016c00f800300be031c03a8f7f166627a402c83490f0d031e02f870900b6007c001847109aa1b5c13289130b6e23dc4f289ed13de01c40638cab13c611041c684c11dce114c9c989e6818f22a445585d310f20cec37980c70b0e279a063c80f08d9017e00180c71efe017c0fb40c780b6007c001847109aa1b5c48980c71956017c52b86f90eda3baa063c003003e099423180c70e1251ec2e985cd11b2235413389b312c221e4092833b0de6179417d87130ef60bac34f8189208a0fac52840c7803e017c5274075803e000c7bf8b3480b701d400f8003018e0cc47bf945900b5031e03a80030a72007c0ac833704ca3dfc08c85b70bae07ec4a18929126224d41d5838d08661304379880f0fda0f3a03ac0030a72031c0bb81a3017e086426a826500b6046485e85b70bae06bc4568075116508660bb81a3017e23dc00141a3921a05de11f800309260ce2063c807018e1c1c0a9c23f0671031e063833312ce04660018539001e13547f740c7800614e4007801f03f64de4591405f85ee000a02dc0031e42099487184ed0d064402013c26522b61af4819871a8007054c1e0800302323f6405f90e30862016c02f8331057650fc229862d004e0e341cf80c726be3baa063c38d09822e4c2268a250166031a013c11921c6114ca1f800306623f6405f81530982118c0c5843100b6017c0138a6f17062bd45c08b6f0de61cbc8cc8a07027e05dc34f83010e2245740b1888d157601943f9870482ef3bdc37186cd094a16dc032912282a7000c08c8fd9017e118c0c590e30862016c02f833115be1f442298b4f16ca2d5c05986130de6361a094d1772769031e23b8efa80b7031c02d805f00060cc42da82bb017e118c08c91dd21c610c42888adf0166201c22981290dde184c6c38bab16a504a62908b6316aa183c1f986f51ad904660d88002818f04a4063811900be009c00183310b6a02fc23184c10362438c0a984530dde2b5c4e283ab112a2dac5d88aea82a714845bf874b08a61b4409f86f521fe2db2094c11900be009c0018a6d14d6144c37781b121c60cc42298a3f14ca1244a064119900e000a063c05b00be009c52e8fb91699017e199800280b71f4400140278232000e00f80030a2e2b4c0138b2508ba1164a3b845316822c644f88b2f20b614bc59b402780062b4c7f080fb0a2e51dc02f8027003e0cdc2da83590696056402d80c70166352434c86f8818f007c4f2815300b1017e001851728f1009e5208003803e000c5a18b250e1213542da8b3708c6009c52d852300be030c58c84c1071a1f9468b87a116822cbc218860b027e0fcc1d582c31a36221a061c4590f41017e00f89f100be086438985cb0d3e2c6437185dd063e2a92013c01f000616d459b89491296539c00f800313e235445a08b2501ae51ec597905b1631000e384801f000604a40d187e5035a1e8468b890b0862009c06380c3166a031459940c38a42007c0bb86ef0da204fc2d28463162a030c595417788c6148458b8b3f165a1304368813f0939031e1318a56804f2c345918a4f00b2009c58d40c389824dda001c01f018e05dc00189ef136627942d289ec8007031c00f8003058e14bc06142c7803e51e428a80c383ee3ee459a4003818e05dc001801f06961d9c0614177803e135486886ad09d611742c9817713de26cc4f289e313d21bbc85484c108c605b43c489650c66203c1d4842713cd05de00f817703ee2c4449a8937027642a426482c70f162a7482b8311863e4df20bbc01f02a604f48d788d511b2077c67f831f058e28a2001c01f0005054e00f91af149d031e00f8d5101ae51ec0d390e31fb210c40a980c713d9054e00f831102a62c9c5888b351bba2cca0a9c311003e04940a986ef0632182c0148177110a138c58743198986118c290801f0c122c5459586d1027a42ec1a24311803e2c845868b2317ba2c6a173c31f15450b2e34f8712858f11742ec82e71fee341c3f742c387e60eac219881b0ff2102a02dd39926f6016c42640758d3e01d215dc533200e1b8a14fc4c907220f42146c38d024a2f0c1a2415382a62cfa144c3f115a10a1e6bb95211c250a1600f8b2c84d7007c59f4267803e2962132c6d709aa1ba2106c13b0419098e5278a5b149a2944529852514b1098686f8b2484bb18343098a6a84571bd41954221a5860aa210dc4e10a11086608e81251ae62cda10bc31f15310856261812502ad) (q (ReplayFast.packedGroup 6 0x2fc25f85490de6141428e86d121be0d2c4488895087a3f74a12860321be22542e390d5070241d47ce889706961b4423d86a30d42118c3798193034605fc0dd822b05da0264018800507ed0b2e19890df112a3f74a1791e121e6275a15dc69f0d861c4c05f407580a20aec03a8a83278e0d24511900f073202fa03ac33100ea0e6405f82f322de292a03ac6f3053a270c03a89e085770cc402882bb16121bcc8428b8085770aec0d08175119e02fa163c11d0ef90aee1988051057504de09b8b0285770a744f082c7140d0a7626380270a922bd2139c05104e60a7414190ef14ad0a769598a5b278e27c41cc900f166d09ce0288273053a06a486f89ed11360e6481a8ef916650a7613982838a0a437c44a8fdd284a0d2c83a822b0bce226c81a8f9d1756064c87986f30a3a47ec211817d02f63be4243843d012600b4a42881d0ed20fda139c94b129209cca7389f084e72d042638549164909a68778a46835343cc5a04137859e0d4465c4051803e04dc0898050826f014409b8f2509ba1b5c77b863d10fa23e417f8f9905ae07f209bc00303522cec09b800314aa450c3c485130de63f74254870e846b08d43d688430da600120d4c137035206f44a1826911a906a6028813703520e1446c8da9069209ca0d4c6d700a2137409b81a90dce0bfc15d84dd0dae1b9c36086b312fe137436b86e70d861a7c14e891705050b0e25f92a0853b0cec39c86ed023e12fc1a481f683931b0443c41a98352014436b85a70ca6407477b41a986721b5c02884dd035204dc29480030592525419d8ef70732440443a86c105fe32b482390bf02720a7459f8b17088a072214ec1fd02290a0e141932305390aee59f82672286141c79488310a6a110c591429d8a0a295c52887cb16e90a0e52b8a4d0f961114419921884d30d241344273a01e24da0e4c267237e2cd20d4c1a906720b140e886d700a213741b4808703920894a3785cf053a0a6c058896084af0d2412b41a98dae014426e8369010e0ce40e882db045a0894a3785cf04e64524457904706020bd40d4873884e712dc139856b083d09ce0a381430dae411c9968739052625fc9ad827284d320648a1413782ce0146028933d026d081e1a48bb683d7140430694111df104de1038051026e09a436b83530e661c0423983311efe02fc161800303d622ec50e8a1b139a26f44bf83490c1a0acca4f8e9d06e237e20f5cf7f017e0cc400182cb03d6466453e41eba17a13642398003022a07ac5b082bb273907ae30682b308e642f437184d90d02255417d8371050637ac6d381eb1b250bee18f8e8c8587000c16189da85e73f2ca17420780a23dfc05f86d7066245e4103826905b2283c4e08a21069204fc21e91be85b30d4c36b9179017e12fc16c94bf137e05dc4dc42d988fa14fc4d8426980a20cc409b8b02840f01447bf9023017d047e2828fa880cf047c29a4051826e019c028800314aa27ac54f831f1e16015e7bf8b3080a32b840018067026e2cec19c800300ae27ac54f831f027a24ec36b835709120b2406a80b500a22cc205ac4d908d21b0c42480b5040d015e59c89eb153e0c7c09e86d71626132445880571651048e4f782d913d9019e36b8067024627bc4d9826913da3dfc4f49009201d0b1e30680b308861f72134d1430f123f748f089e48247019c09191a104cd048e00180670366048c5fe84c7275620cc7ee8f9d1062141428e86d70de62b3c2f2901515ba3fcc387811d0d3e10042768fdb04c5048e03384c7275620cc7ee88311e521414379870f0246450c52b4123a78e1db208fc44313c9019e091806715c227b2033c12313de019c36b811f05f5048e03386d7026e09a428281231ffe047c163426995462044092811f1669048e36b8265023f1b0c26786e680cf1b5c09b8067115622a44e3811f0ba217247f78c850d0a07f482386df05e61a7208fc06713da27bc36b811f1162279a08fc5050b722792033c339026e131c1348947128a250c1738aa31282204409e8507019e04740928123023e20cc41a8b351f3a415c36184cf207e120c0be815b1fde2c8c275806700d62cfc22180af0e762c5c438904107ba0a1475c8c57293a1bdc353426995c209a4132c4c7019e20cc7ce93ff04c909a636b88b1001e0d5c26786c30a0a033c13488330e723e742d384970bca04742418589249e177c1ee9321038606f418542fb93d212fc16cc54913c90b1e06788331f3a4ffc1318a9d075e2c42132c2630a922cca131d3ff00b108661b6836b177d04de001821904ca04dc4cd8262826f04dc34f8f7f017e142c0019015111a200416388bb04c50b1e7bf895b017d0b0e00191991489099610c800304ca29540018b3b0672450c1a4885e84cb000c10c89eb04ca1a7c36187131661099610c800304ca2cc436b8f6f162627ac09280030b962c7a15dc6f3024a118c264813d00a217943bd87c920e20c4c18b832884cb000c10c8b3b0a263fdc36b8f6f1626133c1b486e70b6e24ec49c85cf208e000c59c86d706ae22c439c8b290c6610ec1d584a90c2d086610c8f7f017e099434f82bb0586208c8b789c085873dfc05f85011f9d0aee10c82650d3e3dfc05f86d723ca0aec41188c704c50aee376887284cb086409bcf7f026e098e36b917906a6003c16c421986720cc4283821913de1b5c26380cf1062) (ReplayFast.packedGroup 6 0x141c19988ab115202a44f184c5014900b600283331bce02bc002833321e600b404c40af8a0e27c406788331f3a4ffc0bd90c9166d02a616b88e4805b0014199833702b200a686f889511363e7481a8029097e27a4863888113c900a691089e4800b000c0168029000a073a028c81514f90016014802d000600144cf899b00a202bc50e4051805200b40018051174a0cc409b8a7d089a44e43c48f9d276a2dea014c01f00a2043c0168b43000a0ba4028810f005a04a45428507066211340548a2505763fdc3718273159a16dc2eb877b16ca3ca403581b5054a2e4c19d80288253043c016805102e60a22087c01f005a043c0948152821f043c054c1ab005a0cc4226800505aa13740b18d0902d602a414e808703ca003c05781c105b5054e8778a58825304a4283802d0dea250c0878005029a154c0ae838306760b0c218919e8253043c1bf8004821f007c01681bb21e600b4198844d02e6270485487891f3a4ed450240a59ff6437a016c01f014a0144001802d167a043c53f8331160a04a45be410f814a0144001802d02e62cf2054d32b268e215406c864f010e02a43a482a6814b00b40878153005a02940878003023206e4a7341538006007c7dc8a548233007c49d40af85aa13741aa81ab239a05ac14e816325621744057410f851e0292057c023241214dc322823a814b02bc05285130696437c0c9889505de3e7483a8fdd159e08ac8249425012624ca052c02d015e00140528003003e3e044f540a58dde142405240af9f7202ba052c0030662276c52283310a26000c17480a515f2130c0928b03225a11ea057c23f067200b400280030a36437c44a8fdd268229a2029c01f14b500b600f811900a2043c0578a5b005a00140a981332566014c592813f057a2c620a9c0af021e014408c815314b502be00f80ae821f007c01680af21d60464002805125660fe48fd82fd098a014c0ef40af805a04640a2819f0aa605d480682c3058d00b600f8051043204644f88205098e0014171810f0de6141428e8661234a033c9e2877d268a20c4419802d1fba1c3c59285790c0a02bc2008add08ca1aa44388877035d086600f811904621bcc282834b02fb53ac141842302fa509420389e4840b0ce408cc10f00a20cc4102821903420a3c52583990232095c05f428f866204641fc4219840a0dc4087833106b6001423e80a586620292102c00504320a3c16a833104090a3ea318219821e0cc40288219051e27849e38a4a851f141487690f3136108666628004814b1b0c2678ff70dc60d94052410f847e043c19c4153966e4acc807410f821e06ac0a9411985fe0bf43718f9725964542087c153000a0ba41bd811922ba2b54043810f05fa0a3c116868704310466165800505d2000c08a837b0676046216dc23f2596331c5df80df0d020a9a165d46302a508160018163053a176496592b1040a045214ed279091a1b8a0b1c4dd094a4b440b141b5887224743f8908082a706d40288153053a131c9d5883110663ca47ee9341228629ba14ec051036a0a720a9c153047e04da14ec6f3210a281a0dac23f036a0ce2141c88510fe2232118c4c7231106d6002823f21e24eac77c84bd017e1b0c7fb836507f100a632788b7268d001600180050052073c0018005005206d450e8051174a0d2c1188a7d0dea508a118c99f13361c620dac003000a00a40288ba50da206d48448a7c836b0014001805100522e941a586f521be225483a822b065208bc17581a506a21c92014c051000600140148231005201440018005174606d40018331160a1bcc4d089a32816221479487190467450c53f41b580a2000c0028029036a08c600f8b3c836b00a40018051000a287c3798ba306622c140b98a7f281622147948349054900a600280290506205400181a3803e2952014c00300520014141829d143629ec1cc8b9500060cc458086d10a260d344c986ef0a42437c8e288951f3a41d47ee81a304564d04a1282310466092c0da817f15222d8214ec00314f60d341988b01054a1e247ce93b516f101ce7dc8a4480530cc4141800500e6000c52290cb110a00a45774283800600140b9895923da007c0018fdd00522c7a0b9c331026d0016028800502e60a241418173000a2054133428380a205cc00282830513007c5a1428382e60014141801f1286251ca734283803e06ee87989ee82e70a0c0dd800500a20e6405f84bf05122e9c5428349027e34340b9811d088a20e45b2428983760e6405f8501097e118c14180050a3a0a7454086f5069a1b44854813f02da25943c4817308320ea440e843105122e4214ec399017e140425f86f521de23b447781ab06aa1b441a582d3239a4954448920914c210c485a4283a8c606ee0028331089a01440dd82830662113487789c1019e20cc7ce93b514d906ee0028331089a01440dd8283944a141c2638fa504e74ed45c141bb919602fc3618f9723d5026600f89ec80eb01d40139085136d01d64d884c70a9228fa018c29d13c1001600f827300ea001414190df113640d401883991df202fa018d0ef21e626fa002c3310a0a001486f834b112a226c7ce90750b8e3f7481a942500623ecc1cc811d017e12fc8c190d5080608ac0bf824b15e100c628290df112a3f74a1290751f3a0d2c19890f3045627741258ace800b0b2c7d98399023a))))) (q (q (q (ReplayFast.packedGroup 6 0x4c6c525861d0f36415426c8480806302fc0188ef910663e740be802721de408c4e04031897e4694379807514463be40f58177006101d637991a5097e009c87789bf1df201d40bbc83110660b7c3e48f9d1fba05da0bed3ff144905de002850705561df20b9c13302c5048e09986c31b523cd40da411f888610f458d40b5838606f40d74027804e00140cf8df680cf0d449074029a6ce2c0a013cdb10052009c35e8de700ce431c2838925019d01c679a83c280cf43cc067883520ae20cc2e388311ff2131c00f8b1d024a0d1409e881102ae0e2c5528065204a098481d8b18804f00a401394bb1b62141c00f89ed00ce20c47fc90df1bce27c2014c02900e2033c4198fdd10623fe426380271b620014283801f15c2047c37993c510ae46943be869f0e1e2c7408e84cf090602d4130411f803e048a05ac601015a14742038401053a2fdc633810508b64e52038c029004e36c4283801f00e22cfc8798b430dae0d5c4588489165a10f408f8b350d86251c4a18005016a07440a992e1279a06d205ac0d50592251c55180b51dea2c5a08fc6d7003e04f44a38943019e20d482b88331f3a131c092817910da055c05682e700ca0b140e88257044a08b42ea816480e3033c4198fdd1f3a20c43e484c7004e36c40028507003e1bcc9e288570efa1c3c056869f04ca047430084cf092e120c1c280710dae047c0e182eb297a0cb419d822f04ee075c373909b249e4c8208fc4c70efa0474067883301873f7442b869f037501c67fc851d003e09846398401053900a66d8801f13de00a457089f106961bcc283801f02f900a600f8db113de1bcc28389ed13de01c44f2870f08861dd2013c02915c2009a014c0c3003e36c40ac8db10051030e0138173003e36c40028507115227c437a80c313de1af43f082050e3a27a430c84bf20aa27941a58fb50da2224421f89e28187007c6d881590dea42144f24029819e20cc7ce88311ff2007c9da8260804f030c00f8db102b200a46d8801f1bce05dc0138b3f059e024a013c0cf10663e7400f8027023d05de36b88b1001e36c46f38357003e27b44f789e702ee0b3c06a84c5028253dc4f140af89de417a014c01f1b6200a40d48098805336c4125801f02b202bc014424b803e0564002852d00020864125809904ca2cfa125c01f04960aea10cc6c304321b8c965828c857727bc4f88f37285d0ace8ad90c30dc5092e811801f004e2cd2061c0c3003e36c40ac824b015f007c0578158849736c400f89ed005336c400f8de7005227c2091d0f31685030e6d8801f018627bc0ac801f019e20cc7ce811fa76a2c8a061c01f1b620564283811f055e030c06788331fba18d48ef40c39b62141c28e801f13da271c306940d0de6048c33d888d090e278c3ff882107e24c944f280c313cd047e08f8005003e36c40ac80cf106652840ac8635042e13fa08fc01f1b62056400289ef13da271c30682b30c5a3a5a049c0050a0e1bcc06788331fba1c3c7ce88310f92131c3be811d023e1a7c9e2851d003e06ec175832d0496024c49392ad08023cc414e87b3057e30d2155c2ab10ad00b644a8f9d20ea3f7401642ab85561a7c08e82b185d606ea0b2c1e305260592155cacf0de61c3c274832c8447088c581429d8a262b72147c0031dad0a360029240850700149944273800a425a131d36f061d09660028b06838b071412c4257800a192a11dc00517b1088e0028222846300141ba422b80064d820fbc0bf03ed086636a86b0840b001436341cf800a3ff20ddc005061106d6002830c835f0014183417b800a0c120b9c56d056105ae001944e82c7001499b415d800a31e2046c34b0119054e162878c82830a8c155412985a218da08bc005197d043e002814081531b6485f405780063b02020c00503ae0c34020826e805b1bbc00294bd1f12509419582eb0d3e18041178816800b02a40028333003e00b4001805721b22cc42868463066e056458f80b3276a1dec3c08f290ffa045c08785532286295208bd0db268e2cf41f8852117a9043e5948b1f0f7a043a054c00500ae4bc40018005066600b44ac801f00ae4364598850d08c60cdc0ac8b3d0a421bd458f80b3276a183c3bd87810312207c3fe8b2907e22f049928b1280af001402b90b7022e0014199802d0006007c59e86f50a42015c19b815903720464a028b29163e14449da83f30ef6207c2318b310d9202a208bc01f000a0ccc01680031626015c001802d000a0ccc00f89eb066e05640dc8119163e0a3465b8b3080af000c01680050666007c4f5812914aa045c1a4876700ad04a60028de7022f000c0028333005a256400f89eb066e056459e86f5163e4ed43bd8f291ff244e452a811716260354a018892822f00141998337003e05640168003276a1e043fe860f016627ac14684411662103c1c5912a821f045c404402d803e00b40028333066e056408790d902a643bc9788b3702522c920a9ca4f025207da09bd0d9166504a67e493b4821f00140168333066e056405789b321de27c4829833b120e0474863900f13d102be0678f17014900b60028333005a43642a982c3033e0514283878f10663e7439840a58a0e4ed40bd90c904c500b6016800506660cdc0ac80a5015e033c4198f9d276a00141999099164902be052802d000a0ccc84c89f0814b43cc00286bd005a) (ReplayFast.packedGroup 6 0x4b240f4809a82eb37d46c6824f1b89003e0078174819b003c0664165801e05920e4c00f0391080600782008493003c12442cb801e1e7a164c00f11f90b1e0078960858b003c29b40c9801e0322161c00f093500ce007803282a7003c0a94141801e0502160c00f20a90afe007882a857b003c51d42bb801e1b6a051c00f01450ace00792068557003c428429b801e43d2139c00f04e50a1e0078af28507003c9294277801e44fa13ac00f265909c6007864684db003c7ca4269801e4072132c00f210d098600785f684bf003c77f425d801e15ba011c00f004506c616981a9836206a20d5c1ab04b300146fb4245815e0a04691423d803e293a118c3c10bbd00860108dd0814b0cec01680a500cd08ae1608f5f0b8907a60018faa8343188c03341599b7e365c1238d1c82370b140334119838206f420991cb00cd045e1388e2300cd044e0168afd00cd043e1468259299a076a075c00f0e3a527c28b84d50b5100761648066801f003c016801d17d2159c2ad862b247603ac11e80c081d70b4c007c01f01d6254c08c83f517d224fc4978443004e236400787c481d7007c4a9810f0232252c4a380271f722362060c0050181003ea1c800e8183091413a8066817f097c81c40af84ee48bc033409388b65082033c22b0126007c0ac80671232001405780bf089902be87080af074a026a05fc513012608ac05f8b0521be064c44a82eb03d102be1c28cd50635024e00f815902fa00c4267846900ce0e1404986bb0a320014240931b19aa02bc05a84b11e7e4152033c01f02b2019c05f80312256030205fc005003e05641158073089a026c7bf80bf0a1a246448d80eb0d3e4054446880112b620bc4ed40eb9efe001497786e302264b2c08d8859050501ce00286bd0565019e115801f02b2019c0188b0501d611f40d0807281d7019c05f801f02b200c41158b05000a2464075844d0a1a437c44a8def1f3a3f742f28475202903ae98d90e10d7a2fac54a80eb050e527c91f811680e7205452240678456133c895823104ba2c143618483026a113411580730456246448d801f00ce056212ed12b003e03040ac4231a256007c0ac8093003e05640d2912b089a08c4115c22b04ba12646b986c31a25097651e822b26161a7c8a9811d096508ae00f822b000637da11dc0c121b200c2118ca451f722c12115d45902b102fe05f801f02b1082600f8b1e823f007c08f4205803e24f20bbc01f11f105b67768ea91de619d47784021804236fa052cd97290209046df40558c1a19ea028cedb00aa3912020cd971c1e094c68e403b89920c42016c02d006e00ec052804108d62e946d8805080830294002803b005a00dc16f8231196a146c235804102ee001401d94c3041102960168037018100ee01681b1045500b616f802d066a02941ba816d0d7a097401d937482db00b498982df066a0dd419d9301034a029413282610d7a4c6c12e823b0e3e189430e80bf02da081453f8a3314d2148437a813d063e08cc3b98fea840b148c10282a50dea1e2411992bd156d05b698989bd117a287c50090a920aa1bd43c48481101e05b42518a0b0c664c32132c1b126010986016803104bb1b2405a8519066a4c6c89584cf0c4a0e142d4402d800a0dcc01642338b8e3e740bc93fb068906060c082a4805b030497f81b1005a29f424a848a805b030497f81b1092a255c16f8233177200b2119c25d110a3ca4119425d96fa47845d1424b8c661caa113c4410b761e9a10cc6390839082631d89bc840b287c95e8ac883d707ac1524185830a003c2278bee821f15b408741f18b9e509a0f1cbc7187208246304129902a2e8a058c36f1bed01061708ff70bb2074435981291a2a089c347829b03c6186c05886588077074442c80410076229a08dc1b5023606ba0f5c13b0f16415c10a41e99f3a3f7442b869f20fe06ea0d4c00306f900b601690de82ef03044af41758c3a3bfc82a942c826705d409994730d4905d60998cd303d23372099cce728e638ca091c13309a21b0c09181751e3e12e47b74175aa1606d2087c00f01b205da067c40707fa354a060c0311efe024a015c70b0d3e047401584828127141c04980c121de2e0c4d589ad0692450c09f87891e520af47ce883116ca4ed429a844d0862110c16f810f174d03060498027150a29b4283800521e6108c4e08443196a0302049c0930062009c29680050d863fdc04d8eb31bee1b8c08a80ff25623a640f88e688127024c87780310352033c0ba41a9a78e024a0baca23175e281a049c0930062009c29680050d863fdc04d8eb30dc6245410c92b126860b8473481f10ae5024e01886c3012606a4067c1ab02e9024e37980270a0e131c067877d106220cc08e87c91f3a3f740dd870f05d6097419684ad150609a416f80928353009c308417d9efe00c20bbc55b085d044e01e803b0369043e7ff85d7113103060608a8080eb070c0de810e806301d401880bf267a001465a8037004e3be44188ff921be270c8d28a84806300c408980bf262645bc05f9023000a009c4e08495004e007c16c40a583564c0203ad16f017d00c6018800500ea43843ef91a70db206ac136407580ea02fc8b780bf097e009c5428a830a9229ba03ac8cb017d00c6018823b017e009c4658ef9106220cc7948f9d0b8e2f9c0528345228623cc00290e1234e)) (q (ReplayFast.packedGroup 6 0x9f4109855503b50bde002923085cb0014923420f800a083a16ac15d17950b360028ed0856700146f940a5800a029200bc005002d05d6002817480a3001402842a3800a1ada000c00500010a1e002950e835700140d54241859a08b2112c1050069074e6df8d970482374209cc0270051000e0018517027106ae16a8e98832f4ad400f802706962cf20bec4ef032d054e5148aa520da2a7a04fc6b50d8a0972033c0d500ce00141ab8de715c2194c16782a3091205041468559013e054c11b82930566089204fc1ab022e090c04f817c80cf001436b805b037a07540e981d1050e019c1ab8ae10cba0b3c0a091d529ee117c0e282e50c6a3b3210dc21b25d1048e14c812285df009c4f542e588be071475642d584a20b4e0028d4684a30944162c0051db50aee00f8a9e852f06f40e0811684fb084c957420580e6279c21b89e483f7007c31a40cd819a4d2c01141cb8a52163415d830c830f03341c7413985de1c82087c4dd058902a600481da8147009c54f405b814606c402d40a38d86072a02dc2f709aa216c249891303f6000c02d8243022e028c2768f8b052e4402051c4d51e4203ec29d405b8b0e135442d81cb021e14a42ca80a3067608141178297220221d416384ed0dda51e4a3b80a90272016c6ff8186840b072c2ca84d503f6043c36b85290d6625fc374910110ea0b1c2e78f6709da0a9c79080ef0a75016e02d823c83f7135410281fb0a7508160828f2103f713b436e41a98bf217b408b410f90b6135400181bd0382043c2498913015e045c07c890a821f07040de885b09aa000c249810f1226045a087c00309aa216c249810f003e24a40898205038206f4006855d0dae244c1d194fd03f602bc49a860b08820e3407e8ee68227007c4a1410f8ac61b5c17286e4814b184c76d409b868e1d5a017c005005d00de0028c74805b044c0168329021e044c016809b006e0dc40524113813600dc0028112806f17cca4f802d291600dc137410f821e06a4002809b249a09f4169837884fb00b413e92468353001483b410f800a0df416a802d000a026c57e802d000a09e404d80a5821e48d204dc09b01e603d4002837c81370014052895105ca06a404d40a59eea00b40528331800a2fc2052c00501f20292194c2d504f10296052837681b70ef406d8428856b0ad468040478b22011c0ed4325817a0d8a190c3a908590c7628194c0863704fc18d42d1816a0b4201dc13d007507a68e581e88387070c34d825c859715641654153800a054a100c22304010926002824886370c6c27285088637148436887f7269d090e691824286330a5c348431788a2193c06c831686030c0412d4317885a10ac251919486271d0c69542ab9a3a383c1288dd0847f1af40da408f8782023a11dc5270849087600f8027164a43bc11e402b9fba110c305802a832b1934155417d8bf2087209bc591035504a614d819482470a5c16440b1803e009c59d40ab846e02aa04cd3d104dd01ce04c80b1005a01cc001890d0fa2285450182790cf227dc059838d1a86459c763407380e6288c0be8028816301cc511801f262627b2039c7270061017636a86d904da097c391403180ba02c42838031005a01cc09181291446480c4198f9d276a2e02094c34f20da3ee448390c91441048e039805d016200c429690d9024501ce02e80b1004e01cc11d89be80e70174058802721e62a0a02ec01f025201cc52b823f00ba41b41a7900f026e27b211fc01f00e6295c094823f1f42226a11fc129003e2cfc37780731fe2295a039c02700b9019e11f8072805b00b4033407180e2019a100c20100cd0c4611f92c8861f08fc394425784ae019a186c23f0bd50c2e3bf8066806700cc033415382a6019a184c23f1ed50c1e11f83be803708fc00d4011847e0042182c23f1779029e11f80a6860308fc26f42ffa662019a17ec23f2a3d0bee11f854c85eb08fc27e42ef847e17ea176c23f26e509d613a806685d34c6403342e7847e4b2a171c23f25ad0b868e8806685bf08fc3cb425f84be019a16ec61d00cd075e0eb806684b7096c03342398472019a11bc23700cd07460e8806683b708fc0ed42db8c36019a166c2dd00cd09e611f862c84df08fc31740bb847e02ea121c27900cd088e3128066840f188403341d983b2019a0f4c26f00cd06ae11f8628816f02dc03340b98172019a0d2c0030d7a03aa007c5150996000c86386bb22562f7c0d281e90e3a012437f8f6d001e0e6a0d2c00319aa1b1498540978a622a2c0334077803e2cca02ec01f016200a45a08077167e290402e407796423ee452b80d71656144c377852100060fcc06a90df03260d2c44a82ef20ea3f7440e80770656474c80a876f17a6025c49941818eca226c3964129803e2d02058c1b100532564016806703022e8400286f3005229ec1a49143040e02c43c48243198100a64ac802d000a04a40d28028825325641a88a7b06a604a20c0c2db174624240c0835112b106064ac802d04460b6c5d18a7b069e2564016806716f202cc0c080051a75060653d8b790a2225640168067016600140d58a1b059a060408e8125172a1b24242877927e90b3616d834f1745043e166810e85b74c4c4ac4123805a048c0188ba31f722e8216cd4cf00450b4616086e6821f1af4016931b0b220b4437e810e85a3001498d8591005a) (ReplayFast.packedGroup 6 0x1ce36b927903923bda038c37900e609ac1a2803100b613744898001014a022403f825901e603fc038440d90623ca4810437984d60d14018805b0de6053c29181830a1e00a40d99335098e50541bc88311066207c7ce93a68817007c0e54345803e0d12204c01f03e1056687d8896805b00b40ac4197805a065a14ac02d05290bbe01682ee83f700b40fd4205805a0812089c02d02250a260168288847b00b411e41a3805a068a03bc02d00ed047e016811e843b00b410e4209805a0822029c02d00a509ae016826a850b00b41424267805a099a10bc02d042d101e01692b480db00b403640c5805a0312200c02d0ed90ff60168708867f00b419f43f9805a235a1efc02d11a50ec60168930875700b446a439d805a24e20d9c02d03650d660168b2486a700b458d4351805a293a1a2c02d16410cf60168b1e864b00b4593430f805a2cba178c02d13cd0aee0168a50854b00b4594428d805a2cda139c02d13d109260168b30848300b449a422d805a2cb2115c02d167508a60168b34841f00b459141f1805a27920efc02d13dd075601689f0839700b452b41c5805a294a0dfc02d14b506e601689b2835f00b41ac41a5805a2cf20c2c1bf037a20fc114800e82a7054c015417f846e03020bbc02d004e2cf20b3c0890055059610783e90055054e7058e05078e38020a0c2a503d61e241e485c70689031e0638437076104de8b0831c81a7034c420921a81a7374470280fd1a39028e016843b08662c82026c05b15c20132033c1d10459013600f802d027200ac06985bb0146379c058817703720d5c033804d0e021cd2026c6d706ae03541678067009a22d40a0815302c9034e0168137001e034c18f816705dd04de0168de7016200ac09c889f038a05dc28981b9025a0eac1ab817f0c1a0b1430b830f0c661cd427684f309f61c0c0e58137051905fe6f380b10a260d5c379811b030a221444687c90f0605fc06a814082ff07440d781b505d60474196817f045e02b412b41859bce02c409c91e106fd05de262854906fd054e0ea828c825b00b41a8411583a2095c0f881b504720922075c60b058902d635e80b501d500ae00f802d005624a40d2812d005a04545268d51005504b60168b170056016c58c8b1517562c3208ac02d162e00b4015805b1f722c62015c115005a0d4c0ef89290056065458c8fb904e62c5a015c02d13c600ac1a991a103bd04560968f29022904b60168831162a00ac28381b10a69045601683532286077a02fc5d903a20902015c02d003e2c4a007c01f005a00ac4e3800f014628a415d817700be06544b4812d10623ca408a914d20a504560168aa3001e028c08a412d805a0c7454c405f805a2a9401589c7001e028c51482bb02ee0cf49738fb9263e086c319900f1546131454e82f12256431c54b8969073a04b40c2811e805700b400782bb014628a4858833b0056017c32e949480bf00b40a9402b805a003c15d8a9b005610f45508431014628a416b8325005a003c051814f03660aec283805f021900ae016800f0576028c5148a9b17660cec0158a9715321584319949525cd00ae016800f014628a415d8a2710623ca488780bd106a415c41987fb1f3a141c0a781b30276131c26c822b12d20fe454c83f3180e00741fe80ad020e01941ef821502ae2a74015912b15450ff6016928902f246ac08e8a9d218e2a8a1fcc02d001e028c0a781b3069908ae1e0866105ae116c2eb8e0304563722007c02d003e0fe40078fbb138d003e016801f07f2145c0078af71541003e016801f15320fe428b81770cc22b4c007947908a62a7454b905b15350fe6016801f15462a641fc83fd21c50fe601683f9003e1164229845d152e2a6c6ee896887fb00b41fc801f1546069c7dc8a2887f300b400f805b15490fde343839a807b00e401e8242816300b40584353805a0d4a1fac0e103a50e6e1cd833507920b321f5c67f01810016016800486ff00b4013820882d303e412c4143828604ac0b441b1805a007c9fb402d836200b2193c323049f0ccc127837e800b001419343e3800a16021f0c00526210a5e0028296835300140d4424d800a09321eec005121d07be00281ee87a300142bb43cf800a1ec2170c00505c10176002805c848b001412240eb800a03aa08cc005023105460028150804b001401243cd800a2bf204bc005012d0f2e0029348878b00147154243800a090a1e1c00519a90efe002924283d300140f443b1800a319a1d7c0051a810eb60028e66874b001469e43a3800a35821cdc0051d910e5e0028e7a872300147484389800a3b121c3c0051cc90e1600287228707001438e4381800a35121bfc0051c890df60028e4286f7001471d40af800a02ba08bc005022d0de60028bf686ef00146394375800a3a521b9c0051d5d0dc60028e5686df001469f436d800a356a1b5c0051b410da60028e5e86cf001465e4365800a358a1b1c0051ab10d860028e7686bf0014744435b800a39a21aac0051acd093e12782c481a70014759402d800a00b40694353804e2c4a0acc1b302b10d4600f802716510ad600282b483db00140f6434d800a37c21a0c00524690cf63958aa48673001476e4337800a2fe2191c0050646491a19ac00519ed0cce0028e9880e3001403883ac8653195c0ed430d8836233213ec3c9080a374ca304213807a))) (q (q (ReplayFast.packedGroup 6 0xac00f81cd0452130423180d704ce026c144852101b24444214863307521b4409f818081530294135809b00ed029618b82850b26007c107802b08661174166409b80b6007c05882670456026c8d081de813702949918285003e016c11585070226026c79488310a6a10f40ca80288137016c04d40a58056007c02d809d8456141c262878f10623ca404dc0b12286099a03bc2890c7201dc0d3809080ef0a2400f807703be135c107809b028a03540a6853d0676116492d802a8137007c10784d705121b44133806d28ea108489d802b017a0ea422c80890392042203bc07705110246395826680ef007c37a90df0956225401593af041e203c114406f8472002a028c1f503f205441ba404f85ae0fac1534049850a01242638505076242c419d8271243e0c3a024c4c7081a4eaa023c6bd0706011630f81a105ae0c9c02283cd22c60042022d16312a1010626d802a806f0ef49b8401b834a0d2ca26401983b2081c08b4011860202a412d400b8352002c2b4855f0aae0b1a005c1a90ad207a4005801101a20cc413a4011802200a400c800b022e17c40d485690abe155c0f4800f003600dc2ef9325066209d408f92b919f63a940ff8e4e8037006c0088029003200de0d4816c8037004400c800b035215a42af855703d2177c26a801b04ea02e495c83b909323f5200dc01100320d7c08b40118352157c0f4811705b6004400d81e507ea0a9a00dc0190352176434a401983d2045c07b801900060b6a00cc5650ad2157c00c81e901f6045c0e9825e803306a40f480e5054e03dc07d8117001615a413c827503c2006a005c11703d215a40248029001600640d4804709de010401b81af080e0aa407280e101b2438c02240378016004c0a480370001011e23781170bde17c402381af0a5647c2023c11703d201240d482a901ca038406c80d5080e011a024c30505b5011e0148541008b047c77040418ad2037c07982a9025206ba01bc0d5034e029200dd3a3001d005e25b84a705be0b9c1f240098a02441a001c00302d2005a001c01b066a000c4ae803700820b4c022800906f60d8c024804702ca0efc2c2831507c610141e48091009e106c186875f0ec61f8c3a8880d072a0e4c03784470afe208a023c00300920b4c02380168093000c00b80410be60b3c13d8051001d00260048041009217cc001801704f6014617e81ec80930b4c12383350092080c1b0404985a60cd40228003056a091c00d83970b06257400b827d077e011e0829518808b000c00b827f0681010619a801b0006005c16280450082231416280af008e0d0c3f1880b0792100c22480488083000c0208016808f09fc1ee4045874a094c1bd40378006014400d8045002d000e00d8017000600dc022c68b0d12059201bc2d30006011419a803700ee011c00b8335008a000c01b8077013613641af800080ef006c00b816501e20e8c1b285ff06d900de19a80450036005c01b8165020a02741b58795056500de0018037008f005c2c8821f05320d7201bc0170006057410f804700ee02f42c88045006e006c08482a105fa09e41ae82ad05222b4c3a78f3f22b20a5203bc0030b22095400b4003866a011400d8003002e0b140b2807701760e941c38795071102ee08280bb056617fc1b540bb86260eba050c4590055027600d8165002e01de08282d88013027400b400385460b1402280170502000c34682d306b60ce416685bd01da0d52001c58b002e087c0ed800905460b14000800303f5011600b827b008a089403b4099867e08f203bc0170422006c0b2858b0651011600b82110b22076c00382d7068e079200dc01705ae006c00b80290132011407e80f9000218c403b83a7058a0f1414083d10cde07ba024c2810091026600b80bb0052006c1628017048a012433288c50083041402040498702094c1be401b8142006c04c8049218d026604c80a105220ccc7b640bb859e0b7a050c09904f10276167800e8037026400d858f26f6005c12a834081330b5c00b401b802e1f6c00d80990d161a2446f409984f20a44199401ba5ca11a43ed80450b1e005c25783b705ae09e4176829104da0c2200bc1f3002e0d1402287db0b1e4b94266801b0176027405082d506ce0b8c25783b707b202645e5826e85ab09e41a3826d05a90b8e0f98017068a1f6c97284cd06ce248446f82e306450d9e0f98017068a116c3ed4345868a0d9c000411f823e082421b801f05490d9e1a2801703e60d9c07d8fe104f10d9e26a8017068a0d7e6cd8278868b005c09c8093812600aa00bc1f3064e492c00b41f383e606aa14cc45900010a4628b800084df2184137409989da17bc136809883e70f340f9924d05c907ce0f9829108b600ac1938f3502710a4608582990d2907ce19a85f306be00ac1a2810b052207ca199d479000107ce2c285f32916176c199835b03e6003a1a2c58506890d7e1af83c11e6a0c8a1afc5850be604e4a4543458d0e522a16cc97906cd03b6076825880e3090c2c6807082a305441d6420b853602920e5c401039507e610581f906e107d61b9835f03ea0da20e4c631271d04e61fb83ce814b06dc16c40778c624dea038c24326ca07a2026c3b5005500c6269802a805301340189053067601c40148031009a1bec1ab840b201e073c03b407180b600c2026c03100e2102c026947b0271) (ReplayFast.packedGroup 6 0x5e00b80a70042068a031c591062100861bf80b305a5005e032801700da144c05381a3003e0084007801d01aa09640808067027a0c7c0418063024a092426786c309060dfc81f838b09d61bcc04f80bd08520a9428f80c707e600a4570817721be023444a8771103a121c0ad409f80ca053c047829f01b60a92041c01d00da020c01e803b0c021dcc7ee91de80cf0084032811d00c7003c00b806d063e485c0aa402180ca029c0d1801f073a0354040808b00f6132401080f3016e082a010c01f014e068c09e801700da144c1ce80630042006c164835702ee064c81481d105d604740bd4063803e0e740db8023003708dc12b4017814e068c6f3801f014e068c0bb8067001e005c03280d3003e047409290c70491005e033800f003e029c0d1817706fe018c00b801a80c7144400f804700521bd4895824908c6089c36780a9017e0a9200dc0a7034602d41bf851100220e2c04f81e9046e053c05a801f014e068c033800f06fe14441c5809f01fa05dc06a839d027a0c7c86f83ef112e092482b905d0a3200ec00d82c3017607740a58062813f019c007801f014e068c0bb80ad027a0c7c86f83ef112a09247ce93fd218d019e00f80a7034600440e88177013e08fc86f88950dea14841bf8233049204d400880672255027e0838011003e02d405381a303a201bc0bb86f50a4203541ce808b00f6020407981010042095c12180e5045e08dc07a8029032e0dfc25590df054a22542169075046612d41dd832f0492027c17580f0820f007c05381a3002207440bb813d21be225444b8f9d20ae041c032808b0992055c08e823e820f029c0d1801f01aa004405a839d020e02b405c80b702f204a412484fb039d034e18f815921bd02d6008801c814f053c0c18004809302d415d804380b60c3c0218029034e3f841168bab06a5010e0248047045a0ec40ca87e5025a010c15d40498762029c024845d06a600b424c839f0649012602382a5025a012415d40b580b602d41878fb9045900b616b84d5005a02c434b86950bda192413486e1093e034c16041138b4e08c2069c58f01a503462c28230817f013405f80d0807f00fc06b41119fc20404569410981b20422071c0e3058900ce28b803302d5015e0d780568213013405f842c820b069c7b94067a24e019a081c1a701aa02e408340678236019a02ac50500a902be05784ba81fb042c08880d5036503e606c810a805700ac1d380d081ef046c08a40f58382048a078c0110401002625f800881db00440fd40e980220c2a072c01105c1038e008827881c3004416e40df8022088a06bc3c1074100ae1f6802a81a70f9401540d187ce00aa05fc44f0055020e041802a817b0f6c01540bb87ae00aa058c5d70055022e045802a815f0ee401540a989b200aa053c01f05e1029600f8358813b007c0ea409b803e0f7a048c01f07f102262b282ca80bb1bcc1ff404b80220172019c277002200cc1e54043803e3ee4187403586fe08f2016c4570055005e9bd86bb26f6012c2cb922b27f200b479a81bd00220be400b838500ba173410040179e6a00b42cb81bd002d00b69bd8f35099a012c2cb922b037a004435d805d0dcd004600880bb005a026a010c18d0085005e2e6826c8023005c01a8017002200b49258174802f004400180f7007202fc00b859112a2022c01682e724e2054a00bc02d0661004601682ab005a057419b80210be602242c8802d0232005c05380110dfa1c5415f4089805a0932021c18f03220982016c003005a029407f834c805b0b5c016843100522b4c054402d805a005c0218f22805b005c016804381fe000a016c2d70052047c2188043223e3c4427c82810516066404880f5011200b441e82868123447c27b84f1076a149c08482f50e9d010e16b802901b2047a00bc4eb0a2e027400b82d70052047c99280a8802f010c28c80af26f6027404880b1002e00ac05e83c7074a09441c840bd86ea09441d74017813a02bc0218091000613ac28b80b10556039c060843109de022c04480170366447c0ce811f063200a2058c043015e000c92580f30069024605782e70005010e0578591013a145c2758043016202441e640b188620b5c17d8029023e220c0544043815e164404e851709d6010c1838047086200a418a842b023d02be04e851709d602c405780bd01f20c8a05ec34105ca09fc16b8029023e447c05440af813a145c27580af049d02ee0798002816302c40ba832301630274218851709d602c416b8029023e02a4441911f05f60a8407483c307d102c604e851709d602be21882d70052047c0548883223e038c12240a9805606c42208208813b0b3404e80a58206000a04ec09d014a02b40d540a5859a027405687170006029441e8591079a0c447fb924c814b040c172409d813a000c07b82cc813b026c15780d2813706ac1e682e50123011c92640778dae06547929279037a07f4007404980920bc2036c01f00da02c4133822b01360a2403b8285043610d4107407780da026c14480b104ce036403b802b04964e0a03bc01f013a01b604d80a504d601dc03680a901b23c3c275863301360a24a2980908153112c036407780ee0a12036c02b003e01b40ef84c901520a1406b826708a6026c14480d90e560c6c319832080db007c054828501ae026c03680a9050a114c0d693ad09d6)) (q (ReplayFast.packedGroup 6 0xd3c0a04021801e000c0e882cf0002114c00b801f00420ae420381af1d3500863db85fd038e101c0d78e46803700a4000801f05e2377402d81d48033007c1a88409041a016200bc01b0042005c000801d01aa0a5c00c40218036005c00e8021016e05fa010c00108ba00a400d8017034e0284229801d052e00940cd80d5036e007c011802106a60d6437a84ab004e07c2010c001034e006c22e802901d60082012c01d017200f4082401b8002006c0d38fe107fa01b422e802900b6114c00f80430862180400b80250de61c3c062888508c63fe40c490df06b1009600e845d099614549e8802526162114364806f0c4d009600e80a111d2098c08140219fc201b200cc4d50031006e00081a721c500660d3810d0a7a02dc05c829a802f00040d3943f001703b4071400980b60002002c2d7000202c40c2802c80030014004800b0002014a004c005003e05dc000c001002e01b40c990df05d6030c44a4005800a000400c83570011006600280010016005c03686f302c60654014802108c6068c048809b05e6147425f8ef90efa50549a28831106620d409381210c0e180c34f86a10f920a747ce81bb159e0bac04a82350659002e000801700da245c8a183490d3e1e2455c81ba8013058c0394001823a001400081310256057400f839d000a002c020801700da17943bd8f291ff2450c86f81a302ee05141ab82bd0dae032427a80828003008408e80090716002c00281670126001400581670001002e00d80211df220cc7ce801700da002c0568ace8017006c01b800b005211140028259003200940238087006a095a012c01b006e002c01484450042130477c88330b8e1434002807504b2006441b886b09ba003c2dd802f0286013c01a80c103d218042c886770c6600e48a881470046032c0858025054d00e6005800506061b8c77b86d9046100d600284dd0286006c01b800b0052111401084c11df220cc2e3850d00ea096400c801700da08dc0118147114a1df2017c01b006e002c01484450042130477c88330b8e1434002807504b200640ae88351dfa1374032815f00f201fc07383d307aa01841d4838d09761b5c01a4019802e01b400280030c1a03cc0438101058a018c17b400b803600dc0108ef91066171c00284dd098214340ae807504b200e4007801902be0584079804b001600bc2aa83111775012e00d800504b200640798161006e008477c88310f92130400b806d0de650549a286010d3e0ba40dd40198042130401c800f00363be441985c70a1a001403a803700ee137400181430032013c011814722a2047481d8034803308dc05b801901820b6c0874039800a021c001805e806f005c03680550009006e00d801d00360b5c014801700da1834071401b84b2001400f839d0036003c0258161006e002c2aa8311064d002e00582e704260142005c1b5049e09a42f9800a806f005c00284dd003e01b40ae801b001e0964025815f006e0e7401c81d701ce03cc030807d033e068c0ec8fb9034a065436b823109761d24028407d8b5616c4028406188de13c427a80ab004500e60b0815f001e057426e81b502f601bc36081c3177611bc01c8023046e02dc0f4403982c200e4017404b8036003c001804b009f075c328404b800a137400f8143000600dc00d800f073a008c11b80b7019607a4060810b03b2012c012c0250d0e16b4118404b91b60a9c0278112806f00dc03c8004806f00140a3801b001e096400f801700da057426e803700c2067c0d18fb9034a1b5c0f184ba806f001400f8021028e454408e801b001e00dc46d82a50b6e190c19e401b800a011c00d807d03c2000c17f4047800a04c40428003017203da00dc005008e021c001801a808f001400f839d09ba008c0438142804f051c03c8f08802f005c9788004802f005c01a80470052005c22180211df220c479480270096450c029404b804214342114017800a00842868463003e0e740d2852109ba011c35e802901d220540d181450dea437c44a881d07e20cf43678017054a13bc27a817102de05f401180cd01be036c025823a802f001401480210a1a118c00f86cf054a03740cf8ed4800b005c00f80048043005c00f8021000b0bbc0024021803e00841cc82488107051c05740679f7201b2010c4dd0041015615782cf05ae00740078029000601540b34021804e007c0108059038a0904877828d032a04dc01440218a0e05cc0338195008e01b437980830bca2b3c08e80ad006a023441888330f923f7442b94190d3e1804010408d8a3a4eac29a8487019d00d601a90ef0149020e023806d0de6141c013851d0ef63e743c28f291066223c9d585352832121c14e83fb006a026484840678052019c03682b7218e04748348f9d10660c7410e40678052141c0338f9d1066248c29a831d023e087432e810880cf1bcc01485070bca2b3c08e80ad0106019c241847f0d3e13ac386888d206a14d418e8431023e087406c91208107141c3c48f291fba20c4a0689230a6a10c408f801d02ce03e2033c6f30e0e00a42838067058a504c387858f098a223492f90350a6a042408f40678e0e009c00f91430395008616b80c1045e0ac41964017829e005c0138004802f005c001801d0042003c0128335000201ac0584021802e008200dc0b700350086001805f0001005e00b80f304b1) (q (ReplayFast.packedGroup 5 0x102402c80990ecd003628f870f059a0ddc19c8885082e207a003c00b001e081c16d801d000e000412c81ad03ce003422e86950c922f6c13486d51b31003600a800d011e0612007c00100b6002c00e80070012105412c8017001e01b40708ad3022203bc20381af19f23a7c11081ff249a392a007c0290002001c004841504b206b400786eb0fea1d1c01d400b800e002420a800104b206b400f83e100da002c051800f00d60b340808334801f007c00d81f08017007414b800704b2000422e8be50d261914007824301e6002a007c1d904ba1354044400b822e0a4c0994007801e074408d8009000209640d68017000e0194079810100f6020408c824303d2180411b800b0316004c28b806d0de61c3c00c83770765004e88a80008017132c28a93d104ca23a48a94007801e074408d80010026008400380b7017251bc00540078002046c0e8811903d208dc0058007026a0a0c9ed86ad00e1008630081d10236000400b8021023207a4117802300da00cc20380568047005c0c580010de61c3c44287c90656016c203402182360744037825901f64b940008ad302ca04e4a6a4013801e074408d800104b2090c14b80fb016e02e400580d70735002e00588e922a62b6c132400b8a2a132c365846126ba0a0a004c00104b206b400f800b05e2114c569800104b206b400f800b0012027400b80670371002e0008017003e002400985150042114c18b80290016008c1d58351004a02dc56986c3058601b498580db26d203aa012c01d01b2114c08584cb0a2a3cb418b8ad30d8635cc04b930b025e076492781870caa0b42005c001062e002a011c00108a60004569806d0a2635cc08e8017080e2192010c001003e0122009c001003e012400480170002007c229831701b200a401081e70026000c00e810b015a02e4012806b19f611041a88059042e2f5a009c0d90002114c0098031009a4654214401384b203fc079811900ca079c00083170052036422981ad002e16ec005803f004e023c009838f0c66196c011860104860764118828e8047007c011802b0cee04ec433886f21961ddc0174027807e000418b800b005216ec2648065002e007c0eb803d03d2008c015813b004e10b41d483d30fd61fd48658747005f0854146402783ce196c14980d111b90086000831708a60024007802100ca02040458029002e035c011802b080e009a015c01f03ee3ba41a840278002007c0f5828d15a6019a011c01f0045008600782cf00020c5c01480d908a6002400b801f0216000c05c80250042008c67d402580620134015402180020c5c0148009002e007c0348021004711041a8805906b2) (ReplayFast.packedGroup 3 0x800301421264000800301422b4c036805b000e002400b801f000a00a400581bf0f8e0d42005c00104b206b4004805b00060284569806d000e001400580290a3e007c7dc80a500ba0a32005c0290316105400f81f104e6027410283f308c61bbc10c4007800600040508ad3002e096400081ad001201b407f80f30232000c050805b005a00a40638012800700240008259035a005c00f80070022000c1fe806501e6040400583510812006409d84c9099614547969029023a454c2f088e8801702cc219836e800f002c300800f008a01b41fe80070cfa000422e80090de60032009c01f06a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32812 : (runProg 6 (evenMask 217) (s32812,get4 s32812 0) p32812).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2071 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3950 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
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
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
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
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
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
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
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
  have Z5899 := (m.poolC false [18] [40, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 29] [40] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6301 := (m.poolC false [17, 23] [40] 0 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [40] 0 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6509 := (m.poolC false [24, 39] [40] 0 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6537 := (m.poolC false [27, 30] [40] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6613 := (m.poolC false [30, 53] [40] 0 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6637 := (m.poolC false [33, 53] [40] 0 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 53] [40] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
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
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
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
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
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
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h14 h16 h27 h29 h30 h64 h72 h78 h87 h90 h91 h92 h93 h102 h124 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s32812 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3680,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1002,(R Z5031 u102 102),Z1002,Z1002⟩,⟨Z1953,Z6301,Z1953,Z1953⟩,⟨Z2734,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2734,Z2734⟩⟩,⟨⟨(R u72 Z179 72),Z3866,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u87 Z1178 87),Z5308,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2204,Z6618,Z2204,Z2204⟩,⟨Z2870,(R Z7601 u30 30),Z2870,Z2870⟩⟩,⟨⟨(R u72 Z397 72),Z4296,(R u72 Z397 72),(R u72 Z397 72)⟩,⟨(R u90 Z1352 90),Z5499,(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R u45 Z2330 45),(R Z6892 u30 30),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u109 Z3143 109)⟩,⟨⟨(R (R (R u14 Z697 14) u16 16) u30 30),Z4678,(R (R (R u14 Z697 14) u16 16) u30 30),(R (R (R u14 Z697 14) u16 16) u30 30)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5834 u102 102),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2531 49),Z7279,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3721,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1031,Z5052,Z1031,Z1031⟩,⟨Z2020,Z6374,Z2020,Z2020⟩,⟨Z2773,Z7411,Z2773,Z2773⟩⟩,⟨⟨(R u65 Z227 65),Z4054,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1194 87),Z5378,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u107 Z2227 107),Z6702,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2952,Z7667,Z2952,Z2952⟩⟩,⟨⟨(R u14 Z466 14),Z4362,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1430,(R Z5764 u102 102),Z1430,Z1430⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6934,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R Z3208 u128 128)⟩,⟨⟨Z809,Z4706,Z809,Z809⟩,⟨(R Z1779 u102 102),Z5864,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u49 Z2590 49),(R (R Z7311 u16 16) u30 30),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3767,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1096,Z5215,Z1096,Z1096⟩,⟨Z2061,Z6506,Z2061,Z2061⟩,⟨(R Z2810 u23 23),(R Z7457 u30 30),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z318,Z4106,Z318,Z318⟩,⟨(R (R Z1226 u8 8) u23 23),Z5403,(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,⟨(R u43 Z2244 43),(R Z6774 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u124 (R u90 Z2987 90) 124),(R (R (R Z7775 u30 30) u64 64) u128 128),(R u124 (R u90 Z2987 90) 124),(R u124 (R u90 Z2987 90) 124)⟩⟩,⟨⟨(R u43 (R u27 Z532 27) 43),Z4581,(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨(R u29 Z1576 29),Z5785,(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R Z2485 u128 128),(R Z7004 u30 30),(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3322⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4935,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1837,Z6014,Z1837,Z1837⟩,⟨Z2651,(R Z7332 u16 16),Z2651,Z2651⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3818,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1132,Z5283,Z1132,Z1132⟩,⟨Z2102,(R (R (R Z6566 u64 64) u92 92) u128 128),Z2102,Z2102⟩,⟨Z2840,(R Z7526 u92 92),Z2840,Z2840⟩⟩,⟨⟨(R u72 Z381 72),Z4230,(R u72 Z381 72),(R u72 Z381 72)⟩,⟨Z1242,Z5475,Z1242,Z1242⟩,⟨(R u45 Z2300 45),(R Z6819 u92 92),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R u124 Z3099 124) u128 128),(R (R Z7807 u64 64) u128 128),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨Z602,(R Z4628 u102 102),Z602,Z602⟩,⟨(R (R Z1647 u30 30) u64 64),Z5807,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u113 Z2513 113),(R Z7138 u30 30),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3388⟩,⟨⟨(R u87 Z968 87),Z4965,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1879,Z6186,Z1879,Z1879⟩,⟨Z2681,(R (R Z7354 u16 16) u92 92),Z2681,Z2681⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3686,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1006,Z5036,Z1006,Z1006⟩,⟨Z1962,Z6318,Z1962,Z1962⟩,⟨Z2746,(R Z7390 u16 16),Z2746,Z2746⟩⟩,⟨⟨(R u72 Z185 72),Z3875,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u87 Z1182 87),Z5318,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u43 Z2212 43),Z6637,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2879,(R (R Z7643 u30 30) u92 92),Z2879,Z2879⟩⟩,⟨⟨(R u72 Z401 72),Z4312,(R u72 Z401 72),(R u72 Z401 72)⟩,⟨(R (R u90 Z1356 90) u92 92),Z5505,(R (R u90 Z1356 90) u92 92),(R (R u90 Z1356 90) u92 92)⟩,⟨(R u45 Z2334 45),(R Z6919 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3179 u64 64)⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4688,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5841,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2551 113),(R Z7295 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3737,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1038,Z5198,Z1038,Z1038⟩,⟨Z2044,Z6390,Z2044,Z2044⟩,⟨Z2782,(R Z7424 u92 92),Z2782,Z2782⟩⟩,⟨⟨(R u65 Z239 65),Z4082,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1198 87),Z5383,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u107 Z2232 107),(R Z6722 u30 30),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R Z2970 u26 26) u60 60),(R (R Z7686 u64 64) u128 128),(R (R Z2970 u26 26) u60 60),(R (R Z2970 u26 26) u60 60)⟩⟩,⟨⟨(R Z483 u26 26),Z4554,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R (R u29 (R Z1489 u13 13) 29) u30 30),Z5769,(R (R u29 (R Z1489 u13 13) 29) u30 30),(R (R u29 (R Z1489 u13 13) 29) u30 30)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6942,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R Z3232 u64 64)⟩,⟨⟨Z813,Z4720,Z813,Z813⟩,⟨Z1784,Z5899,Z1784,Z1784⟩,⟨(R u113 Z2603 113),(R Z7318 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3789,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1102,Z5220,Z1102,Z1102⟩,⟨(R Z2072 u8 8),Z6522,(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨(R u87 Z2820 87),Z7464,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u72 Z328 72),Z4116,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u87 (R u72 Z1230 72) 87),Z5411,(R u87 (R u72 Z1230 72) 87),(R u87 (R u72 Z1230 72) 87)⟩,⟨(R u43 Z2251 43),Z6779,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u90 Z2991 90),(R (R (R Z7781 u30 30) u64 64) u128 128),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u107 Z551 107),Z4586,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u29 (R u27 Z1584 27) 29),(R Z5791 u102 102),(R u29 (R u27 Z1584 27) 29),(R u29 (R u27 Z1584 27) 29)⟩,⟨(R u49 Z2493 49),Z7009,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3328⟩,⟨⟨(R Z905 u26 26),(R Z4944 u102 102),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1850,(R Z6066 u30 30),Z1850,Z1850⟩,⟨(R u124 Z2659 124),(R Z7337 u16 16),(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3589⟩⟩,⟨⟨⟨Z156,Z3827,Z156,Z156⟩,⟨Z1139,(R Z5287 u102 102),Z1139,Z1139⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6578 u30 30),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2846,(R (R (R Z7538 u30 30) u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨(R u72 Z385 72),Z4238,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u72 Z1247 72),Z5480,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R (R Z6839 u30 30) u92 92),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R (R u124 (R Z3103 u92 92) 124) u128 128),(R (R Z7822 u64 64) u128 128),(R (R u124 (R Z3103 u92 92) 124) u128 128),(R (R u124 (R Z3103 u92 92) 124) u128 128)⟩⟩,⟨⟨(R Z615 u92 92),(R Z4644 u102 102),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z5818 u102 102),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2517 113),(R Z7174 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3415⟩,⟨⟨Z990,Z5015,Z990,Z990⟩,⟨Z1886,Z6202,Z1886,Z1886⟩,⟨(R u49 Z2694 49),(R (R Z7360 u16 16) u92 92),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3708,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1016,Z5041,Z1016,Z1016⟩,⟨Z1967,Z6334,Z1967,Z1967⟩,⟨Z2751,(R (R (R Z7396 u16 16) u64 64) u128 128),Z2751,Z2751⟩⟩,⟨⟨(R u1 Z195 1),Z3880,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1186 87),Z5323,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u43 Z2217 43),Z6658,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2889,(R Z7653 u30 30),Z2889,Z2889⟩⟩,⟨⟨(R u72 Z405 72),(R Z4340 u102 102),(R u72 Z405 72),(R u72 Z405 72)⟩,⟨(R u27 Z1362 27),Z5755,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z6923 u16 16) u30 30),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,(R Z3183 u30 30)⟩,⟨⟨Z753,Z4692,Z753,Z753⟩,⟨Z1744,Z5848,Z1744,Z1744⟩,⟨(R u113 Z2555 113),(R Z7302 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3758,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u29 Z1050 29),Z5202,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z2049,(R (R Z6446 u64 64) u128 128),Z2049,Z2049⟩,⟨(R Z2786 u102 102),Z7430,(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨(R u14 Z265 14),(R Z4092 u102 102),(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1212,Z5388,Z1212,Z1212⟩,⟨(R u107 Z2236 107),(R Z6764 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u124 Z2975 124),(R (R Z7737 u30 30) u92 92),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u90 Z499 90),Z4562,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 Z1556 90),Z5774,(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R Z2457 u16 16),Z6963,(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u72 Z823 72),Z4922,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨(R u43 Z1802 43),Z5970,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2616 113),(R (R Z7322 u16 16) u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3797,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1111,Z5270,Z1111,Z1111⟩,⟨Z2083,(R Z6537 u92 92),Z2083,Z2083⟩,⟨Z2827,(R (R Z7482 u64 64) u128 128),Z2827,Z2827⟩⟩,⟨⟨(R u87 (R u72 Z332 72) 87),Z4196,(R u87 (R u72 Z332 72) 87),(R u87 (R u72 Z332 72) 87)⟩,⟨(R u87 Z1234 87),(R Z5465 u102 102),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u107 Z2272 107),Z6788,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u43 (R u27 Z3018 27) 43),(R (R (R Z7786 u30 30) u64 64) u128 128),(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩,⟨⟨Z579,Z4600,Z579,Z579⟩,⟨(R u87 Z1606 87),Z5797,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u49 Z2500 49),(R Z7053 u16 16),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3353⟩,⟨⟨(R u90 Z920 90),Z4950,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1859,Z6126,Z1859,Z1859⟩,⟨(R u124 Z2665 124),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3613⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3842,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1143,Z5292,Z1143,Z1143⟩,⟨Z2155,(R Z6594 u30 30),Z2155,Z2155⟩,⟨Z2853,(R (R Z7565 u64 64) u128 128),Z2853,Z2853⟩⟩,⟨⟨(R u72 Z389 72),Z4250,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨(R (R Z1306 u91 91) u93 93),(R Z5484 u102 102),(R (R Z1306 u91 91) u93 93),(R (R Z1306 u91 91) u93 93)⟩,⟨(R u109 Z2322 109),(R Z6849 u30 30),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u45 Z3111 45),(R (R Z7841 u64 64) u128 128),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u109 Z659 109),Z4656,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1665,(R Z5823 u102 102),Z1665,Z1665⟩,⟨(R u49 Z2523 49),(R (R Z7178 u16 16) u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3432⟩,⟨⟨Z994,Z5020,Z994,Z994⟩,⟨Z1890,Z6222,Z1890,Z1890⟩,⟨(R u113 Z2713 113),(R (R Z7364 u16 16) u30 30),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3715,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1022,Z5046,Z1022,Z1022⟩,⟨Z2002,Z6358,Z2002,Z2002⟩,⟨Z2762,(R Z7402 u30 30),Z2762,Z2762⟩⟩,⟨⟨(R u1 Z213 1),Z3884,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u87 Z1190 87),(R Z5374 u102 102),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u43 Z2223 43),(R (R Z6686 u64 64) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u49 Z2902 49),(R (R (R Z7659 u30 30) u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u65 Z437 65),Z4350,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1385 27),Z5760,(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u109 Z2361 109),(R Z6928 u16 16),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3202⟩,⟨⟨Z774,Z4701,Z774,Z774⟩,⟨Z1756,Z5856,Z1756,Z1756⟩,⟨Z2575,(R Z7307 u16 16),Z2575,Z2575⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3762,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 Z1072 87),Z5207,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2054,(R (R Z6490 u64 64) u128 128),Z2054,Z2054⟩,⟨Z2795,(R Z7453 u30 30),Z2795,Z2795⟩⟩,⟨⟨(R u72 Z285 72),Z4100,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R (R Z1222 u8 8) u23 23),(R Z5393 u102 102),(R (R Z1222 u8 8) u23 23),(R (R Z1222 u8 8) u23 23)⟩,⟨(R u107 Z2240 107),(R Z6768 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u124 Z2983 124),(R Z7757 u92 92),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z512,Z4570,Z512,Z512⟩,⟨(R (R Z1569 u78 78) u93 93),Z5779,(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨Z2479,(R (R Z6981 u64 64) u128 128),Z2479,Z2479⟩,Z3263⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4930,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z1819 107),(R Z5994 u30 30),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2635,(R Z7327 u16 16),Z2635,Z2635⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3811,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1127,Z5275,Z1127,Z1127⟩,⟨(R u72 Z2093 72),(R Z6550 u92 92),(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨(R u87 Z2831 87),Z7506,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u87 (R u72 Z336 72) 87),Z4216,(R u87 (R u72 Z336 72) 87),(R u87 (R u72 Z336 72) 87)⟩,⟨Z1238,Z5469,Z1238,Z1238⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z6797 u30 30),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7791 u30 30),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R Z588 u16 16),Z4618,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1621 u91 91) u93 93),Z5802,(R (R Z1621 u91 91) u93 93),(R (R Z1621 u91 91) u93 93)⟩,⟨(R u113 Z2508 113),(R Z7073 u30 30),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3373⟩,⟨⟨(R u90 Z927 90),Z4960,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1866,Z6158,Z1866,Z1866⟩,⟨(R u124 Z2672 124),(R Z7348 u16 16),(R u124 Z2672 124),(R u124 Z2672 124)⟩,Z3618⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3848,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1147,Z5302,Z1147,Z1147⟩,⟨Z2177,(R (R (R Z6600 u30 30) u64 64) u128 128),Z2177,Z2177⟩,⟨(R Z2865 u64 64),(R Z7597 u30 30),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u72 Z393 72),Z4274,(R u72 Z393 72),(R u72 Z393 72)⟩,⟨(R u90 Z1341 90),Z5494,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u109 Z2326 109),(R (R Z6862 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4672,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R Z1675 u128 128),(R Z5828 u102 102),(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u49 Z2527 49),(R (R Z7247 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3439⟩,⟨⟨Z998,Z5027,Z998,Z998⟩,⟨(R u109 Z1931 109),(R (R Z6258 u16 16) u30 30),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2720 113),(R Z7373 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3682,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1003,(R Z5032 u102 102),Z1003,Z1003⟩,⟨Z1955,Z6306,Z1955,Z1955⟩,⟨Z2736,(R Z7383 u16 16),Z2736,Z2736⟩⟩,⟨⟨(R u72 Z180 72),Z3868,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u87 Z1179 87),Z5309,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2205,(R (R Z6626 u64 64) u128 128),Z2205,Z2205⟩,⟨Z2872,(R Z7602 u30 30),Z2872,Z2872⟩⟩,⟨⟨(R u72 Z398 72),Z4299,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨(R u90 Z1353 90),Z5501,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u45 Z2331 45),(R Z6901 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u109 Z3145 109)⟩,⟨⟨Z724,Z4679,Z724,Z724⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5837 u102 102),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2532 49),(R (R Z7289 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3722,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1034,Z5053,Z1034,Z1034⟩,⟨Z2021,Z6378,Z2021,Z2021⟩,⟨Z2775,(R Z7414 u30 30),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z231 65),Z4056,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1195 87),Z5380,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u107 Z2228 107),(R (R Z6706 u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2963,Z7673,Z2963,Z2963⟩⟩,⟨⟨(R u14 Z470 14),Z4364,(R u14 Z470 14),(R u14 Z470 14)⟩,⟨(R (R Z1439 u26 26) u60 60),(R Z5766 u102 102),(R (R Z1439 u26 26) u60 60),(R (R Z1439 u26 26) u60 60)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6937 u30 30),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3209⟩,⟨⟨Z810,Z4708,Z810,Z810⟩,⟨(R Z1780 u102 102),Z5865,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u49 Z2591 49),(R Z7314 u16 16),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3769,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1098,Z5216,Z1098,Z1098⟩,⟨Z2063,Z6509,Z2063,Z2063⟩,⟨Z2815,(R Z7458 u30 30),Z2815,Z2815⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z4107,(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨(R Z1227 u8 8),Z5407,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u43 Z2246 43),(R Z6775 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u124 (R u90 Z2988 90) 124),(R Z7776 u30 30),(R u124 (R u90 Z2988 90) 124),(R u124 (R u90 Z2988 90) 124)⟩⟩,⟨⟨(R u107 Z542 107),Z4582,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u27 Z1578 27),Z5788,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R Z2486 u128 128),(R Z7005 u30 30),(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3324⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4936,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1841,Z6018,Z1841,Z1841⟩,⟨(R Z2652 u60 60),(R (R Z7333 u16 16) u92 92),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3583⟩⟩,⟨⟨⟨Z139,Z3823,Z139,Z139⟩,⟨Z1133,Z5284,Z1133,Z1133⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6570 u30 30),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2841,(R (R (R Z7530 u64 64) u92 92) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R u72 Z382 72),Z4232,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u72 Z1243 72),Z5476,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u45 Z2306 45),(R Z6820 u30 30),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R u124 (R Z3100 u92 92) 124) u128 128),(R (R Z7816 u64 64) u128 128),(R (R u124 (R Z3100 u92 92) 124) u128 128),(R (R u124 (R Z3100 u92 92) 124) u128 128)⟩⟩,⟨⟨(R Z612 u92 92),(R Z4632 u102 102),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5812,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2514 113),(R Z7140 u30 30),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3390⟩,⟨⟨(R u87 Z969 87),Z5012,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1882,Z6190,Z1882,Z1882⟩,⟨(R u49 Z2682 49),(R (R Z7356 u16 16) u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3691,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1007,Z5037,Z1007,Z1007⟩,⟨Z1964,Z6322,Z1964,Z1964⟩,⟨Z2748,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2748,Z2748⟩⟩,⟨⟨(R u72 Z186 72),Z3876,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u87 Z1183 87),(R Z5319 u102 102),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u43 Z2213 43),Z6638,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2882,(R Z7647 u92 92),Z2882,Z2882⟩⟩,⟨⟨(R u72 Z402 72),Z4329,(R u72 Z402 72),(R u72 Z402 72)⟩,⟨(R (R u90 Z1357 90) u92 92),Z5508,(R (R u90 Z1357 90) u92 92),(R (R u90 Z1357 90) u92 92)⟩,⟨(R u45 Z2335 45),(R Z6920 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R Z749 u16 16),Z4689,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1731,Z5842,Z1731,Z1731⟩,⟨(R u113 Z2552 113),(R (R Z7297 u16 16) u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3739,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1040 u92 92),Z5199,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z2046,Z6394,Z2046,Z2046⟩,⟨(R Z2783 u102 102),(R Z7425 u30 30),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z244,Z4084,Z244,Z244⟩,⟨(R u87 Z1199 87),Z5384,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u107 Z2233 107),Z6724,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z2971 u26 26),(R (R (R Z7704 u30 30) u64 64) u128 128),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u90 Z488 90),Z4556,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R (R u29 (R Z1490 u13 13) 29) u30 30),Z5770,(R (R u29 (R Z1490 u13 13) 29) u30 30),(R (R u29 (R Z1490 u13 13) 29) u30 30)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6958 u64 64) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u72 Z820 72),Z4730,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨(R u43 Z1789 43),Z5958,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2604 113),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3793,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1105,Z5221,Z1105,Z1105⟩,⟨Z2080,Z6526,Z2080,Z2080⟩,⟨Z2821,(R (R Z7467 u64 64) u128 128),Z2821,Z2821⟩⟩,⟨⟨(R u87 (R u72 Z329 72) 87),Z4120,(R u87 (R u72 Z329 72) 87),(R u87 (R u72 Z329 72) 87)⟩,⟨(R u87 Z1231 87),Z5414,(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R u107 Z2269 107),Z6781,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u90 Z2992 90),(R Z7782 u30 30),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u107 Z556 107),Z4588,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u29 (R u27 Z1585 27) 29),(R Z5792 u102 102),(R u29 (R u27 Z1585 27) 29),(R u29 (R u27 Z1585 27) 29)⟩,⟨(R u49 Z2495 49),Z7012,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3337⟩,⟨⟨Z906,Z4946,Z906,Z906⟩,⟨Z1853,Z6102,Z1853,Z1853⟩,⟨Z2661,(R Z7338 u16 16),Z2661,Z2661⟩,Z3591⟩⟩,⟨⟨⟨Z161,Z3829,Z161,Z161⟩,⟨Z1140,(R Z5288 u102 102),Z1140,Z1140⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6582 u30 30),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2847,Z7552,Z2847,Z2847⟩⟩,⟨⟨(R u72 Z386 72),Z4240,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1254,(R Z5481 u102 102),Z1254,Z1254⟩,⟨(R u109 Z2315 109),(R Z6843 u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R u124 (R Z3104 u92 92) 124) u128 128),(R (R Z7829 u64 64) u128 128),(R (R u124 (R Z3104 u92 92) 124) u128 128),(R (R u124 (R Z3104 u92 92) 124) u128 128)⟩⟩,⟨⟨(R Z616 u92 92),(R Z4646 u102 102),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1653,(R Z5819 u102 102),Z1653,Z1653⟩,⟨(R u113 Z2518 113),(R Z7175 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3417⟩,⟨⟨Z991,Z5016,Z991,Z991⟩,⟨Z1887,Z6206,Z1887,Z1887⟩,⟨(R u49 Z2700 49),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3710,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1018,Z5042,Z1018,Z1018⟩,⟨Z1969,Z6338,Z1969,Z1969⟩,⟨Z2754,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2754,Z2754⟩⟩,⟨⟨(R u1 Z200 1),Z3881,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1187 87),Z5325,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u43 Z2218 43),(R (R Z6670 u64 64) u128 128),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R Z2890 u128 128),(R Z7654 u30 30),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u1 Z408 1),Z4344,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u27 Z1364 27),Z5756,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z6925 u16 16),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨Z756,Z4693,Z756,Z756⟩,⟨Z1753,Z5852,Z1753,Z1753⟩,⟨(R u113 Z2556 113),(R Z7303 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3759,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u29 Z1051 29),Z5203,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z2050,Z6450,Z2050,Z2050⟩,⟨Z2787,(R (R Z7433 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R u14 Z267 14),Z4094,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1214,Z5389,Z1214,Z1214⟩,⟨(R u107 Z2237 107),(R Z6765 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u124 (R u90 Z2976 90) 124),(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),(R u124 (R u90 Z2976 90) 124),(R u124 (R u90 Z2976 90) 124)⟩⟩,⟨⟨(R u90 Z501 90),Z4564,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u90 Z1558 90),Z5775,(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6967,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R Z3260 u128 128)⟩,⟨⟨(R Z826 u78 78),Z4927,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u43 Z1804 43),Z5974,(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u113 Z2617 113),(R (R Z7323 u16 16) u30 30),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3799,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1114,Z5271,Z1114,Z1114⟩,⟨(R u72 Z2084 72),(R Z6538 u92 92),(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨(R u87 Z2828 87),(R Z7492 u30 30),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u72 Z333 72),Z4213,(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R u87 (R u72 Z1235 72) 87),Z5466,(R u87 (R u72 Z1235 72) 87),(R u87 (R u72 Z1235 72) 87)⟩,⟨(R u107 Z2273 107),(R (R Z6792 u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u43 (R u27 Z3019 27) 43),(R Z7787 u30 30),(R u43 (R u27 Z3019 27) 43),(R u43 (R u27 Z3019 27) 43)⟩⟩,⟨⟨Z585,Z4604,Z585,Z585⟩,⟨(R u87 Z1607 87),Z5798,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u49 Z2505 49),(R Z7054 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3357⟩,⟨⟨(R u90 Z923 90),Z4951,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1862,(R Z6133 u30 30),Z1862,Z1862⟩,⟨(R u124 Z2668 124),(R (R Z7343 u16 16) u92 92),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3614⟩⟩,⟨⟨⟨Z165,Z3843,Z165,Z165⟩,⟨Z1144,Z5298,Z1144,Z1144⟩,⟨Z2174,(R (R (R Z6597 u30 30) u64 64) u128 128),Z2174,Z2174⟩,⟨Z2856,(R Z7569 u30 30),Z2856,Z2856⟩⟩,⟨⟨(R u72 Z390 72),Z4252,(R u72 Z390 72),(R u72 Z390 72)⟩,⟨(R u90 Z1338 90),(R Z5486 u102 102),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u109 Z2323 109),(R Z6850 u30 30),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7847 u64 64) u128 128),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4660,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R Z1672 u92 92),(R Z5824 u102 102),(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨(R u49 Z2524 49),(R (R Z7179 u16 16) u30 30),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3433⟩,⟨⟨Z995,Z5023,Z995,Z995⟩,⟨(R u45 Z1892 45),(R Z6234 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2714 113),(R (R Z7365 u16 16) u30 30),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3716,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1025,Z5047,Z1025,Z1025⟩,⟨Z2006,(R Z6362 u92 92),Z2006,Z2006⟩,⟨Z2764,Z7405,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z221 65),Z3885,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1191 87),Z5375,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u43 Z2224 43),Z6690,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u113 Z2928 113),Z7661,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4352,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u27 Z1418 27),(R Z5761 u102 102),(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R (R Z2381 u78 78) u102 102),(R Z6930 u16 16),(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,(R Z3205 u128 128)⟩,⟨⟨Z775,Z4702,Z775,Z775⟩,⟨Z1771,Z5858,Z1771,Z1771⟩,⟨(R u49 Z2576 49),(R Z7308 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3763,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 Z1084 87),Z5212,(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z2055,(R Z6494 u92 92),Z2055,Z2055⟩,⟨Z2801,(R Z7454 u30 30),Z2801,Z2801⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4102,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R Z1223 u23 23),(R Z5396 u102 102),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u107 Z2241 107),(R (R Z6769 u16 16) u92 92),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u124 Z2984 124),(R Z7769 u30 30),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u43 Z519 43),Z4572,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1572,Z5781,Z1572,Z1572⟩,⟨(R Z2482 u128 128),(R Z7001 u30 30),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3317⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4931,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1827 107),Z5998,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2647,(R Z7328 u16 16),Z2647,Z2647⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3813,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1128,Z5276,Z1128,Z1128⟩,⟨(R u72 Z2094 72),(R Z6554 u92 92),(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨(R u87 Z2832 87),Z7507,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u87 Z345 87),Z4220,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u72 Z1239 72),Z5471,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u107 Z2277 107),Z6801,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u107 Z3037 107),(R (R (R Z7793 u30 30) u64 64) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z590 u16 16),Z4620,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1625,Z5803,Z1625,Z1625⟩,⟨(R u113 Z2509 113),(R Z7086 u30 30),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3378⟩,⟨⟨Z932,Z4961,Z932,Z932⟩,⟨Z1867,(R (R Z6166 u64 64) u128 128),Z1867,Z1867⟩,⟨Z2673,(R Z7351 u16 16),Z2673,Z2673⟩,Z3619⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3849,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u87 Z1175 87),Z5303,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2178,Z6605,Z2178,Z2178⟩,⟨(R Z2866 u64 64),(R Z7598 u30 30),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u72 Z394 72),Z4276,(R u72 Z394 72),(R u72 Z394 72)⟩,⟨(R u90 Z1342 90),Z5495,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u109 Z2327 109),(R (R Z6873 u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u109 Z3134 109)⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),Z4674,(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30)⟩,⟨(R (R Z1676 u92 92) u128 128),(R Z5830 u102 102),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u49 Z2528 49),(R (R (R Z7256 u64 64) u92 92) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3451⟩,⟨⟨Z999,Z5028,Z999,Z999⟩,⟨Z1946,(R Z6269 u16 16),Z1946,Z1946⟩,⟨(R u113 Z2725 113),(R Z7375 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3683,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1004,(R Z5034 u102 102),Z1004,Z1004⟩,⟨Z1956,(R Z6310 u92 92),Z1956,Z1956⟩,⟨Z2742,(R (R (R Z7387 u16 16) u64 64) u128 128),Z2742,Z2742⟩⟩,⟨⟨Z181,Z3873,Z181,Z181⟩,⟨(R u87 Z1180 87),Z5312,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2206,(R (R Z6628 u64 64) u128 128),Z2206,Z2206⟩,⟨Z2873,(R (R (R Z7604 u30 30) u64 64) u128 128),Z2873,Z2873⟩⟩,⟨⟨(R u72 Z399 72),Z4306,(R u72 Z399 72),(R u72 Z399 72)⟩,⟨(R (R u90 Z1354 90) u92 92),Z5502,(R (R u90 Z1354 90) u92 92),(R (R u90 Z1354 90) u92 92)⟩,⟨(R u45 Z2332 45),(R Z6917 u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3153 u93 93)⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4680,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5838,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2549 113),(R Z7293 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3733,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1036 u92 92),Z5056,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z2028,Z6382,Z2028,Z2028⟩,⟨Z2778,Z7415,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z232 65),Z4060,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1196 87),Z5381,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u107 Z2229 107),(R (R Z6710 u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R Z2968 u26 26) u60 60),(R (R Z7677 u64 64) u128 128),(R (R Z2968 u26 26) u60 60),(R (R Z2968 u26 26) u60 60)⟩⟩,⟨⟨(R u14 Z472 14),Z4366,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u29 Z1477 29),(R Z5767 u102 102),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6938,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R Z3210 u128 128)⟩,⟨⟨(R u72 Z811 72),Z4716,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1781,Z5868,Z1781,Z1781⟩,⟨Z2600,(R Z7315 u16 16),Z2600,Z2600⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3773,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1099,Z5217,Z1099,Z1099⟩,⟨Z2066,Z6514,Z2066,Z2066⟩,⟨(R u87 Z2817 87),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z4108,(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨(R u87 Z1228 87),Z5408,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R u43 Z2247 43),(R Z6777 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2989,(R Z7777 u30 30),Z2989,Z2989⟩⟩,⟨⟨(R u107 Z545 107),Z4583,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u27 Z1579 27),(R Z5789 u102 102),(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u49 Z2490 49),(R Z7006 u30 30),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3325⟩,⟨⟨Z883,Z4937,Z883,Z883⟩,⟨Z1847,Z6022,Z1847,Z1847⟩,⟨(R Z2653 u60 60),(R (R Z7334 u16 16) u30 30),(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3585⟩⟩,⟨⟨⟨Z141,Z3825,Z141,Z141⟩,⟨Z1134,(R Z5285 u102 102),Z1134,Z1134⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6574 u30 30),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2843,(R Z7532 u30 30),Z2843,Z2843⟩⟩,⟨⟨(R u72 Z383 72),Z4234,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u72 Z1244 72),Z5477,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u45 Z2307 45),Z6824,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R (R u124 (R Z3101 u92 92) 124) u128 128),Z7818,(R (R u124 (R Z3101 u92 92) 124) u128 128),(R (R u124 (R Z3101 u92 92) 124) u128 128)⟩⟩,⟨⟨Z613,(R Z4636 u102 102),Z613,Z613⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5816,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2515 113),(R Z7141 u30 30),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3403⟩,⟨⟨(R Z986 u91 91),(R Z5013 u102 102),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1884,(R Z6194 u92 92),Z1884,Z1884⟩,⟨(R u49 Z2687 49),(R (R Z7357 u16 16) u92 92),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3696,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1008,Z5038,Z1008,Z1008⟩,⟨Z1965,Z6326,Z1965,Z1965⟩,⟨Z2749,(R Z7393 u16 16),Z2749,Z2749⟩⟩,⟨⟨Z187,Z3878,Z187,Z187⟩,⟨(R u87 Z1184 87),Z5321,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u43 Z2214 43),(R (R Z6650 u64 64) u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2885,(R Z7648 u92 92),Z2885,Z2885⟩⟩,⟨⟨(R u72 Z403 72),Z4330,(R u72 Z403 72),(R u72 Z403 72)⟩,⟨(R (R u90 Z1359 90) u92 92),(R Z5753 u102 102),(R (R u90 Z1359 90) u92 92),(R (R u90 Z1359 90) u92 92)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z6921 u16 16),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z751,Z4690,Z751,Z751⟩,⟨Z1742,Z5843,Z1742,Z1742⟩,⟨(R u113 Z2553 113),(R (R Z7298 u16 16) u30 30),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3741,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1041 u92 92),(R Z5200 u102 102),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z2047,(R (R Z6398 u64 64) u128 128),Z2047,Z2047⟩,⟨(R Z2784 u102 102),Z7428,(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨Z247,Z4086,Z247,Z247⟩,⟨(R u87 Z1200 87),Z5385,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u107 Z2234 107),(R Z6732 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R Z2972 u26 26) u60 60),(R (R Z7735 u30 30) u92 92),(R (R Z2972 u26 26) u60 60),(R (R Z2972 u26 26) u60 60)⟩⟩,⟨⟨Z489,(R Z4558 u102 102),Z489,Z489⟩,⟨(R (R u29 (R Z1491 u13 13) 29) u30 30),Z5772,(R (R u29 (R Z1491 u13 13) 29) u30 30),(R (R u29 (R Z1491 u13 13) 29) u30 30)⟩,⟨Z2435,Z6959,Z2435,Z2435⟩,(R Z3236 u64 64)⟩,⟨⟨(R u72 Z821 72),Z4732,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨(R u43 Z1792 43),Z5962,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2605 113),(R Z7320 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3521⟩⟩,⟨⟨⟨Z88,Z3794,Z88,Z88⟩,⟨Z1107,Z5268,Z1107,Z1107⟩,⟨Z2081,(R (R Z6530 u64 64) u128 128),Z2081,Z2081⟩,⟨(R u87 Z2822 87),Z7474,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u72 Z330 72),Z4190,(R u72 Z330 72),(R u72 Z330 72)⟩,⟨(R u87 Z1232 87),Z5417,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u107 Z2270 107),(R Z6784 u30 30),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2999,(R Z7783 u30 30),Z2999,Z2999⟩⟩,⟨⟨(R Z559 u91 91),(R Z4592 u102 102),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u29 Z1588 29),(R Z5794 u102 102),(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u49 Z2496 49),(R (R Z7015 u64 64) u128 128),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3339⟩,⟨⟨(R Z907 u26 26),Z4947,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1856,Z6110,Z1856,Z1856⟩,⟨(R u124 Z2662 124),(R Z7339 u16 16),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3595⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3830,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1141,(R Z5290 u102 102),Z1141,Z1141⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6586 u30 30),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2850,(R (R Z7560 u64 64) u128 128),Z2850,Z2850⟩⟩,⟨⟨(R u72 Z387 72),Z4246,(R u72 Z387 72),(R u72 Z387 72)⟩,⟨(R u29 (R u27 Z1266 27) 29),(R Z5482 u102 102),(R u29 (R u27 Z1266 27) 29),(R u29 (R u27 Z1266 27) 29)⟩,⟨(R u109 Z2316 109),(R (R (R Z6847 u64 64) u92 92) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3105,(R (R Z7836 u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨(R Z617 u92 92),(R Z4648 u102 102),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1654,(R Z5821 u102 102),Z1654,Z1654⟩,⟨(R u113 Z2520 113),(R Z7176 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3418⟩,⟨⟨Z992,Z5017,Z992,Z992⟩,⟨Z1888,Z6214,Z1888,Z1888⟩,⟨(R u113 Z2708 113),(R (R Z7362 u16 16) u30 30),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3712,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1019,Z5043,Z1019,Z1019⟩,⟨Z1996,Z6342,Z1996,Z1996⟩,⟨Z2756,Z7399,Z2756,Z2756⟩⟩,⟨⟨(R u1 Z201 1),Z3882,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u87 Z1188 87),Z5326,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u43 Z2221 43),Z6678,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R Z2891 u128 128),(R Z7655 u30 30),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u1 Z414 1),Z4346,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u27 Z1365 27),Z5757,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u109 Z2356 109),(R Z6926 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3189⟩,⟨⟨Z772,Z4694,Z772,Z772⟩,⟨Z1754,Z5853,Z1754,Z1754⟩,⟨(R u113 Z2557 113),(R Z7304 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3760,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1065 u23 23),Z5204,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2051,(R Z6457 u30 30),Z2051,Z2051⟩,⟨Z2790,(R Z7448 u92 92),Z2790,Z2790⟩⟩,⟨⟨(R Z270 u8 8),Z4096,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1216,(R Z5391 u102 102),Z1216,Z1216⟩,⟨(R u107 Z2238 107),(R Z6766 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2978,(R (R (R Z7747 u64 64) u92 92) u128 128),Z2978,Z2978⟩⟩,⟨⟨(R u90 Z505 90),Z4566,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1560,Z5777,Z1560,Z1560⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6973 u30 30),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4928,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z1815 107),Z5986,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2626,(R Z7325 u16 16),Z2626,Z2626⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3800,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1125,Z5272,Z1125,Z1125⟩,⟨(R u72 Z2085 72),(R Z6542 u92 92),(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨(R u87 Z2829 87),(R Z7502 u92 92),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u87 (R u72 Z334 72) 87),Z4214,(R u87 (R u72 Z334 72) 87),(R u87 (R u72 Z334 72) 87)⟩,⟨(R u87 Z1236 87),Z5467,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u124 (R u107 Z2274 107) 124),Z6794,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7788 u30 30),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R Z586 u16 16),Z4614,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1608,Z5800,Z1608,Z1608⟩,⟨(R u113 Z2506 113),(R Z7055 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3359⟩,⟨⟨(R u90 Z924 90),Z4956,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1863,(R Z6134 u30 30),Z1863,Z1863⟩,⟨(R u124 Z2669 124),(R (R Z7344 u16 16) u30 30),(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3615⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3845,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1145,Z5299,Z1145,Z1145⟩,⟨Z2175,(R (R (R Z6598 u30 30) u64 64) u128 128),Z2175,Z2175⟩,⟨Z2859,Z7574,Z2859,Z2859⟩⟩,⟨⟨(R u72 Z391 72),Z4254,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R u90 Z1339 90),(R Z5487 u102 102),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u109 Z2324 109),(R Z6851 u30 30),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u14 Z689 14),Z4666,(R u14 Z689 14),(R u14 Z689 14)⟩,⟨(R (R Z1673 u92 92) u128 128),(R Z5826 u102 102),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u49 Z2525 49),(R Z7183 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3434⟩,⟨⟨Z996,Z5024,Z996,Z996⟩,⟨(R u45 Z1904 45),(R Z6250 u16 16),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2718 113),(R (R Z7366 u16 16) u30 30),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3718,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1027,Z5049,Z1027,Z1027⟩,⟨Z2017,(R Z6366 u30 30),Z2017,Z2017⟩,⟨Z2769,Z7406,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z225 65),Z3886,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1192 87),Z5376,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u43 Z2225 43),Z6694,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2942,Z7663,Z2942,Z2942⟩⟩,⟨⟨Z459,Z4354,Z459,Z459⟩,⟨(R u27 Z1419 27),(R Z5762 u102 102),(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R Z3206 u128 128)⟩,⟨⟨Z776,Z4703,Z776,Z776⟩,⟨Z1772,Z5859,Z1772,Z1772⟩,⟨(R u49 Z2579 49),(R Z7309 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3764,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1093 u93 93),Z5213,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z2057,(R Z6498 u30 30),Z2057,Z2057⟩,⟨Z2804,(R Z7455 u30 30),Z2804,Z2804⟩⟩,⟨⟨Z300,Z4104,Z300,Z300⟩,⟨(R (R Z1224 u8 8) u23 23),Z5399,(R (R Z1224 u8 8) u23 23),(R (R Z1224 u8 8) u23 23)⟩,⟨Z2242,(R (R Z6770 u16 16) u30 30),Z2242,Z2242⟩,⟨(R u124 (R u90 Z2985 90) 124),(R Z7770 u30 30),(R u124 (R u90 Z2985 90) 124),(R u124 (R u90 Z2985 90) 124)⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),Z4574,(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R u29 (R u27 Z1573 27) 29),Z5782,(R u29 (R u27 Z1573 27) 29),(R u29 (R u27 Z1573 27) 29)⟩,⟨Z2483,(R Z7002 u30 30),Z2483,Z2483⟩,Z3318⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4932,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1828 107),Z6002,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R Z2649 u60 60),(R Z7330 u16 16),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3816,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1130,(R Z5277 u102 102),Z1130,Z1130⟩,⟨(R u72 Z2095 72),(R Z6558 u92 92),(R u72 Z2095 72),(R u72 Z2095 72)⟩,⟨(R u87 Z2833 87),(R (R Z7511 u64 64) u128 128),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u87 Z346 87),(R Z4224 u102 102),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1240,Z5472,Z1240,Z1240⟩,⟨(R u124 (R u107 Z2278 107) 124),(R (R Z6805 u64 64) u128 128),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R u107 Z3042 107),(R (R (R Z7795 u30 30) u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4624 u102 102),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1630,Z5805,Z1630,Z1630⟩,⟨(R u113 Z2510 113),(R Z7098 u30 30),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3382⟩,⟨⟨Z936,Z4962,Z936,Z936⟩,⟨Z1875,Z6174,Z1875,Z1875⟩,⟨(R u124 Z2674 124),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u124 Z2674 124),(R u124 Z2674 124)⟩,Z3620⟩⟩,⟨⟨⟨Z175,Z3854,Z175,Z175⟩,⟨(R u87 Z1176 87),Z5305,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2202,Z6613,Z2202,Z2202⟩,⟨Z2867,(R Z7599 u30 30),Z2867,Z2867⟩⟩,⟨⟨(R u72 Z395 72),Z4292,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨(R u90 Z1350 90),Z5497,(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R u109 Z2328 109),(R (R Z6877 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u109 Z3137 109)⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),Z4676,(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30)⟩,⟨(R (R Z1677 u92 92) u128 128),(R Z5831 u102 102),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u49 Z2529 49),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3452⟩,⟨⟨Z1000,(R Z5029 u102 102),Z1000,Z1000⟩,⟨Z1947,(R (R (R Z6289 u16 16) u64 64) u128 128),Z1947,Z1947⟩,⟨(R u113 Z2726 113),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3684,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1005,(R Z5035 u102 102),Z1005,Z1005⟩,⟨Z1959,(R Z6314 u30 30),Z1959,Z1959⟩,⟨Z2745,(R Z7388 u16 16),Z2745,Z2745⟩⟩,⟨⟨(R u72 Z184 72),Z3874,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u87 Z1181 87),Z5317,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u43 Z2210 43),Z6634,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2878,Z7608,Z2878,Z2878⟩⟩,⟨⟨(R u72 Z400 72),Z4308,(R u72 Z400 72),(R u72 Z400 72)⟩,⟨(R (R u90 Z1355 90) u92 92),Z5504,(R (R u90 Z1355 90) u92 92),(R (R u90 Z1355 90) u92 92)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6918 u16 16),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3158⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4686,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5839,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2550 113),(R Z7294 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3735,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1037 u92 92),Z5193,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z2043,Z6386,Z2043,Z2043⟩,⟨(R Z2781 u102 102),Z7419,(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨(R u65 Z237 65),Z4064,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1197 87),(R Z5382 u102 102),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u107 Z2230 107),(R Z6715 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R Z2969 u26 26) u60 60),(R (R Z7681 u64 64) u128 128),(R (R Z2969 u26 26) u60 60),(R (R Z2969 u26 26) u60 60)⟩⟩,⟨⟨(R u14 Z477 14),Z4368,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u29 Z1484 29),Z5768,(R u29 Z1484 29),(R u29 Z1484 29)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6939,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3211⟩,⟨⟨(R u72 Z812 72),Z4718,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R Z1782 u102 102),Z5871,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2602 113),(R Z7316 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3774,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1101,Z5218,Z1101,Z1101⟩,⟨(R Z2071 u8 8),Z6518,(R Z2071 u8 8),(R Z2071 u8 8)⟩,⟨Z2818,Z7462,Z2818,Z2818⟩⟩,⟨⟨(R (R Z325 u8 8) u23 23),Z4114,(R (R Z325 u8 8) u23 23),(R (R Z325 u8 8) u23 23)⟩,⟨(R u87 Z1229 87),Z5410,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u43 Z2249 43),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u90 Z2990 90),(R Z7778 u30 30),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u107 Z547 107),Z4584,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1582,(R Z5790 u102 102),Z1582,Z1582⟩,⟨(R u49 Z2491 49),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3326⟩,⟨⟨(R Z904 u26 26),Z4942,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1849,(R (R Z6026 u64 64) u128 128),Z1849,Z1849⟩,⟨(R Z2654 u60 60),(R Z7336 u16 16),(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3587⟩⟩,⟨⟨⟨Z149,Z3826,Z149,Z149⟩,⟨Z1137,(R Z5286 u102 102),Z1137,Z1137⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6577 u30 30),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2844,(R Z7534 u30 30),Z2844,Z2844⟩⟩,⟨⟨(R u72 Z384 72),Z4236,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨(R u72 Z1246 72),Z5479,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u45 Z2309 45),(R (R Z6828 u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u124 (R Z3102 u92 92) 124),Z7819,(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨(R Z614 u92 92),(R Z4642 u102 102),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5817 u102 102),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2516 113),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3413⟩,⟨⟨Z989,Z5014,Z989,Z989⟩,⟨Z1885,(R Z6198 u30 30),Z1885,Z1885⟩,⟨(R u49 Z2688 49),(R (R Z7358 u16 16) u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3707,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1009,Z5040,Z1009,Z1009⟩,⟨Z1966,Z6330,Z1966,Z1966⟩,⟨Z2750,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2750,Z2750⟩⟩,⟨⟨Z191,Z3879,Z191,Z191⟩,⟨(R u87 Z1185 87),Z5322,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u43 Z2216 43),Z6657,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z2888 u128 128),(R (R (R Z7651 u64 64) u92 92) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u72 Z404 72),Z4332,(R u72 Z404 72),(R u72 Z404 72)⟩,⟨(R u27 Z1361 27),Z5754,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u45 Z2337 45),(R (R Z6922 u16 16) u92 92),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z752,Z4691,Z752,Z752⟩,⟨Z1743,Z5845,Z1743,Z1743⟩,⟨(R u113 Z2554 113),(R Z7301 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3756,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1042,Z5201,Z1042,Z1042⟩,⟨Z2048,Z6401,Z2048,Z2048⟩,⟨(R Z2785 u102 102),Z7429,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R u14 Z256 14),Z4088,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1201,Z5386,Z1201,Z1201⟩,⟨(R u107 Z2235 107),(R Z6748 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u124 Z2973 124),(R (R Z7736 u30 30) u92 92),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u90 Z495 90),(R Z4560 u102 102),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u29 (R Z1492 u13 13) 29),Z5773,(R u29 (R Z1492 u13 13) 29),(R u29 (R Z1492 u13 13) 29)⟩,⟨(R Z2456 u64 64),(R Z6962 u30 30),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3237⟩,⟨⟨Z822,Z4921,Z822,Z822⟩,⟨(R u43 Z1801 43),(R Z5966 u16 16),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2614 113),(R Z7321 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3795,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1108,(R Z5269 u102 102),Z1108,Z1108⟩,⟨(R u72 Z2082 72),(R (R Z6534 u30 30) u92 92),(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨(R u87 Z2823 87),(R (R Z7478 u64 64) u128 128),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u72 Z331 72),Z4192,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u87 (R u72 Z1233 72) 87),Z5464,(R u87 (R u72 Z1233 72) 87),(R u87 (R u72 Z1233 72) 87)⟩,⟨(R u124 (R u107 Z2271 107) 124),Z6786,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u43 Z3016 43),(R Z7784 u30 30),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z565,Z4596,Z565,Z565⟩,⟨(R u27 Z1591 27),(R Z5795 u102 102),(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u49 Z2497 49),(R (R Z7026 u64 64) u128 128),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3351⟩,⟨⟨(R Z908 u26 26),Z4948,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1858,Z6114,Z1858,Z1858⟩,⟨(R u124 Z2663 124),(R Z7341 u16 16),(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3596⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3831,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1142,(R Z5291 u102 102),Z1142,Z1142⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6590 u30 30),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2852,(R (R Z7563 u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨(R u72 Z388 72),Z4248,(R u72 Z388 72),(R u72 Z388 72)⟩,⟨(R u29 (R u27 Z1267 27) 29),(R Z5483 u102 102),(R u29 (R u27 Z1267 27) 29),(R u29 (R u27 Z1267 27) 29)⟩,⟨(R u109 Z2317 109),(R Z6848 u30 30),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u45 Z3108 45),(R (R Z7839 u64 64) u128 128),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u109 Z657 109),Z4652,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1659,(R Z5822 u102 102),Z1659,Z1659⟩,⟨(R u113 Z2521 113),(R Z7177 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3420⟩,⟨⟨Z993,Z5019,Z993,Z993⟩,⟨Z1889,Z6218,Z1889,Z1889⟩,⟨(R u113 Z2712 113),(R (R Z7363 u16 16) u30 30),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3713,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1021,Z5045,Z1021,Z1021⟩,⟨Z1999,(R (R Z6346 u64 64) u128 128),Z1999,Z1999⟩,⟨Z2757,(R Z7401 u92 92),Z2757,Z2757⟩⟩,⟨⟨(R u1 Z206 1),Z3883,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1189 87),Z5373,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u43 Z2222 43),Z6682,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2892 u128 128),(R Z7656 u30 30),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R Z429 u13 13),Z4348,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨(R u27 Z1367 27),Z5759,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u109 Z2358 109),(R Z6927 u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3201⟩,⟨⟨Z773,Z4696,Z773,Z773⟩,⟨Z1755,Z5855,Z1755,Z1755⟩,⟨(R u113 Z2558 113),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3761,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z1071 87),Z5206,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2052,(R Z6458 u30 30),Z2052,Z2052⟩,⟨Z2793,(R (R (R Z7452 u64 64) u92 92) u128 128),Z2793,Z2793⟩⟩,⟨⟨(R u72 Z276 72),Z4098,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1219,(R Z5392 u102 102),Z1219,Z1219⟩,⟨(R u107 Z2239 107),(R Z6767 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u90 Z2979 90),(R Z7755 u92 92),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R Z507 u78 78),Z4568,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u90 Z1563 90),Z5778,(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6978,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R Z3262 u128 128)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4929 u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1818 107),(R Z5990 u92 92),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2628,(R Z7326 u16 16),Z2628,Z2628⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3810,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1126,Z5273,Z1126,Z1126⟩,⟨Z2092,(R Z6545 u92 92),Z2092,Z2092⟩,⟨Z2830,(R Z7503 u30 30),Z2830,Z2830⟩⟩,⟨⟨(R u72 Z335 72),Z4215,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u87 (R u72 Z1237 72) 87),Z5468,(R u87 (R u72 Z1237 72) 87),(R u87 (R u72 Z1237 72) 87)⟩,⟨(R u107 Z2275 107),(R Z6796 u92 92),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R (R (R Z7790 u30 30) u64 64) u128 128),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R Z587 u16 16),Z4616,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u87 Z1618 87),Z5801,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2507 113),(R Z7056 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3372⟩,⟨⟨(R u90 Z926 90),(R Z4958 u102 102),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1864,Z6138,Z1864,Z1864⟩,⟨(R u124 Z2671 124),(R Z7347 u16 16),(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3616⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3847,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1146,Z5301,Z1146,Z1146⟩,⟨Z2176,(R (R (R Z6599 u30 30) u64 64) u128 128),Z2176,Z2176⟩,⟨(R Z2861 u64 64),(R (R Z7588 u30 30) u92 92),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u72 Z392 72),Z4256,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u90 Z1340 90),Z5492,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u109 Z2325 109),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),Z4668,(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30)⟩,⟨(R (R Z1674 u92 92) u128 128),(R Z5827 u102 102),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u49 Z2526 49),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3437⟩,⟨⟨Z997,Z5025,Z997,Z997⟩,⟨Z1913,(R (R Z6257 u16 16) u30 30),Z1913,Z1913⟩,⟨(R u113 Z2719 113),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3719,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1028,Z5050,Z1028,Z1028⟩,⟨Z2018,Z6370,Z2018,Z2018⟩,⟨Z2771,(R (R Z7410 u64 64) u128 128),Z2771,Z2771⟩⟩,⟨⟨(R u65 Z226 65),Z3950,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1193 87),Z5377,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u107 Z2226 107),(R (R Z6698 u64 64) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2946,(R (R Z7666 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u14 Z460 14),Z4356,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨(R u27 Z1421 27),(R Z5763 u102 102),(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6933,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u72 Z808 72),Z4704,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R Z1778 u102 102),Z5862,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u49 Z2588 49),(R (R Z7310 u16 16) u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3765,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1095,(R Z5214 u102 102),Z1095,Z1095⟩,⟨Z2060,Z6502,Z2060,Z2060⟩,⟨(R Z2809 u23 23),(R Z7456 u30 30),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z315,Z4105,Z315,Z315⟩,⟨(R (R Z1225 u8 8) u23 23),Z5401,(R (R Z1225 u8 8) u23 23),(R (R Z1225 u8 8) u23 23)⟩,⟨(R u43 Z2243 43),(R Z6773 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u124 Z2986 124),(R Z7771 u30 30),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z4576,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u29 Z1575 29),Z5784,(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R Z2484 u128 128),(R Z7003 u30 30),(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3321⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4933,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1833,Z6010,Z1833,Z1833⟩,⟨(R Z2650 u60 60),(R (R (R Z7331 u16 16) u64 64) u128 128),(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3817,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1131,Z5279,Z1131,Z1131⟩,⟨(R Z2096 u102 102),(R Z6562 u92 92),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2834,(R (R Z7522 u30 30) u92 92),Z2834,Z2834⟩⟩,⟨⟨(R u72 Z380 72),Z4228,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u72 Z1241 72),(R Z5473 u102 102),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u45 Z2299 45),(R Z6809 u30 30),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3092 124),(R (R (R Z7796 u30 30) u64 64) u128 128),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z596,(R Z4626 u102 102),Z596,Z596⟩,⟨(R (R Z1646 u16 16) u30 30),Z5806,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u113 Z2511 113),(R Z7109 u30 30),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3385⟩,⟨⟨(R Z959 u23 23),Z4964,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1876,Z6178,Z1876,Z1876⟩,⟨Z2677,(R (R (R Z7353 u16 16) u30 30) u92 92),Z2677,Z2677⟩,Z3632⟩⟩,⟨⟨⟨(R u72 Z178 72),Z3861,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R u87 Z1177 87),Z5306,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2203,Z6614,Z2203,Z2203⟩,⟨Z2869,(R Z7600 u30 30),Z2869,Z2869⟩⟩,⟨⟨(R u72 Z396 72),Z4294,(R u72 Z396 72),(R u72 Z396 72)⟩,⟨(R u90 Z1351 90),Z5498,(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨Z2329,(R (R Z6880 u64 64) u128 128),Z2329,Z2329⟩,(R u109 Z3139 109)⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u30 30),Z4677,(R (R u14 (R Z696 u13 13) 14) u30 30),(R (R u14 (R Z696 u13 13) 14) u30 30)⟩,⟨Z1678,(R Z5833 u102 102),Z1678,Z1678⟩,⟨(R u49 Z2530 49),(R (R Z7271 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3454⟩,⟨⟨Z1001,(R Z5030 u102 102),Z1001,Z1001⟩,⟨Z1950,Z6294,Z1950,Z1950⟩,⟨Z2731,(R Z7379 u16 16),Z2731,Z2731⟩,Z3677⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32812 ok32812)
