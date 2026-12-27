import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1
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
private def s34029 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293511) (lf 8707709972986590625834) (lf 57349)) (node (lf 10994736881380117200906) (lf 9298275989428408090648) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1630279) (lf 8855365002464456196160) (lf 1630279) (lf 1630279)) (node (lf 1941613) (lf 7010609499510527197192) (lf 1941613) (lf 1941613))) (node (node (lf 79791760605869319544422404) (lf 107213927677976) (lf 1153055660595642472) (lf 79791760605869319544422404)) (node (lf 1466419) (lf 116554675683368) (lf 1466419) (lf 1466419)) (node (lf 6510207053) (lf 950362884595482632) (lf 6510207053) (lf 6510207053)) (node (lf 141303419314353) (lf 1153022669072302092) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1243039678052057092) (lf 900822190994817082) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 66524816023607) (lf 837769590141796398) (lf 66524816023607) (lf 66524816023607)) (node (lf 14564368585) (lf 950363986791481392) (lf 14564368585) (lf 14564368585)) (node (lf 136905775456441) (lf 6936768486617095995412) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12819112087) (lf 819749700382408728) (lf 12819112087) (lf 12819112087)) (node (lf 4362592315) (lf 8855337975369133785142) (lf 4362592315) (lf 4362592315)) (node (lf 15906709733) (lf 6272559592575707807752) (lf 15906709733) (lf 15906709733)) (node (lf 3293449) (lf 1062953976402378814) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1204363) (lf 3514795) (lf 8560136023695180660784) (lf 1204363)) (node (lf 97318390243469) (lf 112155286683688) (lf 97318390243469) (lf 97318390243469)) (node (lf 128107668906181) (lf 927851480844189768) (lf 128107668906181) (lf 128107668906181)) (node (lf 139104396091597) (lf 1153052355618258952) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 5033517067) (lf 107214597963816) (lf 5033517067) (lf 5033517067)) (node (lf 16443187379) (lf 131952938975278) (lf 16443187379) (lf 16443187379)) (node (lf 925769) (lf 950356287928270862) (lf 925769) (lf 925769)) (node (lf 9224480056519836713138) (lf 747685508603494414) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10268893331) (lf 1116999922857476160) (lf 10268893331) (lf 10268893331)) (node (lf 136901614297241) (lf 900825483422728238) (lf 136901614297241) (lf 136901614297241)) (node (lf 137453719142602) (lf 1062965522885083192) (lf 137453719142602) (lf 137453719142602)) (node (lf 1024123) (lf 792724804620124198) (lf 1024123) (lf 1024123))) (node (node (lf 1368227) (lf 1080947480969199640) (lf 1368227) (lf 1368227)) (node (lf 35738222010417) (lf 9298239977124063477814) (lf 35738222010417) (lf 35738222010417)) (node (lf 6912794663) (lf 6125057697579801018376) (lf 6912794663) (lf 6912794663)) (node (lf 3178789) (lf 8560036937906308562980) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10000343173) (lf 3309933) (lf 1153024870645727282) (lf 10000343173)) (node (lf 61026184060971) (lf 1135007169977434152) (lf 61026184060971) (lf 61026184060971)) (node (lf 1679437) (lf 8855365009061525962828) (lf 1679437) (lf 1679437)) (node (lf 7449960495) (lf 8559955859918876213260) (lf 7449960495) (lf 7449960495))) (node (node (lf 918828891447050372) (lf 113262785298510) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1098981675520901284) (lf 927843789363068986) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 134704470204565) (lf 116010289201200) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443662549) (lf 6494001589552452780046) (lf 16443662549) (lf 16443662549))) (node (node (lf 10330573028832560988168) (lf 1135019269370642508) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1126004373065261234) (lf 1080976068271767598) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 876645) (lf 1099005866588143720) (lf 876645) (lf 876645)) (node (lf 141304224768237) (lf 1044928582776586282) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 88859811084653856798556166) (lf 7822257240352062128152) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 106115288670369) (lf 7600977394952135344186) (lf 106115288670369) (lf 106115288670369)) (node (lf 108807751488355205487820840) (lf 1153012773199069192) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3178801) (lf 1153024869706203172) (lf 3178801) (lf 3178801)))) (node (node (node (lf 10134560903) (lf 3449251) (lf 8707746011679214305340) (lf 10134560903)) (node (lf 3288719401) (lf 1135012667535654952) (lf 3288719401) (lf 3288719401)) (node (lf 1062962225558880396) (lf 9298239990318203011150) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7584211049) (lf 1153012773467504652) (lf 7584211049) (lf 7584211049))) (node (node (lf 106505) (lf 109964249595950) (lf 106505) (lf 106505)) (node (lf 135802505339063) (lf 1117002670294368328) (lf 135802505339063) (lf 135802505339063)) (node (lf 1728663) (lf 1062965521677123622) (lf 1728663) (lf 1728663)) (node (lf 974903) (lf 6936804512115580141582) (lf 974903) (lf 974903))) (node (node (lf 7969822186296669536392) (lf 1135039058432458864) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12685107373) (lf 7379535399074901999670) (lf 12685107373) (lf 12685107373)) (node (lf 1925315) (lf 9002641686692668473352) (lf 1925315) (lf 1925315)) (node (lf 141303956250817) (lf 1044932980823097394) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 57728185999399) (lf 7600977376260437671960) (lf 57728185999399) (lf 57728185999399)) (node (lf 46734143692805) (lf 9150666026733141884986) (lf 46734143692805) (lf 46734143692805)) (node (lf 1925227) (lf 8781442887394336833544) (lf 1925227) (lf 1925227)) (node (lf 3277117) (lf 8707709970787567370278) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 155655) (lf 3391829) (lf 1153055656434892842) (lf 155655)) (node (lf 837764100167843978) (lf 105564659515432) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 15503794375) (lf 1080969471202164800) (lf 15503794375) (lf 15503794375)) (node (lf 13429734148749317144652) (lf 8781496930589865377800) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 900803497552822404) (lf 918823944382414872) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11289920815357025861650) (lf 131948912312360) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 7583948873) (lf 950350790235832332) (lf 7583948873) (lf 7583948873)) (node (lf 1153054011731837104) (lf 8781496932788888633356) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1220755) (lf 107214866743354) (lf 1220755) (lf 1220755)) (node (lf 35737953443865) (lf 1080963973643681838) (lf 35737953443865) (lf 35737953443865)) (node (lf 14564270233) (lf 1098994319367241776) (lf 14564270233) (lf 14564270233)) (node (lf 136905641107641) (lf 747687708834709540) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12751995030) (lf 954857689203769368) (lf 12751995030) (lf 12751995030)) (node (lf 34638576148527) (lf 7822338321638029361206) (lf 34638576148527) (lf 34638576148527)) (node (lf 16443613413) (lf 747685508200841224) (lf 16443613413) (lf 16443613413)) (node (lf 3326221) (lf 140750643003460) (lf 3326221) (lf 3326221)))) (node (node (node (lf 7158066364012550996100) (lf 3260771) (lf 1153025970023153712) (lf 7158066364012550996100)) (node (lf 130304007577741) (lf 131948911902760) (lf 130304007577741) (lf 130304007577741)) (node (lf 1044953874296258756) (lf 954873078608461896) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 130307497500845) (lf 6051171644292049518604) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 11476787339) (lf 116561319460904) (lf 11476787339) (lf 11476787339)) (node (lf 16443138213) (lf 864791195556511798) (lf 16443138213) (lf 16443138213)) (node (lf 942163) (lf 950367283044712462) (lf 942163) (lf 942163)) (node (lf 68727597867093) (lf 846764700405825550) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1237139) (lf 954873077803057219) (lf 1237139) (lf 1237139)) (node (lf 1116998273120780440) (lf 1080969471201902638) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 8389402717) (lf 950363987596787772) (lf 8389402717) (lf 8389402717)) (node (lf 16980599019) (lf 855775199403425830) (lf 16980599019) (lf 16980599019))) (node (node (lf 1315073083908046852) (lf 7084369463003828371480) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 1441187619047669808) (lf 7822284280641524072506) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15638257831) (lf 6936714436824497684488) (lf 15638257831) (lf 15638257831)) (node (lf 3309861) (lf 6789194542823244169252) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074117765) (lf 3285391) (lf 1153024871048380472) (lf 11074117765)) (node (lf 61026184060943) (lf 954865381221548072) (lf 61026184060943) (lf 61026184060943)) (node (lf 7315496973) (lf 9298113888429124780108) (lf 7315496973) (lf 7315496973)) (node (lf 132507192090831) (lf 828750301762093068) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 5301723143) (lf 11544060000) (lf 5301723143) (lf 5301723143)) (node (lf 1499191) (lf 1116994973712973882) (lf 1499191) (lf 1499191)) (node (lf 9003002017000365523092) (lf 129756533358700) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712114405) (lf 8781397854696597929998) (lf 16712114405) (lf 16712114405))) (node (node (lf 88520954929289) (lf 1117005970372755534) (lf 88520954929289) (lf 88520954929289)) (node (lf 68723839311931) (lf 113256140750894) (lf 68723839311931) (lf 68723839311931)) (node (lf 942147) (lf 5239505895649074839560) (lf 942147) (lf 942147)) (node (lf 9445872513900345000124) (lf 828759099197292592) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 126456052375714) (lf 9297996766251510611992) (lf 126456052375714) (lf 126456052375714)) (node (lf 7121298999747529801888) (lf 9150503897146556252218) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 132506789404873) (lf 6936741458422261956616) (lf 132506789404873) (lf 132506789404873)) (node (lf 3277107) (lf 6936768496512700645414) (lf 3277107) (lf 3277107)))) (node (node (node (lf 11208351879) (lf 3219847) (lf 1153049060572987452) (lf 11208351879)) (node (lf 4362477609) (lf 1080973869248479272) (lf 4362477609) (lf 4362477609)) (node (lf 1695823) (lf 9298239993616737894484) (lf 1695823) (lf 1695823)) (node (lf 62129722695729) (lf 6789194529629104635916) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1204243) (lf 13087014958) (lf 1204243) (lf 1204243)) (node (lf 105015642841239) (lf 1135019267827138636) (lf 105015642841239) (lf 105015642841239)) (node (lf 1108004269683425430) (lf 950360687853895722) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 16577880247) (lf 8707709957593427836942) (lf 16577880247) (lf 16577880247))) (node (node (lf 10805747853) (lf 83565971046424) (lf 10805747853) (lf 10805747853)) (node (lf 1581245) (lf 8855274924974350483510) (lf 1581245) (lf 1581245)) (node (lf 1597603) (lf 6051171642093026263048) (lf 1597603) (lf 1597603)) (node (lf 141304157569216) (lf 855785095008075832) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 57727649128485) (lf 9150503878454858579992) (lf 57727649128485) (lf 57727649128485)) (node (lf 97926681115943859833552900) (lf 7822320312737077985344) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8255266859) (lf 7010564463514253410312) (lf 8255266859) (lf 8255266859)) (node (lf 3408193) (lf 8781713119864653971494) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1138821) (lf 3359067) (lf 6936804530807277813808) (lf 1138821)) (node (lf 1053944578863022218) (lf 11543511080) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1646665) (lf 9298239982621621616704) (lf 1646665) (lf 1646665)) (node (lf 139104396091627) (lf 8560145008904202862600) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 109961364447364) (lf 89620398997528) (lf 109961364447364) (lf 109961364447364)) (node (lf 12550824083) (lf 1135039055815114792) (lf 12550824083) (lf 12550824083)) (node (lf 925775) (lf 950360685840629772) (lf 925775) (lf 925775)) (node (lf 7852679219) (lf 1153029266142167052) (lf 7852679219) (lf 7852679219))) (node (node (lf 1253525) (lf 900825483422752832) (lf 1253525) (lf 1253525)) (node (lf 11511056563710617518104) (lf 900822184887795758) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1007691) (lf 950367285460631602) (lf 1007691) (lf 1007691)) (node (lf 136904835801273) (lf 846766900637040676) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1581217) (lf 1135001674298916888) (lf 1581217) (lf 1581217)) (node (lf 12953575611) (lf 9298077847537477845046) (lf 12953575611) (lf 12953575611)) (node (lf 16443547813) (lf 828750301493657608) (lf 16443547813) (lf 16443547813)) (node (lf 3178773) (lf 140753058922600) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630585349) (lf 3211625) (lf 8781695110963702595632) (lf 4630585349)) (node (lf 8707709976289488486564) (lf 864791188308672552) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1044953874296258696) (lf 1080973869248675912) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 8855504637150434525356) (lf 6789041407241773760524) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1155085) (lf 136350381572136) (lf 1155085) (lf 1155085)) (node (lf 16443220153) (lf 954863188104085558) (lf 16443220153) (lf 16443220153)) (node (lf 1728659) (lf 950356288330924052) (lf 1728659) (lf 1728659)) (node (lf 13724918087124272316500) (lf 140748226936846) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 12282159239) (lf 1117002669690388552) (lf 12282159239) (lf 12282159239)) (node (lf 33539064487979) (lf 954873077803057198) (lf 33539064487979) (lf 33539064487979)) (node (lf 14832804045) (lf 1071972722408276028) (lf 14832804045) (lf 14832804045)) (node (lf 1135045111048913082) (lf 1071947981517602854) (lf 1135045111048913082) (lf 1135045111048913082))) (node (node (lf 11611185285) (lf 7822239225953552613400) (lf 11611185285) (lf 11611185285)) (node (lf 106115691389089) (lf 9298023806540972556346) (lf 106115691389089) (lf 106115691389089)) (node (lf 15503777959) (lf 6494001586253917896712) (lf 15503777959) (lf 15503777959)) (node (lf 3227943) (lf 1153019372147982372) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221798021) (lf 3178869) (lf 1153029269094957112) (lf 13221798021)) (node (lf 34637770743823) (lf 1135009369000722472) (lf 34637770743823) (lf 34637770743823)) (node (lf 112713566560397) (lf 9150666036628746534988) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080995317913796814) (lf 1062937482385784844) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 113259295359110) (lf 136350985904248) (lf 113259295359110) (lf 113259295359110)) (node (lf 34638307680295) (lf 927847087897952320) (lf 34638307680295) (lf 34638307680295)) (node (lf 974871) (lf 950357388916310052) (lf 974871) (lf 974871)) (node (lf 16980549845) (lf 7010555459613533536270) (lf 16980549845) (lf 16980549845))) (node (node (lf 101715094446217) (lf 1080980471888609364) (lf 101715094446217) (lf 101715094446217)) (node (lf 173731159212093) (lf 1135023662652096558) (lf 173731159212093) (lf 173731159212093)) (node (lf 1990885) (lf 6272523563778688778248) (lf 1990885) (lf 1990885)) (node (lf 210014909153390) (lf 1044931881311469616) (lf 210014909153390) (lf 210014909153390))) (node (node (lf 26940786663461) (lf 8855301930079440338968) (lf 26940786663461) (lf 26940786663461)) (node (lf 1597507) (lf 9150512904345811009594) (lf 1597507) (lf 1597507)) (node (lf 136904835899593) (lf 9002776794681489833992) (lf 136904835899593) (lf 136904835899593)) (node (lf 3424567) (lf 8781442903887011250214) (lf 3424567) (lf 3424567)))) (node (node (node (lf 7305658333200028598407) (lf 3506557) (lf 1153052359107919932) (lf 7305658333200028598407)) (node (lf 11216124835161333678120) (lf 954875276826345512) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 131405532717199) (lf 1135043453861691488) (lf 131405532717199) (lf 131405532717199)) (node (lf 141303419363565) (lf 8781442889593360089100) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10134659219) (lf 138549404860462) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 116559776055380) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120901717) (lf 1044951123436044330) (lf 8120901717) (lf 8120901717)) (node (lf 66528306077753) (lf 8781713106670514438158) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14832377997) (lf 900803493189976088) (lf 14832377997) (lf 14832377997)) (node (lf 16980123837) (lf 7527136373262611120182) (lf 16980123837) (lf 16980123837)) (node (lf 7047258181) (lf 6567680476157833232392) (lf 7047258181) (lf 7047258181)) (node (lf 3227907) (lf 140749837697080) (lf 3227907) (lf 3227907))) (node (node (lf 31339370061833) (lf 8855392002071987912728) (lf 31339370061833) (lf 31339370061833)) (node (lf 117111478853765) (lf 9298059838636526469184) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906726091) (lf 6936804508817045258248) (lf 15906726091) (lf 15906726091)) (node (lf 3522881) (lf 8560081977201117233194) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1138823) (lf 3375457) (lf 8707691961886615994416) (lf 1138823)) (node (lf 95119232770189) (lf 100059182383144) (lf 95119232770189) (lf 95119232770189)) (node (lf 7047028745) (lf 8855355999663247949896) (lf 7047028745) (lf 7047028745)) (node (lf 130307900154029) (lf 1153025967338799112) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 2885787659) (lf 13087637544) (lf 2885787659) (lf 2885787659)) (node (lf 8929061901273685835922) (lf 105564659515438) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 794701) (lf 1098994316951322636) (lf 794701) (lf 794701)) (node (lf 16846332147) (lf 1153051256375050252) (lf 16846332147) (lf 16846332147))) (node (node (lf 1745045) (lf 927848738507571264) (lf 1745045) (lf 1745045)) (node (lf 12953526455) (lf 102261024309294) (lf 12953526455) (lf 12953526455)) (node (lf 2056413) (lf 140751649783858) (lf 2056413) (lf 2056413)) (node (lf 9187586568371679461560) (lf 1062939682751217700) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 319523) (lf 918817891967942680) (lf 319523) (lf 319523)) (node (lf 1581121) (lf 1080963973644025910) (lf 1581121) (lf 1581121)) (node (lf 7449944167) (lf 1062937482117349384) (lf 7449944167) (lf 7449944167)) (node (lf 3408153) (lf 140753864228980) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2483200005) (lf 3178861) (lf 1153052358302613552) (lf 2483200005)) (node (lf 8707709976289488437388) (lf 954863182198259752) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13758980235) (lf 9298239987019668127816) (lf 13758980235) (lf 13758980235)) (node (lf 1957999) (lf 8707502790911056789516) (lf 1957999) (lf 1957999))) (node (node (lf 112711552835723) (lf 105564660326464) (lf 112711552835723) (lf 112711552835723)) (node (lf 12684927125) (lf 1135007173199233078) (lf 12684927125) (lf 12684927125)) (node (lf 102762974726248130400632900) (lf 1098994317488193556) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 136905641320661) (lf 6789140487533087719438) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10330428896601853558792) (lf 954875284275494988) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 105015911276715) (lf 1135017065582231598) (lf 105015911276715) (lf 105015911276715)) (node (lf 1810637) (lf 140751649882174) (lf 1810637) (lf 1810637)) (node (lf 68726792364093) (lf 801734202898137130) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 30239724216359) (lf 7084387477402337886232) (lf 30239724216359) (lf 30239724216359)) (node (lf 141300197744801) (lf 900822186498523194) (lf 141300197744801) (lf 141300197744801)) (node (lf 66528037642313) (lf 7010510420318724866056) (lf 66528037642313) (lf 66528037642313)) (node (lf 3244331) (lf 7010609514903689986084) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2617319431) (lf 3252619) (lf 1153055657374416952) (lf 2617319431)) (node (lf 61027123585063) (lf 954868679756480552) (lf 61027123585063) (lf 61027123585063)) (node (lf 130305886822541) (lf 8855392031758801862734) (lf 130305886822541) (lf 130305886822541)) (node (lf 1974385) (lf 1153011673955860492) (lf 1974385) (lf 1974385))) (node (node (lf 3288457225) (lf 138551552737404) (lf 3288457225) (lf 3288457225)) (node (lf 101717107957927) (lf 1116998272247857216) (lf 101717107957927) (lf 101717107957927)) (node (lf 2023641) (lf 950357389050527782) (lf 2023641) (lf 2023641)) (node (lf 991351) (lf 8781442890692871716878) (lf 991351) (lf 991351))) (node (node (lf 119309428007049) (lf 136350381572192) (lf 119309428007049) (lf 119309428007049)) (node (lf 139101174472891) (lf 1117024657037197358) (lf 139101174472891) (lf 139101174472891)) (node (lf 1990887) (lf 6936606350433440595976) (lf 1990887) (lf 1990887)) (node (lf 1720442135784570942) (lf 140749300826160) (lf 1720442135784570942) (lf 1720442135784570942))) (node (node (lf 31339370061863) (lf 7822320290746845429784) (lf 31339370061863) (lf 31339370061863)) (node (lf 1630403) (lf 9298113878533520130106) (lf 1630403) (lf 1630403)) (node (lf 1080992019110461640) (lf 7010555456314998652936) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3359035) (lf 8560118003799113007142) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2751668233) (lf 3441023) (lf 1153055658179723332) (lf 2751668233)) (node (lf 16107577516) (lf 1135019264605519912) (lf 16107577516) (lf 16107577516)) (node (lf 130855776895118) (lf 950356287525617672) (lf 130855776895118) (lf 130855776895118)) (node (lf 141303419363505) (lf 1153019370537369612) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 46730922074131) (lf 100066497658934) (lf 46730922074131) (lf 46730922074131)) (node (lf 9076653868811560468630) (lf 136350985551968) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288921) (lf 140751649718314) (lf 6510288921) (lf 6510288921)) (node (lf 141303956300021) (lf 855771900063236116) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 120958896832660) (lf 1080947480969150488) (lf 120958896832660) (lf 120958896832660)) (node (lf 16980091053) (lf 9298023804341949300790) (lf 16980091053) (lf 16980091053)) (node (lf 7315693605) (lf 8559928836122088685576) (lf 7315693605) (lf 7315693605)) (node (lf 3318163) (lf 1062952876890751036) (lf 3318163) (lf 3318163))) (node (node (lf 1400875) (lf 1116976278525444120) (lf 1400875) (lf 1400875)) (node (lf 7822338331541218279556) (lf 8855355995265201438784) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040943787) (lf 8707691939896383438856) (lf 16040943787) (lf 16040943787)) (node (lf 3227973) (lf 8707664936990316838954) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 90117) (lf 3342663) (lf 1153024870108856362) (lf 90117)) (node (lf 90068884532267569981440010) (lf 11543101480) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6912860231) (lf 9298086860234290741312) (lf 6912860231) (lf 6912860231)) (node (lf 68726792478797) (lf 7231970428395444469768) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 110511187370119) (lf 89620398587928) (lf 1153052362329145452) (lf 110511187370119)) (node (lf 11289668611578869858322) (lf 1080980466318344232) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 7583948877) (lf 950363984107126792) (lf 7583948877) (lf 7583948877)) (node (lf 1153054011731837160) (lf 7010609501709550452748) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1243039678253408260) (lf 918841538850160698) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 31339772715033) (lf 900819985864507438) (lf 31339772715033) (lf 31339772715033)) (node (lf 16711885013) (lf 950367285326413872) (lf 16711885013) (lf 16711885013)) (node (lf 141303956283625) (lf 1153022669609173012) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12819112079) (lf 837764098891923480) (lf 12819112079) (lf 12819112079)) (node (lf 35738356211759) (lf 9150485880549023481910) (lf 35738356211759) (lf 35738356211759)) (node (lf 16443580645) (lf 6789068426640514777096) (lf 16443580645) (lf 16443580645)) (node (lf 3178765) (lf 1071961175657136190) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1335435) (lf 3539297) (lf 8707709976285125509168) (lf 1335435)) (node (lf 130304007577765) (lf 113254932529192) (lf 130304007577765) (lf 130304007577765)) (node (lf 119310502109321) (lf 8855365006862502707272) (lf 119310502109321) (lf 119310502109321)) (node (lf 139104396091565) (lf 1153055654153191432) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9597722763) (lf 107214866432040) (lf 9597722763) (lf 9597722763)) (node (lf 12685041813) (lf 136350985551918) (lf 12685041813) (lf 12685041813)) (node (lf 925793) (lf 950357387439915022) (lf 925793) (lf 925793)) (node (lf 2007157) (lf 765699907113009166) (lf 2007157) (lf 2007157))) (node (node (lf 1253527) (lf 918844288233209928) (lf 1253527) (lf 1253527)) (node (lf 12953526425) (lf 918839882200645678) (lf 12953526425) (lf 12953526425)) (node (lf 1810525) (lf 1071972722139840568) (lf 1810525) (lf 1810525)) (node (lf 8389615675) (lf 801732003874881574) (lf 8389615675) (lf 8389615675))) (node (node (lf 1400995) (lf 1116976278525034520) (lf 1400995) (lf 1400995)) (node (lf 11806208975238779568176) (lf 7379562422871689527354) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16040927463) (lf 6272631650169745866760) (lf 16040927463) (lf 16040927463)) (node (lf 3195173) (lf 1153012775078117412) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074084997) (lf 3342701) (lf 8707718984583891894322) (lf 11074084997)) (node (lf 34637904994343) (lf 864793387331960872) (lf 34637904994343) (lf 34637904994343)) (node (lf 59928551710789) (lf 954875277631717452) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449927727) (lf 747685508469276684) (lf 7449927727) (lf 7449927727))) (node (node (lf 1171471) (lf 116559776604244) (lf 1171471) (lf 1171471)) (node (lf 1098981675520901268) (lf 954865387127341114) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 9003002018649834406084) (lf 116010826072120) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104933028069) (lf 6789149494732342476814) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10330573028832560971784) (lf 954876383787122766) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1126004373065261226) (lf 1117004865827602478) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 876647) (lf 1071986467847127148) (lf 876647) (lf 876647)) (node (lf 141304224719085) (lf 1071950180540858410) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 88859811120682653817520134) (lf 837753100017549336) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 141300197695665) (lf 7822338323837052616762) (lf 141300197695665) (lf 141300197695665)) (node (lf 108807456308923179341512744) (lf 6494019600652427411464) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3162419) (lf 1153049058962374692) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11208302727) (lf 3506553) (lf 1153029269363392572) (lf 11208302727)) (node (lf 4362477615) (lf 918844280247222312) (lf 4362477615) (lf 4362477615)) (node (lf 1062970472097464460) (lf 1080980466318442580) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 62129856913457) (lf 6494019602851450667020) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 401421) (lf 112163272884270) (lf 401421) (lf 401421)) (node (lf 101717107859607) (lf 1135017068803883080) (lf 101717107859607) (lf 101717107859607)) (node (lf 2023623) (lf 1098994318696153126) (lf 2023623) (lf 2023623)) (node (lf 16712130803) (lf 8707691943194918322190) (lf 16712130803) (lf 16712130803))) (node (node (lf 7969822190145161576584) (lf 1135039060579942512) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 139100906021037) (lf 7527109351664846848054) (lf 139100906021037) (lf 139100906021037)) (node (lf 1925283) (lf 1152998479547695112) (lf 1925283) (lf 1925283)) (node (lf 141304157634800) (lf 1071954578587369522) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 57727112241161) (lf 7822338305145354944536) (lf 57727112241161) (lf 57727112241161)) (node (lf 55531042086981) (lf 9298276008120105762874) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449976939) (lf 1153018270757289992) (lf 7449976939) (lf 7449976939)) (node (lf 3326269) (lf 8781496947082539794470) (lf 3326269) (lf 3326269))))) (node (node (node (node (lf 155659) (lf 3424597) (lf 6789203556619568693296) (lf 155659)) (node (lf 1053944578930204834) (lf 109962706092072) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 13490512007) (lf 1116998268757999680) (lf 13490512007) (lf 13490512007)) (node (lf 13429788193594314408012) (lf 9002857859474782650376) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 109960357789828) (lf 918841536568459288) (lf 109960357789828) (lf 109960357789828)) (node (lf 12550856883) (lf 136347495694376) (lf 12550856883) (lf 12550856883)) (node (lf 647241) (lf 950352989259120652) (lf 647241) (lf 647241)) (node (lf 1153054011731804336) (lf 1153024868095590412) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 14295408787) (lf 1080966176089964602) (lf 14295408787) (lf 14295408787)) (node (lf 66524816023593) (lf 1116992771199516718) (lf 66524816023593) (lf 66524816023593)) (node (lf 16711884953) (lf 140751649767472) (lf 16711884953) (lf 16711884953)) (node (lf 141303956185305) (lf 765702107344224292) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12751995022) (lf 94568201322520) (lf 12751995022) (lf 12751995022)) (node (lf 4228341815) (lf 918834385984782390) (lf 4228341815) (lf 4228341815)) (node (lf 15906676933) (lf 765699906710355976) (lf 15906676933) (lf 15906676933)) (node (lf 3457297) (lf 1062977066146562152) (lf 3457297) (lf 3457297)))) (node (node (node (lf 872488965) (lf 3309923) (lf 8560172052492199690288) (lf 872488965)) (node (lf 103915460010125) (lf 136347495284776) (lf 103915460010125) (lf 103915460010125)) (node (lf 972888033719779464) (lf 8855392028460266979400) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 139104127393965) (lf 6272532573176966791180) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 13624270987) (lf 10939531304) (lf 13624270987) (lf 13624270987)) (node (lf 16443138197) (lf 900819992575541302) (lf 16443138197) (lf 16443138197)) (node (lf 1745107) (lf 1062965520066510862) (lf 1745107) (lf 1745107)) (node (lf 66528306045013) (lf 855771899660582926) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 12282159251) (lf 954873085252239432) (lf 12282159251) (lf 12282159251)) (node (lf 1531963) (lf 1135012667535654958) (lf 1531963) (lf 1531963)) (node (lf 6241820749) (lf 950367286131720252) (lf 6241820749) (lf 6241820749)) (node (lf 16980598971) (lf 882796797167697958) (lf 16980598971) (lf 16980598971))) (node (node (lf 1315106069458231330) (lf 7379517368183718068248) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 1441187618913452080) (lf 864793389479493690) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 16577847527) (lf 8560027915313891016712) (lf 16577847527) (lf 16577847527)) (node (lf 3326245) (lf 6936768495413189017636) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221601413) (lf 3342703) (lf 7231979461982978293816) (lf 13221601413)) (node (lf 34637770743847) (lf 102261024309288) (lf 34637770743847) (lf 34637770743847)) (node (lf 59929625468997) (lf 1080976068271931468) (lf 59929625468997) (lf 59929625468997)) (node (lf 132507192058063) (lf 846764700271607820) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 5301985295) (lf 11543511107) (lf 5301985295) (lf 5301985295)) (node (lf 34638441930803) (lf 1135009372222488634) (lf 34638441930803) (lf 34638441930803)) (node (lf 974937) (lf 130856044986478) (lf 974937) (lf 974937)) (node (lf 16712114389) (lf 6494019603950962294798) (lf 16712114389) (lf 16712114389))) (node (node (lf 101715094462601) (lf 1135020368882270286) (lf 101715094462601) (lf 101715094462601)) (node (lf 173727132655674) (lf 116554675683374) (lf 173727132655674) (lf 173727132655674)) (node (lf 106994141370981130044981282) (lf 5460866824533992112136) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445872513899808129212) (lf 846773497706807344) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 126455045701766) (lf 7379562404179991855128) (lf 126455045701766) (lf 126455045701766)) (node (lf 9445602264933595545760) (lf 9298077849736501100602) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 136904835915977) (lf 7010528434717234380808) (lf 136904835915977) (lf 136904835915977)) (node (lf 3309875) (lf 7010555472807673069606) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13355835527) (lf 3375485) (lf 8781713131959281877052) (lf 13355835527)) (node (lf 62126769446953) (lf 1117002666804314152) (lf 62126769446953) (lf 62126769446953)) (node (lf 7449731087) (lf 9298276022413756923988) (lf 7449731087) (lf 7449731087)) (node (lf 7584194609) (lf 6936768482219049484300) (lf 7584194609) (lf 7584194609))) (node (node (lf 3422724115) (lf 131952334995502) (lf 3422724115) (lf 3422724115)) (node (lf 135802505322675) (lf 954876382243618894) (lf 135802505322675) (lf 135802505322675)) (node (lf 1777753) (lf 950362886877184042) (lf 1777753) (lf 1777753)) (node (lf 16577781943) (lf 1153024868229808142) (lf 16577781943) (lf 16577781943))) (node (node (lf 12684894357) (lf 819738698689347608) (lf 12684894357) (lf 12684894357)) (node (lf 16980123837) (lf 9150422830154240180278) (lf 16980123837) (lf 16980123837)) (node (lf 8929278100447367282850) (lf 6124958618387998687240) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 141303889133760) (lf 1044936279357980728) (lf 141303889133760) (lf 141303889133760))) (node (node (lf 31338833158153) (lf 9298077831044803428376) (lf 31338833158153) (lf 31338833158153)) (node (lf 117111747322053) (lf 900825485033406528) (lf 117111747322053) (lf 117111747322053)) (node (lf 7181262891) (lf 8560090965708674318344) (lf 7181262891) (lf 7181262891)) (node (lf 3440961) (lf 6789194546121779052586) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204357) (lf 3440987) (lf 7010591507102250238000) (lf 1204357)) (node (lf 97318390292645) (lf 131952938975272) (lf 97318390292645) (lf 97318390292645)) (node (lf 7047028805) (lf 7600977402648716738632) (lf 7047028805) (lf 7047028805)) (node (lf 132507057873101) (lf 8707718961494147710984) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1138699) (lf 107212585041944) (lf 1138699) (lf 1138699)) (node (lf 16308986035) (lf 1135043453861691432) (lf 16308986035) (lf 16308986035)) (node (lf 6510190665) (lf 950362884863918092) (lf 6510190665) (lf 6510190665)) (node (lf 8255332403) (lf 8707908114877520871436) (lf 8255332403) (lf 8255332403))) (node (node (lf 14295441557) (lf 900827140743299136) (lf 14295441557) (lf 14295441557)) (node (lf 11511308769138242404392) (lf 918836583665713198) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 12765696388744587329562) (lf 1044951123972915250) (lf 12765696388744587329562) (lf 12765696388744587329562)) (node (lf 9445854497302812360920) (lf 855774099891798052) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 12953329817) (lf 819738698689396760) (lf 12953329817) (lf 12953329817)) (node (lf 12953575607) (lf 954863183003811894) (lf 12953575607) (lf 12953575607)) (node (lf 15369543845) (lf 846764700003172360) (lf 15369543845) (lf 15369543845)) (node (lf 3277077) (lf 1071986464424575084) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1409392645) (lf 3228009) (lf 1153049059767681072) (lf 1409392645)) (node (lf 8707655931444491223180) (lf 900819985864507432) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1044953874296242312) (lf 1117002666804510792) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 9298240007368015970476) (lf 6936615359831718608908) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1207006482449645572) (lf 136352529055784) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 12416491669) (lf 100067101638710) (lf 12416491669) (lf 12416491669)) (node (lf 1744981) (lf 950360686377500692) (lf 1744981) (lf 1744981)) (node (lf 13724936101522781798484) (lf 6125057700878335901710) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1253401) (lf 1135017070347386952) (lf 1253401) (lf 1253401)) (node (lf 34638576115755) (lf 109957605818414) (lf 34638576115755) (lf 34638576115755)) (node (lf 16980353237) (lf 1098994320172548156) (lf 16980353237) (lf 16980353237)) (node (lf 2072701) (lf 1098969579281874982) (lf 2072701) (lf 2072701))) (node (node (lf 15369347237) (lf 819738701508034584) (lf 15369347237) (lf 15369347237)) (node (lf 141300197744825) (lf 7527172404258653405242) (lf 141300197744825) (lf 141300197744825)) (node (lf 9076870068535266164902) (lf 6567788562548890320904) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326247) (lf 6936804524210208047140) (lf 3326247) (lf 3326247)))) (node (node (node (lf 7231862348606289805445) (lf 3228021) (lf 1153049060304551992) (lf 7231862348606289805445)) (node (lf 61027123585067) (lf 900825483422728232) (lf 61027123585067) (lf 61027123585067)) (node (lf 130305886871693) (lf 9298239989218691383372) (lf 130305886871693) (lf 130305886871693)) (node (lf 131957436268750) (lf 1071944681640542220) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 1006739465) (lf 136350985551939) (lf 1006739465) (lf 1006739465)) (node (lf 93696104730989123407855638) (lf 954868685662224448) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12618104419557378146326) (lf 950360687451242532) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 16443547861) (lf 7231916388498450808846) (lf 16443547861) (lf 16443547861))) (node (node (lf 101715631349897) (lf 1117009268907638868) (lf 101715631349897) (lf 101715631349897)) (node (lf 12953559227) (lf 131948912312366) (lf 12953559227) (lf 12953559227)) (node (lf 1876163) (lf 6493884492663606050824) (lf 1876163) (lf 1876163)) (node (lf 210014909153342) (lf 1062946279820984368) (lf 210014909153342) (lf 210014909153342))) (node (node (lf 31338833174565) (lf 9150449835259330035736) (lf 31338833174565) (lf 31338833174565)) (node (lf 565315) (lf 954865382027067450) (lf 565315) (lf 565315)) (node (lf 136905372803273) (lf 1153014972222357512) (lf 136905372803273) (lf 136905372803273)) (node (lf 3522871) (lf 1153018272770555942) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1122313) (lf 3359103) (lf 1153055657642852412) (lf 1122313)) (node (lf 132504104607917) (lf 112156629106728) (lf 132504104607917) (lf 132504104607917)) (node (lf 131405532684431) (lf 116009215262728) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507192107185) (lf 1153018271025725452) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12013707411) (lf 138551552344110) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 1117009267364134996) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973385241) (lf 1062965521945559082) (lf 5973385241) (lf 5973385241)) (node (lf 13872496543863466164312) (lf 1153051256509267982) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14832607393) (lf 918817891967893528) (lf 14832607393) (lf 14832607393)) (node (lf 1548461) (lf 864791190456238134) (lf 1548461) (lf 1548461)) (node (lf 7047258149) (lf 6789041405042750504968) (lf 7047258149) (lf 7047258149)) (node (lf 3252619) (lf 855787294031331388) (lf 3252619) (lf 3252619))) (node (node (lf 57728186064937) (lf 9150539907251877609496) (lf 57728186064937) (lf 57728186064937)) (node (lf 125908377247941) (lf 7600977398250670227520) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906726059) (lf 7010591485112017682440) (lf 15906726059) (lf 15906726059)) (node (lf 3547567) (lf 8781442906086034505770) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204359) (lf 3408225) (lf 8781478938181588418608) (lf 1204359)) (node (lf 130303739125925) (lf 102258474074152) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595147973) (lf 9150503904843137646664) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104396091621) (lf 1153029265873731592) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5033271307) (lf 100059182333987) (lf 5033271307) (lf 5033271307)) (node (lf 12685090995) (lf 109962706092078) (lf 12685090995) (lf 12685090995)) (node (lf 925773) (lf 950340894765252622) (lf 925773) (lf 925773)) (node (lf 16443662515) (lf 1153052355886694412) (lf 16443662515) (lf 16443662515))) (node (node (lf 14295408773) (lf 105564055797824) (lf 14295408773) (lf 14295408773)) (node (lf 12416639129) (lf 1080966172666970158) (lf 12416639129) (lf 12416639129)) (node (lf 1728715) (lf 950362887816708152) (lf 1728715) (lf 1728715)) (node (lf 9445854497302006923448) (lf 1071946882005975076) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 352291) (lf 927825091356901400) (lf 352291) (lf 352291)) (node (lf 35738356260921) (lf 1116992771199860790) (lf 35738356260921) (lf 35738356260921)) (node (lf 7047274567) (lf 1071944681372106760) (lf 7047274567) (lf 7047274567)) (node (lf 3424537) (lf 6494001601647080685604) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630683653) (lf 3195245) (lf 1153055656837546032) (lf 4630683653)) (node (lf 26941189349415) (lf 100062001020968) (lf 26941189349415) (lf 26941189349415)) (node (lf 15772278987) (lf 9298276015816687157320) (lf 15772278987) (lf 15772278987)) (node (lf 7584211023) (lf 8781289767206029213708) (lf 7584211023) (lf 7584211023))) (node (node (lf 11610988677) (lf 105564659540032) (lf 11610988677) (lf 11610988677)) (node (lf 16443220133) (lf 864793394579767354) (lf 16443220133) (lf 16443220133)) (node (lf 102762089264516544363790356) (lf 116009483894820) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16712114419) (lf 6936714440123032567822) (lf 16712114419) (lf 16712114419))) (node (node (lf 10330573011789929414664) (lf 112161125564492) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 138001528610995) (lf 927853678659469358) (lf 138001528610995) (lf 138001528610995)) (node (lf 2072797) (lf 1062965523690389572) (lf 2072797) (lf 2072797)) (node (lf 14020088513050675347548) (lf 828755800662409258) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 56628540203047) (lf 7379535382582227583000) (lf 56628540203047) (lf 56628540203047)) (node (lf 106115557171377) (lf 8855337977568157040698) (lf 106115557171377) (lf 106115557171377)) (node (lf 66528037642281) (lf 8560036922513145774088) (lf 66528037642281) (lf 66528037642281)) (node (lf 3260715) (lf 8560136017098110894116) (lf 3260715) (lf 3260715)))) (node (node (node (lf 2617368583) (lf 3375481) (lf 8707718990081450033212) (lf 2617368583)) (node (lf 61026049777679) (lf 105559559241768) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306960629901) (lf 1080977167783559246) (lf 130306960629901) (lf 130306960629901)) (node (lf 62129856946281) (lf 6494001588452941152268) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 122889) (lf 102258474074147) (lf 122889) (lf 122889)) (node (lf 101717107957911) (lf 1135012670757371968) (lf 101717107957911) (lf 101717107957911)) (node (lf 1777815) (lf 950360687585460262) (lf 1777815) (lf 1777815)) (node (lf 8121147447) (lf 1153018271159943182) (lf 8121147447) (lf 8121147447))) (node (node (lf 6789122479188201341064) (lf 136352529055840) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12685107373) (lf 1135039055815114798) (lf 12685107373) (lf 12685107373)) (node (lf 1892547) (lf 7010393326728413020168) (lf 1892547) (lf 1892547)) (node (lf 141304224751857) (lf 828760198708920370) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 26940786663433) (lf 900803494800850968) (lf 26940786663433) (lf 26940786663433)) (node (lf 1663171) (lf 1080966172667281466) (lf 1663171) (lf 1663171)) (node (lf 1117020816129425608) (lf 7231916385199915925512) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3178813) (lf 1153022670817132582) (lf 3178813) (lf 3178813)))) (node (node (node (lf 4899151881) (lf 3506559) (lf 8781713156148537688168) (lf 4899151881)) (node (lf 131954281685164) (lf 113256140750888) (lf 131954281685164) (lf 131954281685164)) (node (lf 130855776862350) (lf 950357387037261832) (lf 130855776862350) (lf 130855776862350)) (node (lf 141303419347177) (lf 6936804511016068513804) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 46730922074117) (lf 107214598307894) (lf 46730922074117) (lf 46730922074117)) (node (lf 1515577) (lf 138550008840288) (lf 1515577) (lf 1515577)) (node (lf 8120901705) (lf 950357389721616432) (lf 8120901705) (lf 8120901705)) (node (lf 136905775554745) (lf 1044923084413141012) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 120958896832652) (lf 1116976278524985368) (lf 120958896832652) (lf 120958896832652)) (node (lf 1564735) (lf 7527172402059630149686) (lf 1564735) (lf 1564735)) (node (lf 7852564549) (lf 8707502788712033533960) (lf 7852564549) (lf 7852564549)) (node (lf 3326211) (lf 1071960076145508412) (lf 3326211) (lf 3326211))) (node (node (lf 10994520702000933650442) (lf 1134990677303361560) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8412634141899923931268) (lf 9150503900445091135552) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16846250155) (lf 8781478916191355863048) (lf 16846250155) (lf 16846250155)) (node (lf 3260741) (lf 1153019372550635562) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 548869) (lf 3359055) (lf 8707718980185845383210) (lf 548869)) (node (lf 102815948431499) (lf 100067101294632) (lf 102815948431499) (lf 102815948431499)) (node (lf 98531217785703672605851654) (lf 954868680561950784) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 68727060930637) (lf 8560136001704948105224) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 110511187370117) (lf 107212584632344) (lf 1153055660864077932) (lf 110511187370117)) (node (lf 11289920815357227327522) (lf 1117009263874179112) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 647245) (lf 1062965519663857672) (lf 647245) (lf 647245)) (node (lf 9445818464107210014896) (lf 8560136003903971360780) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10268876947) (lf 927848738104918074) (lf 10268876947) (lf 10268876947)) (node (lf 66524279136297) (lf 954863182198259758) (lf 66524279136297) (lf 66524279136297)) (node (lf 14564368537) (lf 1062965522348212272) (lf 14564368537) (lf 14564368537)) (node (lf 141303956283609) (lf 8707709960891962720276) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 12819030159) (lf 864785696656195608) (lf 12819030159) (lf 12819030159)) (node (lf 4362592311) (lf 9298059833138968330294) (lf 4362592311) (lf 4362592311)) (node (lf 15638241477) (lf 8707529810309797806088) (lf 15638241477) (lf 15638241477)) (node (lf 3244301) (lf 1098982773421408318) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597579) (lf 3162467) (lf 1153024870511509552) (lf 1597579)) (node (lf 103915728511117) (lf 116553870065704) (lf 103915728511117) (lf 103915728511117)) (node (lf 128106595131529) (lf 9150512912042392404040) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507057627309) (lf 5460875833932270125068) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 11476770955) (lf 112161125400616) (lf 11476770955) (lf 11476770955)) (node (lf 16443220147) (lf 138550008840238) (lf 16443220147) (lf 16443220147)) (node (lf 1728595) (lf 950360685974847502) (lf 1728595) (lf 1728595)) (node (lf 66528306159701) (lf 792721504877281294) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10268893319) (lf 927851487487967304) (lf 10268893319) (lf 10268893319)) (node (lf 16711688377) (lf 927847081589604398) (lf 16711688377) (lf 16711688377)) (node (lf 6510321749) (lf 1098994319904112696) (lf 6510321749) (lf 6510321749)) (node (lf 1007675) (lf 828753601639153702) (lf 1007675) (lf 1007675))) (node (node (lf 1466531) (lf 1134990677302951960) (lf 1466531) (lf 1466531)) (node (lf 1441187619047702584) (lf 7527136375461634375738) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16577798375) (lf 6493992579054663139336) (lf 16577798375) (lf 16577798375)) (node (lf 3227941) (lf 6936741473815424745508) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221568645) (lf 3162479) (lf 1153025970157371442) (lf 13221568645)) (node (lf 26941189316623) (lf 900822184887795752) (lf 26941189316623) (lf 26941189316623)) (node (lf 7315497029) (lf 8855392030659290234956) (lf 7315497029) (lf 7315497029)) (node (lf 7449731119) (lf 765699906978791436) (lf 7449731119) (lf 7449731119))) (node (node (lf 3154239499) (lf 116561320181844) (lf 3154239499) (lf 3154239499)) (node (lf 1098981675118133396) (lf 102266124894266) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 8117540287063797563540) (lf 116011094507580) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 139104933028053) (lf 6936723447322287325198) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 88520954929301) (lf 113262784675918) (lf 88520954929301) (lf 88520954929301)) (node (lf 1126003273486450858) (lf 1135019264605519918) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 942183) (lf 1099008065611399276) (lf 942183) (lf 942183)) (node (lf 9445872513900345131228) (lf 140748898172970) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 127005875298439) (lf 8855274908481676066840) (lf 127005875298439) (lf 127005875298439)) (node (lf 141300197695649) (lf 918836585008037946) (lf 141300197695649) (lf 141300197695649)) (node (lf 108807751456828358694338600) (lf 6567806576947399835656) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3195187) (lf 6494019617145101828134) (lf 3195187) (lf 3195187)))) (node (node (node (lf 13355786375) (lf 3539321) (lf 8707908141265799938108) (lf 13355786375)) (node (lf 62126769446959) (lf 927851479636181032) (lf 62126769446959) (lf 62126769446959)) (node (lf 8707854107422429315212) (lf 1117009263874277460) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584210993) (lf 8560054939110678544396) (lf 7584210993) (lf 7584210993))) (node (node (lf 401417) (lf 113262784528430) (lf 401417) (lf 401417)) (node (lf 135802102669479) (lf 954875282731991116) (lf 135802102669479) (lf 135802102669479)) (node (lf 1630359) (lf 950356289807319082) (lf 1630359) (lf 1630359)) (node (lf 16712130791) (lf 8781478919489890746382) (lf 16712130791) (lf 16712130791))) (node (node (lf 7969822190145161560200) (lf 1135043458626453624) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 16980091067) (lf 7822257256844736544822) (lf 16980091067) (lf 16980091067)) (node (lf 1990851) (lf 5460875831733246869512) (lf 1990851) (lf 1990851)) (node (lf 1157563659344281792) (lf 140749435043890) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 31339370061861) (lf 918817893310365720) (lf 31339370061861) (lf 31339370061861)) (node (lf 97926681079912863791333380) (lf 7527172407557188288576) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315742763) (lf 6789203534629336137736) (lf 7315742763) (lf 7315742763)) (node (lf 3350935) (lf 1153024869840420902) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359063) (lf 7010564485504485965872) (lf 77978150488493595035746308)) (node (lf 1053936882281627786) (lf 112161729380392) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15503843527) (lf 1135012667535917120) (lf 15503843527) (lf 15503843527)) (node (lf 13429788191944845590604) (lf 1153024867827154952) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 900803497552822404) (lf 927848735823216664) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12282388627) (lf 138546787385384) (lf 12282388627) (lf 12282388627)) (node (lf 7584096335) (lf 950356287794053132) (lf 7584096335) (lf 7584096335)) (node (lf 1153054011597586608) (lf 8560145011103226118156) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 14295408787) (lf 900825483422728227) (lf 14295408787) (lf 14295408787)) (node (lf 66524816023577) (lf 1135007169977434158) (lf 66524816023577) (lf 66524816023577)) (node (lf 1117012018828214424) (lf 950360688390766642) (lf 1117012018828214424) (lf 1117012018828214424)) (node (lf 141303956185273) (lf 792723705108496420) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12751913102) (lf 1080958478770372632) (lf 12751913102) (lf 12751913102)) (node (lf 4228341807) (lf 8855355989767643299894) (lf 4228341807) (lf 4228341807)) (node (lf 15906676901) (lf 792721504474628104) (lf 15906676901) (lf 15906676901)) (node (lf 3490065) (lf 1071984265401319528) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1409359877) (lf 3342691) (lf 8781532981377116962864) (lf 1409359877)) (node (lf 130303739076749) (lf 138546786975784) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044945627757707400) (lf 9150539933640156676168) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9298240007368016167116) (lf 6493893502061884063756) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 13624500363) (lf 13087014952) (lf 13624500363) (lf 13624500363)) (node (lf 12685090981) (lf 918834391085056054) (lf 12685090981) (lf 12685090981)) (node (lf 1728707) (lf 1098994317085540366) (lf 1728707) (lf 1728707)) (node (lf 68727329300565) (lf 1044923084010487822) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1237127) (lf 109964249792584) (lf 1237127) (lf 1237127)) (node (lf 34638710399027) (lf 918844280247222318) (lf 34638710399027) (lf 34638710399027)) (node (lf 8389369941) (lf 1044951124644003900) (lf 8389369941) (lf 8389369941)) (node (lf 16846315707) (lf 1044926383753330726) (lf 16846315707) (lf 16846315707))) (node (node (lf 10773348921001831055364) (lf 7527091320773662916632) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 106115691421873) (lf 8855301948771138011194) (lf 106115691421873) (lf 106115691421873)) (node (lf 16040911015) (lf 1153011673687425032) (lf 16040911015) (lf 16040911015)) (node (lf 3162407) (lf 8560081973902582349860) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074183301) (lf 3482023) (lf 1153025970560024632) (lf 11074183301)) (node (lf 25841409253391) (lf 1080966172666970152) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928551661581) (lf 1117004865827766348) (lf 59928551661581) (lf 59928551661581)) (node (lf 1080995317913796814) (lf 855771899526365196) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 13892706443) (lf 13087637600) (lf 13892706443) (lf 13892706443)) (node (lf 31339772796967) (lf 900825490133680192) (lf 31339772796967) (lf 31339772796967)) (node (lf 729111) (lf 17181597856) (lf 729111) (lf 729111)) (node (lf 139104664461525) (lf 6789194530728616263694) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 88520954912905) (lf 116561319559252) (lf 88520954912905) (lf 88520954912905)) (node (lf 1423205656265465914) (lf 1080980466318344238) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1892581) (lf 720652915320127496) (lf 1892581) (lf 1892581)) (node (lf 9335178535360133824700) (lf 855780696961564720) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1035927981061849222) (lf 7527136356769936703512) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 9445602264933595480224) (lf 927843784262795322) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 136905372803301) (lf 7231889363602151653384) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326259) (lf 8560081975002093977638) (lf 3326259) (lf 3326259)))) (node (node (node (lf 11208417415) (lf 3391869) (lf 9003074060844199149628) (lf 11208417415)) (node (lf 7583703081) (lf 1135017065582231592) (lf 7583703081) (lf 7583703081)) (node (lf 12322920480632667160590) (lf 1117024657037197408) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7584161841) (lf 8560081960708442816524) (lf 7584161841) (lf 7584161841))) (node (node (lf 3422740499) (lf 131954482479150) (lf 3422740499) (lf 3422740499)) (node (lf 135802505322663) (lf 1117005968829251662) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510288981) (lf 950363986388828202) (lf 6510288981) (lf 6510288981)) (node (lf 1117028513516142774) (lf 1153025967741452302) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 14832378005) (lf 837753097467265048) (lf 14832378005) (lf 14832378005)) (node (lf 12953559213) (lf 9297996782744185028662) (lf 12953559213) (lf 12953559213)) (node (lf 7315726437) (lf 6272532570977943535624) (lf 7315726437) (lf 7315726437)) (node (lf 1157563659344281792) (lf 1062950677867495480) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 57728185999397) (lf 927825092565123096) (lf 57728185999397) (lf 57728185999397)) (node (lf 125907840344261) (lf 8855337980866691924032) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040960235) (lf 8707664918298619166728) (lf 16040960235) (lf 16040960235)) (node (lf 3473729) (lf 6936768498711723900970) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1335429) (lf 3473755) (lf 7231952435987167510576) (lf 1335429)) (node (lf 97318390292621) (lf 136350985551912) (lf 97318390292621) (lf 97318390292621)) (node (lf 4899512329) (lf 7822338331533634011208) (lf 4899512329) (lf 4899512329)) (node (lf 132507057873069) (lf 8781505937789120135176) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1006739467) (lf 1116999920173121560) (lf 1006739467) (lf 1006739467)) (node (lf 102816619585683) (lf 100067101294638) (lf 102816619585683) (lf 102816619585683)) (node (lf 630857) (lf 950367282910494732) (lf 630857) (lf 630857)) (node (lf 111830139851395719213236274) (lf 8781695091172493295628) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 14295441557) (lf 918839888039215168) (lf 14295441557) (lf 14295441557)) (node (lf 11511308765289750265880) (lf 927843783054671918) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1810643) (lf 1062965522482430002) (lf 1810643) (lf 1810643)) (node (lf 9445854497302812360888) (lf 882795697656070180) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12953329817) (lf 837753097467314200) (lf 12953329817) (lf 12953329817)) (node (lf 12819325111) (lf 8855392018564662329398) (lf 12819325111) (lf 12819325111)) (node (lf 9003074085041038983332) (lf 855771899257929736) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3293461) (lf 140753327358060) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2483134469) (lf 3309929) (lf 8781713125362212110384) (lf 2483134469)) (node (lf 8707709976289488486540) (lf 918834384642424872) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13893214411) (lf 1135017065582428232) (lf 13893214411) (lf 13893214411)) (node (lf 9298226494919463764140) (lf 7010402336126691033100) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 11610988683) (lf 107214598930486) (lf 11610988683) (lf 11610988683)) (node (lf 16443187365) (lf 1080963977670688822) (lf 16443187365) (lf 16443187365)) (node (lf 64327672045637) (lf 950362885400789012) (lf 64327672045637) (lf 64327672045637)) (node (lf 13724936103172250566740) (lf 6272631653468280750094) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 31337759285257) (lf 927853686511222860) (lf 31337759285257) (lf 31337759285257)) (node (lf 94905178124558541550665770) (lf 1080973869248479278) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1810645) (lf 140751649865788) (lf 1810645) (lf 1810645)) (node (lf 68727732019261) (lf 140748629737510) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1026915284114751620) (lf 8855256894083166552088) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 106115691323553) (lf 7600959380553625829434) (lf 106115691323553) (lf 106115691323553)) (node (lf 1908841) (lf 6789149491433807593480) (lf 1908841) (lf 1908841)) (node (lf 3162411) (lf 8560118002699601379364) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1105927) (lf 3277173) (lf 1153051259327840312) (lf 1105927)) (node (lf 61026049810447) (lf 918839882200645672) (lf 61026049810447) (lf 61026049810447)) (node (lf 130306960629957) (lf 9298276018015710412876) (lf 130306960629957) (lf 130306960629957)) (node (lf 131957436235982) (lf 1098966279404814348) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 3288457229) (lf 136352529481848) (lf 3288457229) (lf 3288457229)) (node (lf 93696104730989123407757334) (lf 105564659777600) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1777875) (lf 950352991003951142) (lf 1777875) (lf 1777875)) (node (lf 9298276040563618513108) (lf 8560081961807954444302) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 119307817394313) (lf 131952334995552) (lf 119307817394313) (lf 119307817394313)) (node (lf 106115557187757) (lf 136347495694382) (lf 106115557187757) (lf 106115557187757)) (node (lf 1876131) (lf 6567671468958578475016) (lf 1876131) (lf 1876131)) (node (lf 210014909087806) (lf 1071953479075741744) (lf 210014909087806) (lf 210014909087806))) (node (node (lf 22542605918217) (lf 7527172385566955733016) (lf 22542605918217) (lf 22542605918217)) (node (lf 581699) (lf 8855392020763685584954) (lf 581699) (lf 581699)) (node (lf 9150666052579048063176) (lf 6789194527430081380360) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3227961) (lf 8560090982201348735014) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1677795335) (lf 3383707) (lf 8560172060188781084734) (lf 1677795335)) (node (lf 12886352044) (lf 1080976068271767592) (lf 12886352044) (lf 12886352044)) (node (lf 130855776895174) (lf 950350789967396872) (lf 130855776895174) (lf 130855776895174)) (node (lf 141303419363561) (lf 6789203536828359393292) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 945853788350218387) (lf 918841538581725238) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 9076626847213796245654) (lf 1135023665873649748) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510288969) (lf 1071972721200316458) (lf 6510288969) (lf 6510288969)) (node (lf 13872496543863466033208) (lf 747685509006147604) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 103364831641740) (lf 954846689523728408) (lf 103364831641740) (lf 103364831641740)) (node (lf 16980091053) (lf 8855301946572114755638) (lf 16980091053) (lf 16980091053)) (node (lf 7852630117) (lf 6936615357632695353352) (lf 7852630117) (lf 7852630117)) (node (lf 3285391) (lf 882808891795603516) (lf 3285391) (lf 3285391))) (node (node (lf 57727649128457) (lf 9298113859841822457880) (lf 57727649128457) (lf 57727649128457)) (node (lf 117111747289221) (lf 7822338327135587500096) (lf 117111747289221) (lf 117111747289221)) (node (lf 16846282987) (lf 7231952413996934955016) (lf 16846282987) (lf 16846282987)) (node (lf 3178821) (lf 1153018273038991402) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335431) (lf 3440993) (lf 1153022671488221232) (lf 1335431)) (node (lf 130303739125901) (lf 105557411610664) (lf 130303739125901) (lf 130303739125901)) (node (lf 110514274869385) (lf 9298077857433082495048) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507057823949) (lf 1153049057083326472) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 2885804043) (lf 100066497314856) (lf 2885804043) (lf 2885804043)) (node (lf 12416606373) (lf 116559775957038) (lf 12416606373) (lf 12416606373)) (node (lf 7584096329) (lf 950349690858405902) (lf 7584096329) (lf 7584096329)) (node (lf 16577880243) (lf 1153055654421626892) (lf 16577880243) (lf 16577880243))) (node (node (lf 1237015) (lf 107215269396544) (lf 1237015) (lf 1237015)) (node (lf 16711622839) (lf 1116994970222805038) (lf 16711622839) (lf 16711622839)) (node (lf 2056403) (lf 950367285863284792) (lf 2056403) (lf 2056403)) (node (lf 9445854496202495295672) (lf 140748495519780) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 417827) (lf 954846689523777560) (lf 417827) (lf 417827)) (node (lf 35738356260913) (lf 1135007169977778230) (lf 35738356260913) (lf 35738356260913)) (node (lf 7047274535) (lf 1098966279136378888) (lf 7047274535) (lf 7047274535)) (node (lf 3490073) (lf 6789149506826970382372) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630814725) (lf 3244397) (lf 1153022671622438962) (lf 4630814725)) (node (lf 34637904994347) (lf 1080963973643681832) (lf 34637904994347) (lf 34637904994347)) (node (lf 13893197963) (lf 7822347340931912024140) (lf 13893197963) (lf 13893197963)) (node (lf 7584210991) (lf 9002650696090946486284) (lf 7584210991) (lf 7584210991))) (node (node (lf 13758472325) (lf 107215270019136) (lf 13758472325) (lf 13758472325)) (node (lf 16443023509) (lf 900822191598796858) (lf 16443023509) (lf 16443023509)) (node (lf 102762974726248130400632852) (lf 116009618112550) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664576213) (lf 7010501416418004992014) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10330573028832560988180) (lf 112163273048140) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 138001260109995) (lf 954875276826345518) (lf 138001260109995) (lf 138001260109995)) (node (lf 193520556802136) (lf 1098994320709419076) (lf 193520556802136) (lf 193520556802136)) (node (lf 14020088513050675216444) (lf 846770199171924010) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 88858040197222780681601030) (lf 7527109335172172431384) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 141300197728441) (lf 9150485882748046737466) (lf 141300197728441) (lf 141300197728441)) (node (lf 66527500509225) (lf 8707610875103090622472) (lf 66527500509225) (lf 66527500509225)) (node (lf 3309867) (lf 8707709969688055742500) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4765048839) (lf 3408249) (lf 1153025970828460092) (lf 4765048839)) (node (lf 1450033) (lf 1080969471201902632) (lf 1450033) (lf 1450033)) (node (lf 1062970472097464516) (lf 1117005965339394126) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7584211053) (lf 6936723446222775697420) (lf 7584211053) (lf 7584211053))) (node (node (lf 401423) (lf 102265520603182) (lf 401423) (lf 401423)) (node (lf 105015777091751) (lf 954873083708735560) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728711) (lf 950362886608748582) (lf 1728711) (lf 1728711)) (node (lf 974963) (lf 8781451897892126474254) (lf 974963) (lf 974963))) (node (node (lf 7969714099905612644488) (lf 138551552344160) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1548475) (lf 1135043453861691438) (lf 1548475) (lf 1548475)) (node (lf 1892515) (lf 8559919828922833928200) (lf 1892515) (lf 1892515)) (node (lf 141304224751809) (lf 846774597218435122) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 57727649128487) (lf 9150485864056349065240) (lf 57727649128487) (lf 57727649128487)) (node (lf 1613893) (lf 1116994970223116346) (lf 1613893) (lf 1613893)) (node (lf 1117024664621465800) (lf 8560081958509419560968) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3195197) (lf 7010609516003201613862) (lf 3195197) (lf 3195197)))) (node (node (node (lf 4899282953) (lf 3539327) (lf 1153051262549065832) (lf 4899282953)) (node (lf 16107700401) (lf 1080977167783411752) (lf 16107700401) (lf 16107700401)) (node (lf 1071970524325265550) (lf 828737103797354504) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 132507057856689) (lf 8560117989505461846028) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1243006692703223812) (lf 864793393975787578) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 35737953558569) (lf 1117024660526923888) (lf 35737953558569) (lf 35737953558569)) (node (lf 5973286937) (lf 950360688256548912) (lf 5973286937) (lf 5973286937)) (node (lf 141303956300009) (lf 1062937482922655764) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 120958896734348) (lf 1134990677302902808) (lf 120958896734348) (lf 120958896734348)) (node (lf 35738356244535) (lf 7600959378354602573878) (lf 35738356244535) (lf 35738356244535)) (node (lf 7852564517) (lf 9002650693891923230728) (lf 7852564517) (lf 7852564517)) (node (lf 3350935) (lf 140750106132540) (lf 3350935) (lf 3350935))) (node (node (lf 10994736881380318601250) (lf 9150666008041444212760) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 8412670170696942895236) (lf 9298077853035035983936) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15772246187) (lf 9002839845076273135624) (lf 15772246187) (lf 15772246187)) (node (lf 3293509) (lf 1153022671085568042) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 90119) (lf 3375445) (lf 1153025969620500522) (lf 90119)) (node (lf 129205167038635) (lf 102266124582952) (lf 129205167038635) (lf 129205167038635)) (node (lf 13893181639) (lf 8855392024062220468288) (lf 13893181639) (lf 13893181639)) (node (lf 13429788193594314408036) (lf 8707709954294892953608) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 83572078723204) (lf 878301993096364056) (lf 83572078723204) (lf 83572078723204)) (node (lf 11289920813158002606098) (lf 1135023662652096552) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 6510207049) (lf 1098994316682887176) (lf 6510207049) (lf 6510207049)) (node (lf 1085498367919587504) (lf 8707709956493916209164) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10268876947) (lf 102265520914490) (lf 10268876947) (lf 10268876947)) (node (lf 66524279136281) (lf 100062001020974) (lf 66524279136281) (lf 66524279136281)) (node (lf 16711885001) (lf 1071972721602969648) (lf 16711885001) (lf 16711885001)) (node (lf 141303956283577) (lf 1153024868632461332) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10738647182) (lf 900814493675225112) (lf 10738647182) (lf 10738647182)) (node (lf 4362592303) (lf 7600977392753112088630) (lf 4362592303) (lf 4362592303)) (node (lf 15638241445) (lf 738678308946083848) (lf 15638241445) (lf 15638241445)) (node (lf 3293453) (lf 140750240350270) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597587) (lf 3228003) (lf 8781505959779352690736) (lf 1597587)) (node (lf 130304812916909) (lf 6442827816) (lf 130304812916909) (lf 130304812916909)) (node (lf 128107668906121) (lf 9298086864632337252424) (lf 128107668906121) (lf 128107668906121)) (node (lf 139104127590573) (lf 720654015100207116) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13624254603) (lf 113262784528424) (lf 13624254603) (lf 13624254603)) (node (lf 12013838485) (lf 837769597792239670) (lf 12013838485) (lf 12013838485)) (node (lf 696403) (lf 950362884998135822) (lf 696403) (lf 696403)) (node (lf 68727329415253) (lf 801728704132038670) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12282175639) (lf 954873077803057187) (lf 12282175639) (lf 12282175639)) (node (lf 16711622809) (lf 105559559241774) (lf 16711622809) (lf 16711622809)) (node (lf 6510321741) (lf 140751649833016) (lf 6510321741) (lf 6510321741)) (node (lf 16980599027) (lf 846768000148668454) (lf 16980599027) (lf 16980599027))) (node (node (lf 1351717) (lf 6863008534118911098904) (lf 1351717) (lf 1351717)) (node (lf 1441187619047702576) (lf 7600923351756606799930) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15638257863) (lf 6789140484234552836104) (lf 15638257863) (lf 15638257863)) (node (lf 3260709) (lf 1153014974101405732) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10000375941) (lf 3244399) (lf 8707709980683172020280) (lf 10000375941)) (node (lf 61026184060967) (lf 918836583665713192) (lf 61026184060967) (lf 61026184060967)) (node (lf 5167947789) (lf 9150539935839179931724) (lf 5167947789) (lf 5167947789)) (node (lf 110620845065368920025317422) (lf 792721504743063564) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5301723147) (lf 11543511075) (lf 5301723147) (lf 5301723147)) (node (lf 1098981675520786580) (lf 1080966176693944378) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 9003002018649834406036) (lf 127557510103144) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16980582645) (lf 8707610878401625505806) (lf 16980582645) (lf 16980582645))) (node (node (lf 84122774184073) (lf 1080977173353726030) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548349) (lf 954876376337989678) (lf 1548349) (lf 1548349)) (node (lf 942187) (lf 140753327775852) (lf 942187) (lf 942187)) (node (lf 9445872513900345131196) (lf 801737501433020464) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 100066766635142) (lf 9150422813661565763608) (lf 100066766635142) (lf 100066766635142)) (node (lf 141300197630113) (lf 8855355991966666555450) (lf 141300197630113) (lf 141300197630113)) (node (lf 136905372803303) (lf 6789167505832317108232) (lf 136905372803303) (lf 136905372803303)) (node (lf 3227955) (lf 6789194543922755797030) (lf 3227955) (lf 3227955)))) (node (node (node (lf 10134610055) (lf 3187075) (lf 8781695117560772362300) (lf 10134610055)) (node (lf 7583703087) (lf 109957605818408) (lf 7583703087) (lf 7583703087)) (node (lf 1062970472097415308) (lf 1135023662652194900) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7584194665) (lf 1153014972490792972) (lf 7584194665) (lf 7584194665))) (node (node (lf 1225005487863463944) (lf 10939531310) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 105015642841255) (lf 112161729544268) (lf 105015642841255) (lf 105015642841255)) (node (lf 2023575) (lf 950357389318963242) (lf 2023575) (lf 2023575)) (node (lf 16712130743) (lf 1153022669206519822) (lf 16712130743) (lf 16712130743))) (node (node (lf 3959644171) (lf 94568200863768) (lf 3959644171) (lf 3959644171)) (node (lf 12953559213) (lf 837769592691966006) (lf 12953559213) (lf 12953559213)) (node (lf 1990819) (lf 720654014831771656) (lf 1990819) (lf 1990819)) (node (lf 141304157634752) (lf 846777895753318456) (lf 141304157634752) (lf 141304157634752))) (node (node (lf 26940786647049) (lf 8855355973274968883224) (lf 26940786647049) (lf 26940786647049)) (node (lf 97926681115941660810297348) (lf 7600959383852160712768) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449960491) (lf 6936777487219280986120) (lf 7449960491) (lf 7449960491)) (node (lf 3375425) (lf 1153049059096592422) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1106053) (lf 3424599) (lf 1153019372953288752) (lf 1106053)) (node (lf 8633913990596238000266) (lf 116559775957032) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 13893165191) (lf 9150666030031676768320) (lf 13893165191) (lf 13893165191)) (node (lf 13429788193594314358860) (lf 7231979435594699227144) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 109961364447366) (lf 954870333587488792) (lf 109961364447366) (lf 109961364447366)) (node (lf 16308953267) (lf 1117024657037197352) (lf 16308953267) (lf 16308953267)) (node (lf 794703) (lf 950357387305697292) (lf 794703) (lf 794703)) (node (lf 1990771) (lf 1153025967607234572) (lf 1990771) (lf 1990771))) (node (node (lf 10268876933) (lf 900825489529700416) (lf 10268876933) (lf 10268876933)) (node (lf 66524279021593) (lf 864793387331960878) (lf 66524279021593) (lf 66524279021593)) (node (lf 1007709) (lf 950362887414054962) (lf 1007709) (lf 1007709)) (node (lf 141303956054201) (lf 828752502127525924) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1319065) (lf 1116987275789402136) (lf 1319065) (lf 1319065)) (node (lf 4228309039) (lf 9150503894947532996662) (lf 4228309039) (lf 4228309039)) (node (lf 16443547845) (lf 801728703729385480) (lf 16443547845) (lf 16443547845)) (node (lf 3522833) (lf 1099005863165591656) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2483101701) (lf 3178857) (lf 8707908134668730171440) (lf 2483101701)) (node (lf 6936768500368374268044) (lf 837769590141796392) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8560262138234951729288) (lf 9298113886230101524552) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9298240007368016167084) (lf 6567680478356856487948) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 909820592747806859) (lf 131952334995496) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 12685090965) (lf 927841590339813430) (lf 12685090965) (lf 12685090965)) (node (lf 1990867) (lf 950352989795991572) (lf 1990867) (lf 1990867)) (node (lf 13724936103172250681444) (lf 1071944681774759950) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1499287) (lf 1080973874818842696) (lf 1499287) (lf 1499287)) (node (lf 34638710399019) (lf 927851479636181038) (lf 34638710399019) (lf 34638710399019)) (node (lf 8389369933) (lf 1062965523153518652) (lf 8389369933) (lf 8389369933)) (node (lf 16846250171) (lf 1062940782262845478) (lf 16846250171) (lf 16846250171))) (node (node (lf 1315106069256880132) (lf 7600878297068635340824) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 106115691389105) (lf 9150449853951027707962) (lf 106115691389105) (lf 106115691389105)) (node (lf 16577781927) (lf 6272640657369000624136) (lf 16577781927) (lf 16577781927)) (node (lf 3211559) (lf 8781442902787499622436) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221666949) (lf 3359091) (lf 8707746009480191049784) (lf 13221666949)) (node (lf 61026049810471) (lf 1116994970222805032) (lf 61026049810471) (lf 61026049810471)) (node (lf 130305886871749) (lf 1135019264605683788) (lf 130305886871749) (lf 130305886871749)) (node (lf 131957436268774) (lf 1044923083876270092) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 13892706439) (lf 136350985551907) (lf 13892706439) (lf 13892706439)) (node (lf 34638441930791) (lf 918839888643194944) (lf 34638441930791) (lf 34638441930791)) (node (lf 974919) (lf 950352990869733412) (lf 974919) (lf 974919)) (node (lf 16980549861) (lf 6936768483318561112078) (lf 16980549861) (lf 16980549861))) (node (node (lf 101715631349909) (lf 1080980469741125716) (lf 101715631349909) (lf 101715631349909)) (node (lf 173731159187514) (lf 1117009263874179118) (lf 173731159187514) (lf 173731159187514)) (node (lf 1925349) (lf 6124949611188743929864) (lf 1925349) (lf 1925349)) (node (lf 9445872510601273245884) (lf 882802294725836848) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1035927981061849222) (lf 864774697781821464) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 9445602263833815416992) (lf 8855364999165921312826) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 132506789388489) (lf 8707628889501600137224) (lf 132506789388489) (lf 132506789388489)) (node (lf 3359031) (lf 8707655927592038826022) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13356032135) (lf 3416479) (lf 1153051259596275772) (lf 13356032135)) (node (lf 7583834161) (lf 927853678659469352) (lf 7583834161) (lf 7583834161)) (node (lf 113813078204559) (lf 1135039055815114848) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507192107241) (lf 8707655913298387664908) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3422773267) (lf 136352529055790) (lf 3422773267) (lf 3422773267)) (node (lf 7010591510958326464662) (lf 1135020367338766414) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973385289) (lf 950367284923760682) (lf 5973385289) (lf 5973385289)) (node (lf 2039929) (lf 8707908115977032499214) (lf 2039929) (lf 2039929))) (node (node (lf 12684894349) (lf 864774695634141208) (lf 12684894349) (lf 12684894349)) (node (lf 139101174472877) (lf 7379562420672666271798) (lf 139101174472877) (lf 139101174472877)) (node (lf 7852597349) (lf 6493893499862860808200) (lf 7852597349) (lf 7852597349)) (node (lf 3187075) (lf 1071957877122252856) (lf 3187075) (lf 3187075))) (node (node (lf 57727112224777) (lf 954846690329395224) (lf 57727112224777) (lf 57727112224777)) (node (lf 112713432342661) (lf 9150485886046581620800) (lf 112713432342661) (lf 112713432342661)) (node (lf 16846266603) (lf 1153019370268934152) (lf 16846266603) (lf 16846266603)) (node (lf 3506497) (lf 7010555475006696325162) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 8560118009296671146032) (lf 1597573)) (node (lf 130304007577771) (lf 138550008840232) (lf 130304007577771) (lf 130304007577771)) (node (lf 57729259970569) (lf 918844281589432392) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104127639725) (lf 9002866866674037407752) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1812045835) (lf 11544059944) (lf 1812045835) (lf 1812045835)) (node (lf 133603213598867) (lf 102266124582958) (lf 133603213598867) (lf 133603213598867)) (node (lf 7584096333) (lf 1062965519932293132) (lf 7584096333) (lf 7584096333)) (node (lf 16577896691) (lf 9003056020057410568204) (lf 16577896691) (lf 16577896691))) (node (node (lf 1220741) (lf 918841539252813888) (lf 1220741) (lf 1220741)) (node (lf 11511308769138242289688) (lf 954865381221548078) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 1810635) (lf 1098994319501459506) (lf 1810635) (lf 1810635)) (node (lf 9445854497302812229816) (lf 1044925284241702948) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 303139) (lf 900803493190025240) (lf 303139) (lf 303139)) (node (lf 105565935583414) (lf 9298113876334496874550) (lf 105565935583414) (lf 105565935583414)) (node (lf 1892455) (lf 1044923083607834632) (lf 1892455) (lf 1892455)) (node (lf 3375385) (lf 140753461575790) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4630618117) (lf 3342697) (lf 1153051258790969392) (lf 4630618117)) (node (lf 8707709974640019669132) (lf 927841584031383592) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15772262603) (lf 9150666034429723279432) (lf 15772262603) (lf 15772262603)) (node (lf 9298240007367613317292) (lf 8559928838321111941132) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 13758472331) (lf 105564659515427) (lf 13758472331) (lf 13758472331)) (node (lf 16443187349) (lf 1116992774689718326) (lf 16443187349) (lf 16443187349)) (node (lf 64327135043605) (lf 1062965520469164052) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104933028083) (lf 6493992582353198022670) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 48932092846089) (lf 954875282128011340) (lf 48932092846089) (lf 48932092846089)) (node (lf 105016045559987) (lf 1117002666804314158) (lf 105016045559987) (lf 105016045559987)) (node (lf 16980353229) (lf 1062965523287736382) (lf 16980353229) (lf 16980353229)) (node (lf 68727329366077) (lf 792727003643379754) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1368103) (lf 9150404799263056248856) (lf 1368103) (lf 1368103)) (node (lf 141300197744817) (lf 7822320309438543102010) (lf 141300197744817) (lf 141300197744817)) (node (lf 66527500738601) (lf 6936723444023752441864) (lf 66527500738601) (lf 66527500738601)) (node (lf 3195179) (lf 1153022670682914852) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1006706695) (lf 3309941) (lf 1153052358839484472) (lf 1006706695)) (node (lf 34637770711055) (lf 927847081589604392) (lf 34637770711055) (lf 34637770711055)) (node (lf 121509793800333) (lf 954876377143345230) (lf 121509793800333) (lf 121509793800333)) (node (lf 131407344877774) (lf 140748226920460) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 122893) (lf 138550009159804) (lf 122893) (lf 122893)) (node (lf 105015777091763) (lf 1080969475228827712) (lf 105015777091763) (lf 105015777091763)) (node (lf 1777863) (lf 950356289538883622) (lf 1777863) (lf 1777863)) (node (lf 2023543) (lf 8707655914397899292686) (lf 2023543) (lf 2023543))) (node (node (lf 119309428072601) (lf 131954482479200) (lf 119309428072601) (lf 119309428072601)) (node (lf 12953559227) (lf 138546787385390) (lf 12953559227) (lf 12953559227)) (node (lf 1925351) (lf 6789032397843495747592) (lf 1925351) (lf 1925351)) (node (lf 210014640652350) (lf 1098975076840013872) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 57727112241189) (lf 7600959361861928157208) (lf 57727112241189) (lf 57727112241189)) (node (lf 1614019) (lf 9150539925943575281722) (lf 1614019) (lf 1614019)) (node (lf 1117024664621465828) (lf 6936768480020026228744) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3277113) (lf 6936804525309719674918) (lf 3277113) (lf 3277113)))) (node (node (node (lf 2751537159) (lf 3408255) (lf 1153051260133146692) (lf 2751537159)) (node (lf 131954281685164) (lf 1117004865827602472) (lf 131954281685164) (lf 131954281685164)) (node (lf 113813011087502) (lf 950352988990685192) (lf 113813011087502) (lf 113813011087502)) (node (lf 132507192074417) (lf 8560090967907697573900) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1220629) (lf 927848737836482614) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651826838) (lf 131952938975328) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120967257) (lf 1098994318964588586) (lf 8120967257) (lf 8120967257)) (node (lf 13872496543862660726840) (lf 792721505279934484) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 120957017686156) (lf 83569326489624) (lf 120957017686156) (lf 120957017686156)) (node (lf 2072765) (lf 9150449851752004452406) (lf 2072765) (lf 2072765)) (node (lf 7315693637) (lf 7010402333927667777544) (lf 7315693637) (lf 7315693637)) (node (lf 3293443) (lf 1044938478381236284) (lf 3293443) (lf 3293443))) (node (node (lf 57728185999369) (lf 1080947480969609240) (lf 57728185999369) (lf 57728185999369)) (node (lf 8412670172896167502018) (lf 918839883542921280) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040943819) (lf 8560117987306438590472) (lf 16040943819) (lf 16040943819)) (node (lf 3195205) (lf 8560090984400371990570) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1597575) (lf 3490145) (lf 7231970450385677025328) (lf 1597575)) (node (lf 103915728511141) (lf 109955994992680) (lf 103915728511141) (lf 103915728511141)) (node (lf 128106595147913) (lf 7822347338732888768584) (lf 128106595147913) (lf 128106595147913)) (node (lf 132507057823917) (lf 1153051256106614792) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 2885902347) (lf 100060054863912) (lf 2885902347) (lf 2885902347)) (node (lf 12416606357) (lf 11543511086) (lf 12416606357) (lf 12416606357)) (node (lf 794697) (lf 950352989393338382) (lf 794697) (lf 794697)) (node (lf 16846315699) (lf 738678309348737038) (lf 16846315699) (lf 16846315699))) (node (node (lf 3691192343) (lf 1080971125838446656) (lf 3691192343) (lf 3691192343)) (node (lf 136902151184567) (lf 1135009369000722478) (lf 136902151184567) (lf 136902151184567)) (node (lf 2056395) (lf 1044951124375568440) (lf 2056395) (lf 2056395)) (node (lf 2056315) (lf 765703206855852070) (lf 2056315) (lf 2056315))) (node (node (lf 1351843) (lf 83569326538776) (lf 1351843) (lf 1351843)) (node (lf 35738356228145) (lf 9150666024534118629430) (lf 35738356228145) (lf 35738356228145)) (node (lf 7449927719) (lf 140748226887688) (lf 7449927719) (lf 7449927719)) (node (lf 3522841) (lf 6936723459416915230756) (lf 3522841) (lf 3522841)))) (node (node (node (lf 9463472261) (lf 3260781) (lf 8707709977384637136946) (lf 9463472261)) (node (lf 26941189349391) (lf 1116992771199516712) (lf 26941189349391) (lf 26941189349391)) (node (lf 8634004080183119200394) (lf 927853679867445324) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449960527) (lf 1152999579327774732) (lf 7449960527) (lf 7449960527))) (node (node (lf 13758734477) (lf 109964250415176) (lf 13758734477) (lf 13758734477)) (node (lf 846777896962130068) (lf 918836590108311610) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 134705007206597) (lf 116009886548010) (lf 134705007206597) (lf 134705007206597)) (node (lf 16980549875) (lf 8707601871202370748430) (lf 16980549875) (lf 16980549875))) (node (node (lf 84628054252196339615170568) (lf 1117004870861127756) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 855787295844221098) (lf 112156629106734) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 843877) (lf 1062977069569114216) (lf 843877) (lf 843877)) (node (lf 14020088513050138345532) (lf 855777398426681386) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 88859811120685952419553314) (lf 7600896311467144855576) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 106115557105825) (lf 9298059835337991585850) (lf 106115557105825) (lf 106115557105825)) (node (lf 108807751488355205487820872) (lf 9002758780282980319240) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3326251) (lf 8781496945983028166692) (lf 3326251) (lf 3326251)))) (node (node (node (lf 9597689991) (lf 3424633) (lf 8560172059089269456956) (lf 9597689991)) (node (lf 35737416622121) (lf 1116998268757737512) (lf 35737416622121) (lf 35737416622121)) (node (lf 990904631520952460) (lf 1135020364117311566) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129856946225) (lf 8560036924712169029644) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 3288440841) (lf 102259078152238) (lf 3288440841) (lf 3288440841)) (node (lf 105015777091735) (lf 109962706288712) (lf 105015777091735) (lf 105015777091735)) (node (lf 2023635) (lf 950367284655325222) (lf 2023635) (lf 2023635)) (node (lf 974951) (lf 1153019370671587342) (lf 974951) (lf 974951))) (node (node (lf 7969822190145161576596) (lf 1117024659922944112) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16980091067) (lf 7084387493895012302902) (lf 16980091067) (lf 16980091067)) (node (lf 1990891) (lf 8707493781512778776584) (lf 1990891) (lf 1990891)) (node (lf 141304224686273) (lf 855781796473192498) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 31338833174537) (lf 9298059816646293913624) (lf 31338833174537) (lf 31338833174537)) (node (lf 46734412161093) (lf 1135009369001033786) (lf 46734412161093) (lf 46734412161093)) (node (lf 1117024664621449416) (lf 8707655911099364409352) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3244349) (lf 8560136018197622521894) (lf 3244349) (lf 3244349)))) (node (node (node (lf 40134926082057) (lf 13087014947) (lf 1153052362060709992) (lf 40134926082057)) (node (lf 131954281685164) (lf 1117005965339246632) (lf 131954281685164) (lf 131954281685164)) (node (lf 5302231113) (lf 950360685572194312) (lf 5302231113) (lf 5302231113)) (node (lf 141303419347121) (lf 8707691942095406694412) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10182981044251920580612) (lf 878307492936286266) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 35737953558553) (lf 1135043457082949752) (lf 35737953558553) (lf 35737953558553)) (node (lf 8120901657) (lf 950362887279837232) (lf 8120901657) (lf 8120901657)) (node (lf 141303956299961) (lf 140748226986004) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 10805764239) (lf 94568200912920) (lf 10805764239) (lf 10805764239)) (node (lf 35738356244527) (lf 900819987475267638) (lf 35738356244527) (lf 35738356244527)) (node (lf 6778560549) (lf 1152999579059339272) (lf 6778560549) (lf 6778560549)) (node (lf 3547567) (lf 1044939577892864062) (lf 3547567) (lf 3547567))) (node (node (lf 10994736874783047434250) (lf 9298239960631389061144) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8412670172895966150788) (lf 927847082797678656) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9224444023324234301610) (lf 1153022668803866632) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3342661) (lf 8560136020396645777450) (lf 3342661) (lf 3342661)))))))
set_option maxRecDepth 524288 in
private def p34029 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2844392852d234e475c50286e123aa0e2c8cf8752a3ab13b425384bd01ee47528ebc393235d46662859198a3ab05e429c9196a3970d24296918f10da21bc40d91ca8f3313cc2538798a2ff05f48bf82be8fa71fcc3e951d3903e20843f751d18a0e174c38d519fa33e20228e7c819238321d443951ada35a47040c88a08a38328443658a0f211a206443a88730d8e285c39091c1238a28148e6c6e7025e0a2c18e82f2a38b1b841c28752a35b1b2c50791a70d4646b48e28a17142214ec8d191c781ee05e28e2c6cb141e1c848e391c52381472e8468a10a38f06240978a050dc21c843658a0f238e47261c78a02a38f1d4c8e2c87310ea284440c908ca38704440bc51c186f60e543a986e1140946fe0898178a37b0e548d751bb870e280a8d3d1a70d96283a8dcc4f90a7946de3a991b590e621d43f383a4a36714a48c791a110da132c43791b1903614f2087c10f020b041401451af825e06228d6c5251421469e35191a7142146ae2038430a34f14941a3837706ba469a8d4c86f10d9469e50b8a070e461cf4856908ca34b1b1c50b480b90c2202a8d1c4a709da12f4858d0b121194686390918f0ea621b48cfc86f10ed1e6625e813d101221bc3cc519d8246057a8cdc73d0a7a42b6856886ca333049c0af519789322832361c6b70d8615aa8cac6f52327207c4108862a32321d43f3518f8e421cf28c6c27704ca3d628c5ca031412022c13a8263083e33042745189824606220d6c03d0359461e28085350989461629883eb0989460e18684ff028146063908754a2ff01240da45af8b6216bc274517d8bf2193a0e6c1a10b6207322b1c5630aae018c0e5479d90c620843ce517b8f861e828bcc5810bad45de2c08630a2eb011c01451738be6029410e820ea2b70b3c2cf915aa2e3003c06051318b5a19cc32747a5a2621e928b7c50709d145b6034806d031945ae0d282e70b5207228b4c5e704aa02740ff47b78b5244823d6c05b049a065c3d681c10a7e150c0d5915722c51eb60cb87ad0f5e219c43487a10f6e06ac2a09162a2cf28641458a1aa2cb019c27447e190921f828b1c09d049a07fa8b0c679076e09f28afc1a505ce07228aec79310921e9a8adc19703a609640df5159815208321f4c3d3089a0fa28abd0fb0f411ff640b87fc88b744743d041af832e06ba229c45308b614828aac4510a41454e2f2860ca2a30ebc13e514f8cb644a28a6c40b0051452e1e984b707cd42262f39088a293065c2be81aaa28f1e9442c87df0695451628084e8a28719bc2ec5141806a44fe0cb8573035d073603781cca16f013c85b47158e2a136438e483390b220ca89ec5a30bda19bc3274271874209c289dc5370e911ed63dc877321b11dbe3b787b4a273157c32751378b4619d4327513583320b3414251338b1a18ba898c8590fbd44be2fd8520a25b216441e43ff87ae11641ff445587a615ec25b83e8889f115422785208f87219c3e1479f82821dfe3bf879e90af147c23146b38d6604043bc8856a2571f1c42c87b8a253178c2cc86070a9620e443388248e8f1d1c28c874ea24f0f5c1ff4775907e1dd43f08350a24b168c2eb51238ff621564248854a24301a40e5511f838e072400c85570421210e1d0834a8efb1df4421511d90ce1eb288dc5a30e06175a3d8c8390c111dce3b987b0905b152c3be882ca23317940fe51178cb2193a2f8c5ef0be2148288ac5ed0c9d444e13887ad10ce1f02888c56b005207142b580290dd604c417b510f8f5e21a43db50f9833e44340da854d0a9e43e2886c00f0022072c2ab820ca2171f0c3b7c76f22131f6c1a551078be60832882c0eb05051f263ba87c8a20702641a581fb220343ec3ed50ffa1f61e0a87ec3d700a2164c1fd479587ae01442c983fc8ef31de43ca50fb90ce1ed23e2c7af10d21f1287cc1cb00320832233c4db05ed1186233851708c143de30690f5816621043c3c8170f0d43ce28090f18a6a131a877c03307ae02640cd833101d608043da876f0f061e440598101088212cc1ff50dfa1be1ed2876c78521d721643fc50df8ede437a874c0990165439e0cf80510b2606d2872c83d21c721643d250e18af200e40d750df8f0602ca413c773104e152a86ec5f90419436e30486378f6a219c41c46338c66153c31b50d98336016c12681c0a1a7434c86c8c19090a308a86cc49b0922304a86bc30b06020c344b550d5860a0c3c4d450d3894212542458c40a1a301642ce81c0a19f0dcc0d88117058d433634d85830da9432e6ff86f11c45432626a80ab0a41431e05485f30421177e1d4885f10c21faa2eec5df0a9a1772862c1dd03a236aa861c421083613a2860c5f90ca142fe19c82990abe084285ec5fb041942ee2fb864ca1730d14219c72f0e5a15aa216c43309ae10b285bc3d70982163c1ff45f78bee17d429050b58a120582859c50902c542c640d90af90de2022856c86f103542ae21e847ca1530e5458350a789a21d4a852c407086a11da851c40708f54286395874ca13f10d422e509d9b6237540f08ddc8cab17e410846538caa155c329509b8642142c0b14165841a17ec2fe852082b7059426d815aa133179430350978b32179c323509582520632849c6170c4e15aa848c4ff060e1bd2847c6610cba4192846c4ed0a4a14f2845c0a70a4142260cd8253065e07f2843c1970359) (ReplayFast.packedGroup 6 0x14641a05231894e1aa425e522d8da2131a90ec3490749482e0828a15142213dc9168a170a5214f440c887510e6042c097810b243a06249058a06a45f03940a0522d821604bc90e8189140e482c439887510324234507922b82324692914c6d9070246da90fd191074d483e1c083a4a417041450a920986f6481e36c87250ea5479e186919b8db21bd2879c6f30ea2196c39d4a0da15e2172501c6d92341042e50183690215282e27b8a058a52466a44bc4ab21e5042e5088a030322042c50b8105142a281436d84f70a5214f440f882110c6282c0bc8897022242444b34a0b820a285427b810b142e14a429e881f1042218c40d886f1012280c0c88a050db614d429c8a0f141a129c35484b9097a1bd484883df01ee0bec4b38a0b024614240af51bf894e0f7c25c489990ea1f3a44bc10b142e041450a86a90232283a19ac535237d042e50181911422041450a84f714060dc429d8a05112e22648f3817b02f2259c02380f7023e0c1c09e87970f3621d443087cf10e6207419a908d06f6283c0c4818b021604b40518028a3cf280c1b8853b2385471e8e0885a901b21d440684d2940728140828a1514120c0436d8a1109ee471c4b38329023e280c50b85290a7a207c40e882110c21fbc431879b212204f435186a901ee283c25585350992439c163834706ba479c1d24a03942228145048385140a28248e38967240e21d43e7811f020a285418086db05a60a045028a09238e259c903887510e6041450a83010db6280c8e2871f0e4a281c1b28340a40f047c0828a1509ee0c0436d885b0f2e20648489183027a423424c86a300f603dc5078a0d23fa140450551c7831e471a878c4ab21e1481625591ff8226141426351c7940a041450a8a09060248141948f7114221d9c0828a09240a0ca44b3853b140a041450a830109fe047c36d83851ed2471c43a87cf10e61d4c28787250a7a281c41191ff0fe31fcc3f851c78fce1e5c1d2813d068e471a902c105240a1d9c8f7c1112349280e0828a1509ee0dec3a9850f0a7a207c4108a030fde478e13183a8a34b14ec1bb8178a32f01ec0a0518d8da214cc3a4518b8646056a509c43508e91f6636d872507161d163a98359a39e14f219ac105142a1b6c3a9871f0e421c9450b8a0706b2488c1c8811d02460d044b38281060e0b4a082ca11234a4634082875d142e14a48f7881910ea21cc39081910e8a475c5024105820a141c8f04105820a2814373920f234a0cd438c474f895e1482239c5a90bb10cd62519207142504160828a09031e1d3c4b34277a11600a2082ca09020a280c8c5896704ee141c5058275011e098c03d8d8c84ef0414097921d140e1c940c48a0306f6061c3738a09231a483c8d288970e3209dc3ad85c7142e4484294834905ea47bc1408819103e21d441087d910e61fbc90f833484ef280c5048a1304ee18f41328cc11eaa13a42398652a31704bc0c386e7241e4694285909b23321c64020805f23150416504918d241e28141c29197142e1d6c082896705fe48247b487252416281a8c6d18d0322463450891a5241e1c541b483cf240e09e22e6c5c70b9a1c9c3a4518d942228248c691a5241e063c4b3874f140a1b9c8f187168e9f0bfc3a7518da34a483c7b8922912ce0bfc50286e70e2e140c507908d1032207c43a882110e61fbc915918d142d480608b81b4a31b1c848d2920f1ee248a44b382ff140a1b9c38b84db0e2a225c9008187243a0dec5038755140646341a485c7074e44841238f34a45746949078f710e2a0ddc7be874707423d6433e918ca453483c8d292278a161c5c273811102bd184637387168b9b1734308856aa39301ec09d47458dc24722308c6110e521d12912c4e724470e440c452218a66131a082ca13241e142c091815f02c6010450488971132061c501827700be099431e8f550ca60334082521f8eaa09041d3521d872a06228e4d1c90ea5483e192920e8fa321843e8521b903a4866430879aa42f181484252158dca1b8c2b5520f94120bec508874f241d484e0858028a41b14ec39583650e911d3e1c2920d074a0ea41a3826f1426465c50b875b0e9d465e8d287210a5247148e791ee8e9f469429d874f0c42465a8dac385236a47128c8d19110e5484635787df10a72164429520f863a2812905c37b072a280c5029209241a1c841d48a1704ca482a906d1a50fce1fbc43a882110e6207c8e2850f23dd482e3ad8a12a41313e48d2811f238a21cc43a87e70f2e20641d2813d23de0d1c07b852302f148069008188a40f174c8f052059412280c13a920384c63d62900cf87025e0e1450251ff86f60e541d48a0514061b8408f8757048e0b528fec4ab0a62131a8fdc35d02f947e625584c689870fac26151efa11a14f450784eb09f212ac29a91eea3ef3d5479b824f1e4147d629487e710d60e9c335873e9e9b3da41d08f4ca3e712ac26151f19042207a8c6ca130732463450151ef92ce47b608984c6a3d713cc09e51e986ee1d228f3c37d140d47960968091881613a2047c08f001e02428f1c5071422478624f8a0aa3bf0bfc1d451438b4616048a151dd8d761b242b551db84ca0ea28ecc28b067d475639183490e79472e1458340a34f142c0af51a5a34e46928d6c63d0ea9469e8d68a070d461b2c50791cb1412064435191ad140e1b2c50791cb1412)) (q (ReplayFast.packedGroup 6 0xfe21fdc3d707f508460d182108417068c105420d8346083214cc1a505312616093909a90df0e5408548098322475a3dbc1a322e51e6e0d087b68e3b084c87c45b78052043c090815c898f141c2e98718841f16dc107810515aa1c743cd9277130a0c0c55486e70a0e174c38d8ad5130a13e43ad8adb0a5214f440d886f10120c0c55486e70a0e174c263871915a61a8c25384b907ba123c92484288f372a6456a471d930a041403c8ad509f22a6455d8dff011e141c2e9871b0e3a1b9c554811f0c360504569879b0d8a218456d881d15a314a429e4abb95aa2a644c2810500f213e43ad8adb0a5214f440e88610f36050408e84d1023e1d14554837b031a49dc373837b05ee0bcc283837b11720a3484e8d009533128c56b45cd8a761b1c1bb85cd0e2922ee28184c78a6a12ac08c84c6916f102427445b795aa083c2db898509f22b6c294853d063a2aa408f82fb103a21843cd814110e701e408244c78d96131a30dc4f90f3e42322dbc61b0b6d1f3e21a84628c37140c5698985020a186c566807f05f613e418e8aa9211a047c3cfc79f1045186e28385b7930a041417d831d245a2aa4569908d103221d43e7811f0dc22a62107cad5130a041456c861b041e2b6c29485b72371207e8e386f48b6f49d4280927315a5083e56a927715aa083c1948ad9130a48b4569908d103e20844318105061e13e436c86f70dea16d409786a3103a21843cd898506ee14ec0828079027203dc0be85b7007e021c205805f08520634873923c8b6f10c4203848f15a1083e56a850115a62614194810515b20c3c27c908d103e2074410886110c61e6c82789850a022b4c846881d10c21e6c40f882110c6206443a887306ee14ec3998105061e13e445b88b91176196436c86f70dea16d42db86a30d4a01e409c80f702fa45fc0078019018218843a6871f0a3e1ca439587530ea2117455d820f2252108c6e7832f1c0d45fe8bf9279807e021a8bfc4db117222f421690e700960b1416b828d091e063401480cd15a1186e56a861b22fe49de24f8acca2ff14045698ad915aa2614082917f24e62b6a8bfd17f15b1413e56b85bb209d45fe846881d10c21e6c40f882110c6206443a88730a76136c26c8105130a0c3c27c88b90db21bd4351837700f2050409c811f01ee12dc55482c722fe05f4873828b009237d455d808700c61c9417b837b0ea5186e082898515b22b5430d8adb24eb14a49398ad3095649ec082830f09f214f440f881d10422184431879b24ed49ce27c908d103e2074410886110c61e6c93c461ba4e6261456a8ad90c362b640828ad70b76149418784f90a7a207c40e882110c2218c3cd904fa4ea1bda30dc6d915aa14940828985061e13e429e881f1042218c37a86f70d4a1aac3518ad50a4a261427c853d103a21843cd881910ea21cc1bb86590a761ccc08288b7117222ec03c81410272047c07b84b715520b1c8bf817d21ce0a2c0248abb036a1c9430d87512252413a93dc5350d4604642635279861e1aa493bc6f524eb1344920527395a648b629a84ab023248b2938c40709d149be39087690e7a174c3518718a4db107c2744a9994222a62935c395025e0bca3ccc303023e1e62934c4b71a1144b630487f9a25a1fe2926c1b91fc946e656691b9103e2074410886110c61e6c2dec4ff061e01fc2de924ca4cf48640a05265a3220ea2931c7290e4e15aa930d21b0271497e27e8140a49b49340a0525da3c22a5a914c7252451496e37b885b24b321d443987528f8f21643e352578e4a0e2c3708752a4ab1b9c190871aa4a70c14928c6db0ded493e13081b91e41285e2828a168977129c25d524d89a21bda925c30b075149262038ad0a21b140c886524785fa09ac1d452018582480416152458fa20b523bbc00d102e1dda50bc6d1142d43760d190dca48707447a4524180f2050291dc1f71b591fce25380f709791e3e3f9878e900b21d440251cb8e560d7c3638748a20f1cac1af91ca8287068c88341398286133409c4a11871e284291bc8990fcd488690c87eaa427123c575510d89564432907c4cd09960b52261c4ab0985461625591849a0322e40828a9904ea448413085af0b5a340467282531a0d482e26d84e70e2d3f167e28ec104aa3f428f6c5bb0ded478612f91bb870e0ea2886c6c5244142760548069221a44842ad8028942f12ac29991ec942b3f340fb909c942306e416a4a0f8c4214dc3a6486d8dea0bc6178886c941b46a43f44a0989fe48da503ca0d0de9041608281912415259e0848117005105ce08d9212821704bc0c64105820a285450884f724162824085834702e605ac1bb8a170a5214f440d881f10de208443687ef2376281c8ea86a30d52283c25584c70a0a259a8ddc35d0215259e4b3830d241d042e0828a151422282427b86d90216281c39283810ea61d144398a1710ea2064846853d141e148c25581190da2131c28091e0821748ec5088a092376041450a86d909ee042c3a28a170e56472a91fc0bd02f947fe255853523fd48ee1bd8105142a284427b810b0db21d1450b923b140e1c943a9887310ea2064846853d141e148c25581190da2132487382c7247b0b5c16247458a521c843a2523b872a042a8bfd17f0586164415f523986320f2a91bc13d0f3a1bd2178c86f10b90bbe17784e705e148d6282815ea467) (ReplayFast.packedGroup 6 0x3e6a9b0c4990946279a9afc19102f520d627b853c879b06441b883cc8b37033c0668028880b0f542cd8405106a170a8c2c04d00a21312261c5010986461435180f714114d7628091aaa6b713fc09e4a098db62822939d27303154d66849874aa6af14641a153558e421bd48e38750a6a70ec47ac5095a12a06349a8c4e5025a11dc9a7c43d00514d362809184a69714042185349848a3cc29a3c047009613129a2c7230e794d0e05180d0a6830d5c1e6533fa10e4cf62e1933b902a1eaa99ccf471e960cc479b53378a3e117299ac4a313894cce370874495ab149456a533183224cb295bd2b707c94cb629d932ca65f04a40c4532d86e205e28cad1950a794cae29b862b0e954ca6311874aa64f18ec3ab511f825a447a503c6a9140e12e2992c55f0c614c8e1ab8178a643438c3c2531f845e2aa411c531d8c4608e298ac4f726294c6e3118230a633013c89353178a1e14f298ac4f109fe27ba2d3c5a70b4a13a2989c4ed09e613bc4ed49f393e613e463252eb8b064baa988c19b03594c3e0d587a58f4a0d42986c6210c460302985c11f02794c261ef84ba903f1c8440f875295330d0454c833ea60f00441065305843a050a981c2070ad54c063e9887ca53713c4354852d2535282608f8a08a5ff413c97ed1c724ad4bee7138d6701be3a9297cc77d0c114bde310909ea5eb0a2c91952f38a6e188422e52f18d521bd2308c5070ba610a218fc31f0c2100363ff800ca5df18f43ab52ed815200a2975c5810e8d4ba63708745071e2a72973c8110fe944ce2f99132a5cb1c941c68752a5b74b6c3a352e3861e4902970c0a504194b7e44c8796a5bb018c93c52db8cfa1c5296cc53b23954b5e0229126a5ab0f6c29052d38b221b52968d1f121194b3e85f919321194b363b091d0a59714ec3ae91caa5931aa43ce52c7871a46b2958d2b106954b163eb831285430a841a052c38b124b062f6856aa57f464c827480f901e1ff41f250f38e421b6487952bd8322020a95dc1b5001e072a95cc1af256f1ffc3d552b58b160fea959c0cd030d134e37084d310f14ac641387dea55f163c1fb52ada3e214f2955d29902f94aa62718430a54f049c0b152a5880e11d2951c6e30d4144a62c783fc998f32ec65e81d7198d2b5689484bc959b0ff42c584628107020c566849f15a94a8629c8178a53b4a3c3a651638e56458a3d8c8110f612b3e3709104917b1a8c906420f8b26449a041c20f02222b549508083159d22e615f90cd058d020e45c88bd041e021404185090a724a740bb8179016e00a409080f50536057a950c20f02224a7410785090246057294fc1250b6d4a760c7820ea537281c25e529980960fea94bc0cf030d4a5605180c0a52721dc85784bca5230adc1588178a51f147c232528d808a0222945c6c70e294a2602f80888123019c0485287a4c614823f9c6a30fe54a1626886f4a507138c38d5281808a00fc230527f886e15aa147c6e9051e1a8293ed08b018149ee2b592778876192423a5275851621bc939c341067e1cbc569526f8bc615b42e188258c12209441852558e421b643a85251867a1482924c041011148f62ac86d4851b04ac1465173816e45ca8ebc0a921b91e768b4879d209d46e636c875288e317dc238843ea3630c1c92851a3880e11da8ccc5012459461e1bb874c959f1264567517f8e421cea8b9c43908bd45a608f83070281218636c8744826304c4430516386ca1d328acc4bb225342bc8d8512182321b5288fc1290051446636c91058e421d4a146c28d01e9440e2b99086a1f304a407a50e18b5a073a86ac37b0319434626490fd058d431e3bb880ea18b45ec14350bf8d52413a85ec37b0e89427631e838f0ead28462c283f690eb101c214486980820114262486780ca13a2430c12b0051217e399926e8b9b1d6c2e648598336440a0b2c1a302c9213e3708a10909b14948d147d989ee1f62425c1a5217d06b62bf81ac9093068c88f48458332458a1f4c57707d120ee18590d4906f076c862419d833a4412415c1e321a120a60cd91189043065c87041bd833206f2143c19d050d0a160ce8284851306741444283833a0a0a0e0c199038106fe0cc81be83ff066c0ff41fb833607ea100c19b040107f60cd81fc8407066c10143e587a60f921f3c3d307cd06ae0cb81aa897b129c25e44b9894e12e20d4c19703511e36410878c8ee321643b847d590b21f523fbc8690fed1f7643487dc8f4721a43d1482590d220ea3c5c84d0f15134e43084d29003218442f469590ea1a523f2c87510011dee3f2877a902f1f9442548158fca20da3ffc7e50ffd101640b84048f03205c3c047d790921f5a3c9c8490f25204643388109027219c4224695909e1a522a5c8290a952046412854a901f20ac2a54513902a144a401c8130a252006408851289a7203c2694405900210123bdc803080900363bd800c8ee31dc4006509b8b3a070e0cc81c28987140429884c2a123063c8c4504f8db64242680c50b24a92b6e190919895b312ac8c344558076115256bc19b22d12b4e0d19158957706848904aa98346431a54cc1a3217919560d1865487ef0f5c1fb43fd87ae0ff2350c4af0d4103d625880f4836b067c0da41cf8342073a104c1a30411072e0d081ca839306840e441c78342071a264c4ab0991131625584c4887f0f6c21f43f987ae))) (q (q (ReplayFast.packedGroup 6 0x119a984c53b265121b64369309290b04440c78123030e0da4191918b2716467402f803f28fb142404553e586ee51f2996c6d925c921b6436930989323022436c80910da12644fb8b99186213fc183932d01ee20245cc86db12aa255c0c883690232521408b8c6318de14ac984853b100e4d7c8e094890722495c5ed532d90122e6436d8191265a31bc9f28c630a6a522e1b4817890db202424c89f7173213fc183948b18c6046429a8191265a225c0bc8c6f0d460d1c297886ca91720245cc86db023e0c1c4aa895703220da4a459485022e31bc29d935f29120e445a98bdb24ae21e43e8884f1511522e4048b9903224cb463786a9209e216c8e08c6f22320e3c5a954898312062c05193d094130c1c504518b832a04448c5548780c6022a8cac6d92329521607b81192536318aa41d1c1223143468fc850121a1520687e84c8a5274a4c3a9547f833e0afaa3ec53b02321b44868547b870e499488c547984ca1b6431e83872831283650683a6a46f0ea491b82d2a8ef0e049329456a8eb13fc18686f685e30bc439d504381760dcc08b8174a00b02d40bd4ff99ff24014821833120b53fe6a3a9001065a3fe2a3ac333065e40faa39c3d9095a13a294fc4db253d51c6148946f824203d2a36c4d509c2057aa35c1a503420bd2828d0591e0612dc8285469886210aca33c585224d519602f803f01154ed609393b4a8c70b1c15f869b053151861ae91c2a3430e041a491a0a2eb0ddc8d2810922ea05eaa2fc53506ba517608c8178a3431b6429586a923414f9629783df140d4f4609680f100514f060d093d0a73306849f2537183d24f029aac6d926a94b8e27f92e28f3b13fc3ce44718a2e11c288dc58322354dae020936aa36307b49cc509d8dc242728b4c57326e127ce98a89f28ef713fc8d8469589fe45a2254c4a90d290f561ea877aa8930daca2454298b1e50a2a2dc72123894db62d1936ca6cb048c9b25383887a4e0a9c3c53b270d45ce29c9172a8b30e5488341ad832e06b21f4c03707d1514e0919452a8af1c941c091b8a69f1cac1af918c88f311ec23c840f269d51560c78178a8a7064c911514589564512a28c52108e302ac238486d8db221b48c7519d831e4672a27c2c7057e1a6c36a544d87ae512e29a811909893d367a6839b073a3d22a24c75d288f1b1c3a3544589f213cc4a654438ec20f3aa20c53b02f550fe0888adaa6ef14d49bb543d86ce0f3a7e6c3d726ed3e8639885209b6304440ba45b98b72255a41bcdb11f9a20dc7d081e71b75082e1058230a87714ec1ed84ad28731cac29054378c224bcc249d4370902124c4925437926a121c49152f387ae0f6c97953778a0a4ddaa1ac62306ea1d1a7e6cdb11bba3eb40ea8fcc8c230f5c1ec8610a86714d426254318a1612b41ec86e7024e13a2a17d305068950b61118746a8570c349ad542989820ff22fac5a30bea15aaa13d1cf24ad4bf627f92fd23615096007801901810ffe025858b07fd508e5fb9421892a2faa479ca5f14b21aa453048f191e223cc2b54aed8c8a2bb295dc5a90b0e4aeaa0fc2a7068150760d281a306894c160529304a83717fc2b5482b833220aa359c6910d6545ee8bd8288a8330ea48c88756a6d301249b454178a9e06d2a0ac587282701240da53ab855a4eaaa08c5a90391503e3488288a81b16a416e81c8a817161ca04c0430369501e2ab8630a80b19f413f54038b5245e633d9178a80316a40e75157a2ae06ba9ffc5a900c6073a9fec5e503fd4fee0318086a7f31eac3be860698072cac3228c02a7ef42649fac63715ad4fce198820122020d3a9f8c5ad03914fbe083828ca7db01a40e353eb8bc618229f4c46b212d4f9e020808aa7cb16a49e853e380c6072a9f0c063038d4f7e03193dd8b52072a9edc63d0c76288a9ecca290c8a29f29ebc45b27754f5627a8be8a7a71f0c14253d18396007c2b553cf80b24eca9e6c063279716b40e553c9859e06fa128c251013a07fa9e3c05903854f162f381fea7871264242849518414f062b986630b324cf40d553bf8cc64ef62cc85c2a777016c12d93b2a773018c01453b784e61d8a9dac31b02c54ece2cf81c0a76318642b553af8c461daa9d2c5f927494eb60548654a7570acc0be53a9857a05f29d3c6e109da1d129d2c5ad0cad4e8e0e085c3274320543d9539f8cb2194a9cec5ad15754e6e01a81a8a73307a40f78dd4a72f0b0426082bea72b00bc843539380de01a423b4ad38be6085c5695391a1ca18229c7c5990ae64cf49c6c035210d4e2e0ca8174a71319143aa538786ca05ea9c2c5ed0c5947ce030814724911b1628185330d8a47ca206c64b081a11d21f9c531086a18741f9845ca707033405752878a6e4a1a9c0c4250b0a01141fe514f8ada453a963c725258d4dfe29c80bf02f9082e1058211014a08e29bec69122694dee0228585084a0fea9bccf931eaa19a47c65377822613127eacfd51f6a3e840ef8daa9fab3f540e981eb1b753f566fb81d51fb13e6e2c5858f0e8d36c66d881e903ba07d46d04db19f3607bc0eb8db09f373e6c6d24deb9b2e3cb40ea8f169b6737ac0f781d71b6537ae7ea81d51bd54dd6163937381e60a629b8c1d703554dbe12581fca6db19bc8bc45b992b616e4496536b829a021a9b4c58d03694d9e1989006a6cb064c0c45363833e068c7d34f9b83c6) (ReplayFast.packedGroup 6 0x465aae1c36d017e4d7aae0c81923824b1aadfc05f268556f608b80bb02f956ee1159414ab7303ac07e55b7804a005c06055b58046005406055b3887611f2ad8c26904da2ca2010c01b00420342841c6630cd2420aacbc2310e9a42843948210ab2b5654acb55af8cca198481954ff8a7210d4a7f548982d25222ad6c56d0b3a106433385c2ab57054c04355a981520842ad3c01101a156961378b08a83f0ae4a0f548b8322522aad1c1232716462c1b48111030e00fc9509294aa1b1404a86548b8a6a0464a4555a18146021ca378028ab3f0dc4a179386ab3b134492c46f589fe0c3437a5239872648e2acdc50b0e2d566602d82450381565e7868f0f03e63c5aacad59503d207947b555959ea207b47a455938dc20b52ac8c53b0e560d943a5544786ea511a8edc38323b55066322838704c650623e2c8192382515c41187f11132207418686d9023e0e1416a87570752091c3e2558f85ba071aac6c41707c9562eaaa8beb09423022ac4c385243e516a90ec37d243954660889330a5a74b4c1614a0b8d52282a8bfc52909ee1b6488c917f10f2199ca8c5567a85653068e3945a953302dc05f8a98a2ab4554ab3509f89da427a88dc67522354d462fe94c089870c1c261412982524d42964c4f12591561e19292ccab0b10dc2ff528389ae4a0aac1c2fb0751184e21a872b283a184aac0c5ad22f9184e3108a0d0c261d342c7954aaaff04448fd557d8c4a11921b0c36126fd55ee27a84ed183d496692c87e6a3eb47048fa471b8b961c6aabcc3db07ae119239fc7210e7d55de17e83a8aaeb47c456855738606213a635c5290a4a31aaab6c0792ad9217e8e8850710bd47f628191fcaae3174c216556f8aee431aab6c303028128363978649141955ae27c8ad0941b10d45068a12a82f13dca0b5569861a0c2c4b9556786ee14ec08c86d12556458aab1c5cf2ac55596024949aaa570c2ca9555638b9215aaab0cad1211a2f62aafc439015d55763158236aab7128c5a652d5895a4b52aacc62508c54b4e96982beaaaf123c5f35555893e554e2518beca8ff0694a3f55518c561d32aa4c37326fd42b6391852915a242b439f47fb8f261fea84fc5250971131625884af05310fd61fa84c48c2710d4206909f0c3a184c3a751558e561b448aa47dd8fba1eba8aac5390956552408c91550991553e084828caa9b10d4952554b881a1d3e2b584330e9d552608c91faaa8f0ddc368811925561d1aaa2c5c908590a5614a80f484ef13840928276aa87169c2eb525b8e4a496aaa0c31b0222056aa9fc3311e81494e2dd9252aa7b162c893553b9e3a074479a5535aa6a3dc2a9cc579035554de180830d136550a60279428aa6b3d641d08f7ca82f216ca0b8862aa670d3c3f0883eaa634ab43f7525b8db2496aa97cd9f1e3a075479a5471820e51c2a96c4f70fce1fbca0bd1c123e2505aa95c25f075154a60ed93ceaa4f0e6c1cf8f4aaa4b05cc44b55239e9a3dcaa90c1a503460cfa7cdcf9b224d547e1bc9004a97b14cca5e551d80d2073aa8dc7671ee14e2e08883692715546640086f2a33f44648cf9230a2cb01ac8b255178d820a3a77ec6331df9538e02f8028a5e313c497854e1977e538c5e55417a62e46e2566cacd08bd214613194e090232044428420d8092029410c94170419545684688230fe2478aa89c57f035d54461ae8178887f422c21f550f81ee4a6aa86c3f110d24d1c8c28052aa1713dc56852318a5a48c2a84c3eb26ed541e13483aaaa030d84a804a0d89ba148239ec3490e46283439e5505a3a62b42a81c5392a0302fc0bd54ff8c4a02fc2315285899a4a12a7ec30b04d20ea2a7dc2631665329667e80dd194953e67398de301a63b6aa7bc6eb116d526e10c949aa9eb098c1348a26a9e7162c1fb54f18a760d940be54ef868e0e8aa76c6cf0d7e15aaa75c3770e95177e2ef86f4a9d30d0ca73c5fd087d51ee131947aa9cb03dc0be514d87b245321eac1c107aa1ecaa71c3df17b153861378b5aa9bf1f14a6ec7eb0751536e3119162a8571b6c18086f48f8b0c3440092190fa21dec827942b23060b4c16a869101d61f129d7d3af22c5536657b8265153d09aea6c8b5304d6289aa6cc25f04ca2a223e2c2890f8a20aaa6ac11929a9535e28c817ca89f0b1c2c4944ea9ab1b4c87854d3900a11b2a68c51b08f9533e2d781cea96b1534a5a46ed8ab6159437694729f4315942b083db1f4117562a9855b0ba953362ad81ca8abb15542ae85d6a99716ec7c8420f80a2083a9bad37505814aae29a84c9112e527c95554c986d20f3aa63c54d0dd91a7634e86eca98b071c0e4806d0b5d530e1988ffca98302b410853258aa24c92a5fc19f034608baa5ec6d121a152ee26c84db05e952e61db8f70a46313c491854b78be618b2a5ac5570c5952ce2f98210a96309cc1e754af8e6e41f2a56c4d909b60bcaa55c05f010d3bf677e8f6ca953153c2af86d4a827164411094129dfb3bf409a8d98a94f00fca52c21529350bae2c7804b224d0ba617582e909d1520e29a82b5290145fea41886b22fd528e1148632a9430a0415f549f8b12162c264549d8aa2157c316549b814a0302a4cc80b1005525e29a9481912e5202a4ac5890da9524e18386db10021f4482782d30d460a0416154918f16039aa47c5350991523632b868aa65318542b5446789b2)) (q (ReplayFast.packedGroup 6 0x4b6e96d83ce8ae300c42b8564989de12f292fd6131b6d01fe03f925eac8f3c240f48f2cac8b079c784564385ba4fc2b20c4f92adb047cab6534183224d02a17d3ed031547eea1791faac7f486c985563d8b0219bc31753a18b0a4a6286cc59d21b120ae2cc85c3105e4474127882aa1b3170c9d090d8ac770cac14c5639902a170a8a5c03b229558de030814b010d4e8e0eb859d00b64e8aa07c0eb281d45de33e9176ac6b011495a508b857a05d23fdc7fb020518ce20880888c6318cc318853b0e52422a359c4b7007603ac359563384d255da1b1c62306c558c6280808eac5f0c34a3b53e782e644329c5d38b27cd568688f84e8aa8f1c943aa446d8a2211b2a82c263074d483e3e8920ea973098c18092bfaa5a0ea2910c5252bed47f61a49505074d4636278881f8d521b6440f4cd799fa33ec1668cd6974333fc39b8d08973f017c01f95a097331b9c17a4b958a761b4408c84c906ee4634aa3874708b2535a5c0d2bf10692dd629b862b06c52b563548ad496d3488409c4ab58d9647f251ec6390ea926d62d385d8917b58b45ba94b917022074400962d16ea2ad45cf962f136a0c3451e8ba10ed61b64a3b86f5117a2da25c0cb99147a2e84846849f172a46645c0562f947a2e84b15c18f23dd2ad655a91bb831e57ea55ad62d16ea26d445d8b952376208c3f89633156946ee8468b98956b58b455a8b74961304648784ab5a97246ec5844a3d956a28f2a84c6d722092ad6b168b7504d22ad40888b992a12208c3f88b8d29fa0ea45cf82fb0a1646725c6c37b21212ad6b168b75156a58bc5b489b5061201e4b158b9502320d845c68499173158aeb178b690a5a13cc5cc926101ee0d84b1554dda4325372a84cad1211a126424f84f9172a2e345c09509136958beb168b752c5e58c2a83c3092a0d58c6b18962d16ea0d240c78b99136a14a427c853d10461fc41d29633861228f2b18d62d16ea0e041a4832b156a0dcc1cb8f72ac5f0dfc584478d8f1a1fbab16cb992c56570c55a562b89322e32b14c1952b45570e29c95c2a53f4a7c0b14759871a19143928758ac4f14e405f845ea53b14dc315929cac4b141c21855018a725402b11c53902f55886514838d1499550e2c39542ab1b06940d082ee8ae315c4ac6561f8016001c16682872c3b15140e155c78b3e179c12795c68a87447487d90d90a862112b0dc4d709ca13742d3841f0bb158660c78186ac2f1b643ab5615a0e2400c1278fe4940714b43548a02824b049494b5261a4c214f28dac3012369569600e802380460342a97c0b321fe07faa5cc2632b49528672380d31b1943b687680b2a717049443352938666092c1688b0084ef048413b51cd872a47328b5d52d074d423e2d285a721860ff428185dca10317642eb86e722dd1aee84790670cce41aa18fc31f07222c6218fd08122d62d5418f938b25261aec4cf811f0e4a1b8418f83ad076a0ebc1bd8a2706061d4c43c87d102ea0b4ca0994a0a5271aec4cf87250dc245ac5aa831f0d460dec07b86cb169614b42799292827f0c0c03c813ea95f41247e081d31fc94e2e3638b568d770b24195916b16aa0c7c1d683b5075e1aec9c591a702420a628b5d16b29714e2e088938b28260afa8b5ca27060a42061c98b06863f0eb41da83b7075e0c7c8b5871516aa2a7c1398223144e2d4c3a385bb16ae3dacb0a94af2101532e82c873720a94ed61c88393053145ae18f83ad076a0edc8b58223244f19f413c516b9f323df43a38f950e6e2d5a18fc3ad076a0edc1d782c129722a7c1398a2716a6532c8b593b516aa489c4cf8303160e0c7c283808f2a5d4ed651386ef060a0c3c2ee8b07133e14249da841f199a0ba2a65c71529962d52b0ad0730de241a2b09c1eb03be3e7ab08c03d2c1f4ae41f254b9875e0ed4a5c560d8a6e18ac8b1560b82a20104a5556098af24e32b03c2470c8d581627c8744a913049c17953d18312062c08b948927a205ec0549356ac070e440c883caaaeb55d44385601822e52228d6c7212359511e311875b288d218627b8860a55b54c41d3481189964ab2358c8110d6111b6267846c846708d415c8232abff01bc0e5521d8a5213e4a98921cabfb12bc27455fb8246469e0888327234d57e618e85ccabef13dc1ac9456abeb0e5484851cb8eb6472aaf9c397212157c608f8307027957be17f91b4aa4f1b6418691b6aa470c3491443638e560d8c3a5549f8d92160438a525b871a496a407c3d3101d3d36a918f4d2a4e3d9a3dac7b5108945ee0fd81fd0006002c2a0854722f606ba8fcd49f099247e422c85012531506e25684af0a361474a0d46b58af61ad2af6c58507f909462f28250abd7111420a83e4abd343ec4145123801603f235ac4b72296448c35a55e7896e452c89186b0abcb136c17181cc9e7b57847b9832d06663cf2af1c1270a1253daaf0c32d06623cfaaefc0992bbb179410055db884e49b20e6c1cd039e01b427450e5a1ca06baae2c4252b894f5e9eb9086a693576c7aa93491d5d576eaed824904b63c82aedcea5048e3a82a02c2272809576600c80110115575e06b8e46abab00640088086aba715e40d787a121f6179442255d18cba4faaae7c2e527fd57363488286ab9715f401c9086ab93074c84347b38f661efcae3c1c1000e07fa90ec2ff24394c2e17f930aab8b16142ed519789fa) (q (ReplayFast.packedGroup 6 0xf6c2b4c53908b9125e0688186892715a44468497123215842b2894509f2229c4a58ad1103220748e0880128b623dc460894311ca252437391cd22fe1cc428392d50a72124a472c30d0db24bc2460c4971232229c4a58569111a251427c8ad110324704a2d88f70e4204bc460894923720e1c47248c18a061b9ca3948a7892e2464a1d89050ad222344a288c112861494afb89490e4a0e04846881923821d4c36b925711ee45fc2838925214e207490c89350612229a49ac569232e2232460c497123250ec48283810e4a15a4446894507ae1b144a495272bee0d1c29388c1126a04649bf4569928a15a4b15894a8ad315a44a49239941242422b4c569129648e4a1888f6a4730f5c9bb894309da48e257ac3852665125e57a84972876252a24bc19115ea517c4a2819115ea0d5c24b80f702f214e424c8934892f125c4a48943128a2b5627b8ad495eb251440488f7120a125c4a487d90a4a522c4a1494781a258622b4d4370946251a24bc565004e15a41928369092e252c3ae86c70a764b64404829926ea06449af8afb04422bd224bc497120a25148e6945311ee22343709605071e239224bc733128a12b41958fa10a7224d424984970c22251a91cc8e5246b0e3c999521b8dce45fe0979472a2e314742744fb18c3e4ca279dc8170f7d26662b78417229523ae1099408863f064418f462181aa3baa18fc62107260c7c47588ed894622f2475c31f0f32188437088eb11da57ec2518b5891d70c7c475896786f65812476c4a313410c7e475831f0a5a48e218fc37b11d618845a98393160e1b848828879243221dc8d4839116321c8c3cc8b550e662a7c1b695c3167e181439d86a329160c94afd8b4b133e13cc08f831f293a4dd41168175144e03dc09f431f863e2c1c513826d060640623ccc8eb0dde1ccc47689670f3123b647588ed0c420dec8bf86a92916556a476c62111d60dec5a986d92c0a268424c8b412b86568a475d48b0c420e441c9899916a622f458d8b4d16b63cec5ac862111da23ac5a74f3b8a4a1f625a7d449064a2bec1b5875d0a7605ec114964a9333128c4cc831f16ae2d5457dc75d06d62bea4cccb4f1f620e4479d8b1913322c5a7d8c4f709e22d2a79dc37b240e21e4400839309462c1c9298a26969f128c5ab4b0d81aa35323d6c1d10f592c2e6c58d8f0662364a582c697298e1b524cdc00f2b4d207e051917126851e5e3cb896900f6287a3cbc07900fa265a310c19107221e5c3108b1929160e4458e839306f62c5c40f89998a4a0e441c98b01266203dc0888995023e0c1c9ad921b1069207e58b8b1d09ee2c043708b1f2c0a467c40f899501ee0bec24f919d0a122c42310d4850c41259e1b48111064646749508509110b2cfc24a8b32822b045491a48838e4a46e48e788348c430da43cb86210f322c144428883091e127c24c899b132e266485292a1019a033c4b34b0587262c145ae8b0d0fb21494a458b50960b0e4c1bd8a091f622c2a504c37b10c11e661c9837b160e2d544cf92bf16ad18863af87970a76188418f83cf252250d454f46218e4a4cc407b839306f6522c310899316162c1427c91b90a4a0d62310c7250c42268c4ce84f72372149443b848f093242bc4cd89992caa12ea310c6210d4628245a78799145518863af94350e8e188479d85270a4a2cf279dc7d915451e5e9688797293e0da41c89427163d1e5eafd949f06d20e441c9837b0ec20c94a1383cf161a28b44d282730dc2047cb20807906061e5c6c88f6711325754169820906623ceaa4fc36907260decafd949f0dc258143b0897f04e62beaa4fc76113262864b0280790dae367cac3808ea84f1d8496dc32525b54d8e56884cb22094b463b0831f064a532295fc4ff060e207c91cd48b169547fe1bd93329f6313e4999482d8332167c4164f9f9b52076c7cf4aff833e06947d8819f1f820cc49b14afb864a0f3a57ac75d0d8e51241b5949f24012ba69f6818684cb0994b2f4ae3a5a221ea27ec11f09f92b2e0c18eda89fb01ec27e82ff157353740a04aa584de0c1c08f86db070a235ca3b94de93230dac91c48d7861a51e2261cafb11ae264426180832a2a130c04188d713222bfc1868aa511b3098c1c392be8987130c4048ab88987235c4c88afb09862bfc45d8af5211a207490c96410209130e46b899115f6127c57188d915ea130c24c8ae891b3235c4c88afb060e047c439861a91af236404194531596235c55c8afb23fe2bbea13908c91b3235c55c91ff15f6423441187f1070a063c5528263075259941808afe91af4244b0b83210a1647fc57d908d1032470409188d911ae0dec1ca8acb0e4a2a949c4818f030e46745778125019a043ab0bc80901062bfc8ff8afb211a20648e08499093e123c5748ae315de55345528639070e585a8ffcaf50a0b14d408991ff0a0a063c948919caa2b599c552838715f622eca8a8af4accf0c24082566585fe57ec4c8566382465862914c3492451598639083490702597e90f875488b7116c9ca565d8c7a2a7ab2dc0791ba9472627e91c8acb3163c96b56578dce13a2b2ac3dd25ef14dc97b56498a5a5922b29cf2d03da3c22ab9c11f2ae559468cb8adeac9f37546da81d11b4d59361c7838b152d1e662928798a64b4dcc14c82c7002606d289dc72722764c9296dc6c725b5592e1e785cd04f1) (ReplayFast.packedGroup 6 0x4ad6658813518f14ac62cc802f03de4a6e20c933ea43706cc16051df8932127c60a461386ca184a327c54d0a9e193a8dfc4491a75306624f84a3183113be27791bea2e30b7c1709170a32314e456650778936128c60b4e999d323a44224907688df137423785209d3311142238e988b7b200490c85bca21f0ea48c8875491e314e423148ef88224ad2474c1bd221e20a2471c5e7049e4f3c88781fe91c3104c6dd455b91d246b42ad88ef0c22127c470455ba35a23a42b085650ab6154c8ef88f125e6126447151df91d213dc01383d907b611d431c8ad1239f473c92a51ad804e0f6c2b083d90ab6193c23a47a58f4a06ba8cbc67d29451ad601d86b4a2ff139caf2517580660402309c5370c2513c629684f09b7700f46dd514b89fe57c2359c57b0d6544ce1c89340a2230d5cb0150c78aee57aa7f4d19927c93f6610d91329f9f17b4b1e4125831e04927e6c57b229511c628d84709f430884a0a4f9d845a4da2056c0ad29cd3bc6131808290bf4b3442f4ee5823e524a76ed58d2221281e29d91748c274bcc30944f189e2281a764c1192a913b1e08c94829d5f3d647b881d91e693a862b98039267d020609a80809cb714e429a91269b7715fc95b81ac9b4b12542508608942b0c7c1cb495380960ffc22c934b256925462bc9086929b08fc04e93fc928f20e441e90fb21c64ff400181ae928b3ed40f18f9c87eb14c41fa492f8af6579a495c92b125e28540f981f11b7524be4958db51f8e07d47ec492b925624bc0ed81dd1bed24be4958dd503c6405a495c1d903c2077c6ee4923a6c224164fb849b13c923de054818a90ff15e49ca45b9a6f216e432f86631f1516e67a9865b1ea10216284808502b913262648fe904923b1a264c247048a3bc2254ce5b1ce2096c71644979f9e40d412d8ed68927124c79882411e3d124e123823b1e85120e7cb865d1f2907f612085e7066207f2201c38723590f8e24b895c87a3188cac84027804e23dc484890511ee16e4449943b12ba120c0c88809244623ec26d86db060e51344a6950f11ee16e4a1d84830322488c26d944d129a202447d835707220e644ae8905112621fc013849307a24c8c9509233127a0a04354830709fe4d5431f87210a5a129c36d92f1140e216c42e83e30eb246a4201918f09524ac2241c8f7287625742dc8905112613fc48e830d090623ec36d892309922534492d4c125e11326a1d895d07ae14d426486a32acd248e44988fb0db62474186895d01ee4a6c08c894c8eb31b6c08f880c8c9b19141c387568b7323dc2dc8905112516e63ac88f7004e24243268493239a23ec37082ff0b711d6647b891d032223dc0138759121124660f981ed1b491d66012801f0eb123d613187d38706477a3ccc3570ec20c94b014759872224aa376c8192382516a241c025003e03444374027804e120c326c493091e256a24bc6a91299121e7508ea3049e3aba013c497090e120c1958493095a009400f88090322241401380d1030e062c26d8799289a3e8429c87d30db21d6443c88010c9a23d447d464d8c9a120444990bf129919364458951209d009e24383710ebe00940c888090ac20cac10880270aca0a6448c4497890e0644012801f1256158424381911012120c491855b003e073c24b86ed0c9a1e640c283af2691248e00f802501a20cac2438809004e159414c81910926062c247892511f5125e2438191004a007c24b48c1ac5e224a2eac3010751121e47b84868b7350644744487890e2304456830b04d251da243c4831182256c2498487128a254c846881923821c941c0938911dd123608c853307ae1b4426444879246124c243892d091a24ba243c493090e120c49185d50b7215842ad8957092619343b5863b20fd250e3548e22892f136c24b49238926251c49684811246250c45f49478926121c4a349518d460f5c49f86a91272252e08c948e928f251c49e8943119925262988fcc928f11fc24948c19182124a0b3c167218d2516280944c928714e41eb83db017e55f2241c8f709051b16404962c8907124c362891d09062574a248943090a24f24a1c62b1199120e2b2832b0ac21ccc39886c5123a0c94249802706d24b5440481910a720a6447d893d124a0f2c3b0848312ad24d67b995e11ebd24962498561004a156c00f831f0196191432b80d1039e2492495c0d10315249676e8ee5059a3b2248ccf7d1e8a0cc47b249058246009400f89469183123c48e46c591ee1b14460889291ef123c24948c187320caca1895f28d8b124c2b2832b0ac21b14399873125aa14e41a48723118224f4af788fb2436141c23f892c91830e042b2832b0ac21ccc39892d50a6a511429c872315a2487440c91c12712230447ac48111e9230690d8507090e2382362c493065615842b286c50e624b5429c87d392ba12044a046c587021c9424987d310fa208c9c4925711ee241436288fb125a141c90d46c587ae1b1484688c0920b124c24388e88fa7124c1eb86c507021c943e98905123224ac846881923824e244704919890e124a482c7d30926122c49644d3823e134c92b47d38fa61dfc3f883d70d8a51141c085072436241447d811f05fe0ea40a0959303b622b2482c3d70d8a0e042499437120a21ec8f8908d091a2542482d257117a23de392863b0ea92306a1b8950914f034c706488d87ae))))) (q (q (q (ReplayFast.packedGroup 6 0xddc261416f8afa02040048ce902de089c14d82af03d207440f38ce7195e33c466a8c770d2200e407593ff035e0b2486242278afa002467481ab0f421e9c3e18793055e32bc01c82270536339a113cce9055e32bc67c83bd010603aca0795cd2b72040490e86a915f105be0048ce919f21c340b74081810205be67881e9020902060408cd503a20412040cceb001233a408281e718ee4ffc16e8ced073a0c640414009801233540b7822701010ed625784ad0b024b0219bc3b919f1089e67280dd0f36327a040c16f19ca020467583a1034e089c1188315a57a32fa113ccbf02de3394255822707fe0a1e0718c8a844f05bc672808119d633c41d081a719de089c11792bc844f05a4657841302de33940f2857303561ea43fe800919aa068425784ad26e23f3467a8cf70b5a4b0a0b7c16f044e33d467c867904f909fe32c827c844f18e40408ceb02de089c676839b19f20c5413f828719e207b450e43158a36137423a42278c72146c26e822719f202040048cd505f6069c13f8cf10b320a1c19b863b062a018c9f082e7057e0eb69b58cbe862b07b42b98314866f33c40f68a22862f036c64f428784fe33c42cc86450c8218f4143431598ee00bc94d428783da15cc53e867f19e606ac3d5877d102a36942e1427f801233542d4868127c631dc0f593db27b1089e566847c82df0f1c65f4081997e05bc04082fb09be138426a8c8b006a089c63b81eb04fe33c488187a70fae4c8c6578161026a034c64f8cbf077e060c6768287054a33dc38c86f1062e0c541c189a2850f33b417d84df09c2339c17982cb13260e1c4d4427f844e31dc645800919aa09163cd80d3193d089e0048cd500c6089c0f693dd19e1089e040800919aa4f3464581a10a3612ac28a8cbf077e05ac657822719e216a49c09405283633bc2328cf30b0611341228a70844f002466a8081279a33d401a84ab0ae6440c2cc87a70f561e4c40a822719e6196c14385c114b20c340814227844e09fc33f8cf8850f00d488187ab102a1df42cc85730956196c2f185c30b82182420886f108820f7c67b92af19dd020665f816f0101091625b8cf68487339464580df18ed02060408ce4844b105c53540819916035464f8373257a0e7c0c18cec8013090c25580090afe15e42b98cef19e633c41ff9381226a322a004c243159a1ebc1218009059a339c25782c909620a6419b8ceb06561e9c3f0808110863392040c1d30f5e0204677803d193e4f5c67a82430387458467c40098386322c3d787a10f86447412181d305f60ed467585c5001231dc02c93c7037a167c67a8acd193e091467283ad044a4cfa0dfc0e518ed002644e8ce51f9e06fc0de85450012016c1438c9f19ce06949794fcf848a3f3a44ec3ad044a09d22e2c4df09c233c42ce909b278e016c63b8c9f25e651ac44e43b5997e0d1c0e18c8b0f5e0204677803d0f4e1f5c3d0911d0486074c2e2831102d232bc95b813518ee4bcc64f805b27ae426c0de8cf519e2091467283b50f0319dc13e45c58f5e0204677803d0f42447412181d30a3613741d08ce50306327c02d93d7213633d4678867725a1070e3d7808119de00f43d487a70fae1e843e1911d0486074c0d38197016217141a3911519ee1e041648cbf03860d1c18986f119e233e495e83b9045e08dc33e827c8f03065c0e982430f5e1ea43d0911d0f861e9c0408cef007a171488a84b1095e1e1c3c08ce705320cac67b87e106960d3c1cc83a10e6e339467c8cf30cfe09f288ac1d304861ebc3d0911d0f861ea43c3808119de00f40cb85c50f02339c1a380b10a2a0aac0be41c387320e846728183193e016c9eb8275038633d411b85970ce644523c0d61f0eef111c05945c599d632fc1e987fd02d632bc2e282a519ee111c22a45c599ce587c075877700b6060c64f40818f56205412181d30102322c95f9135095e12ac9c08cf10b3a1e0420885c30b8a199c37786f119f233cc67b874329291e0628d84ab0a2a1e02991c16b197d4afe1218045226b31dc894c0d31f9f327c566c183197d1e0656683f881031eac40a87a90f02074c255804b225233c49c095ed18ee1044017805901023f3a894c4ab07fe33cc025859d0cce170c2e084110de244a467b4fcf854632ba3d7cfcf03a612ac95f424383a612ac12187af0f4644d495fc57f0af233bc67983ff2736322a89ac2430f5e1e8c7e7d5c9007200d4657853f99160a8e0b48cbe848733b416781d30956090c3e187a10546426c0e18cf10a7e572401e802f19de0d7e9c08c768547074c255800100b257248818c770afe33c49c08cee848733b416781d3054606fc1218ce5257e32fa151d32319d633b416781d30a8a0a8c6738287226a00241c681bc854716746788ced22b633d416784df05f613840db82f703a612bc25881a505320a8c152835306be0d6c6578cf71f9e572c67987a90ffa4ca40de824319ca4cfe33b827aa65312ac02d8059193e31dc9c092f319de322c2268454a57f4c8c67583bf19da456c67a82cf09be0bec27081b705ee074c25784b1037e070c004932919ce0a641ad92bf04f54ca667682cf071a0a0a991cced059e137c17d84e1036e0bdc0e9851d095e12c41a383430532339c1968283050a0024b0e43c7878e33e2979c03f095a12c405194e2a5a311dc32952bf8cf233e295bc2fb28fd) (ReplayFast.packedGroup 6 0x33dc38c86f112f5040e63b81031916020406f8ce48207002466795bb017302e4151822481730894675808119ca0024667851d095632bc05c810307420d24674829d056a0d1467b873719e608b41ff8ac3096e33ba081c0b9043e00246678225009233ac0408ce5033e12b42588f9d19e61cdc0418cf7056a0aa40d380b50052018c0df40b9843e0894675808119ca0024667819f0a3a1454122824319d20e8404181b305361d343a582a9034e0b2c67881f30172040c63b841914a502e60048ccf0092067c25684ab0962137426a80630052022c05c82eb08510b2e88d85a928350a6e0408ce50012333c0cf8a6103e20b2a121ccaf048a0024667829d19ce147415a8cf70a2a1d3426182250012090c6674245844a00247ce8cce843f002466782251f3a32bc0048ccf043e0aa467b8399048a33a414d8315062233bc25b851d095614543a689f5032651b2188c009199e0aa467b822519d6020467284af095612c410783ff088233cc2ba866b0c1e20f441f87d50fc20d34195829905920c440f981f106be33c218acce9010233940048ccf033e089409a82cb98ee0abe9798544853733dc1cc822519d60024667873719e608b418a421f99d632bc1cc824519d2339c10f82cb065a442c0ce4245844a0024667851d0a2a0a7415a8ce719ee3e743a68ceb044a00246678f9d19e61cdc261824389561acc67780bf041d08960048ccf044a010c645808119ca089c65f814d2956035464f42258102090a10fccbf066e33b20d3cce919ce020467284df09c2335417a816f83b20b34518410389ba135421840818102002466781a7020502060048ccf0206088c679821f19d60884645808118ee147428a822519ee1d3439b824502de0a9c673834514a20cb48948cec82df0024667816f020509160048ccf020633a40408c770442322c0ef81f719aa091467842258012333c0818221043e14549d441038012333c28a8103057a0aeca09817c8207020467b81030012333c0268cf718ee137426f84d521ce0acc0da8cef19d2161c6788719085e1bc40fb8224820700246678515020633a414d8cf1282a0ab40be429b995e002466790e719de12dc0408c770956137426a85b5082e10bc56e4103810232bc27084d505f605840408c77026a002466784ab21ce33bc25b897503be07dc66a92bb19e102060048ccf033e146c25584df0a2a135414d8ce902064bcc64582af195e0204a04940b21ce16342c88cf10e3233bc2328cf319ee1bc425b844d188d02060818009199e0abc0cf92f30a2a0202157c10300be0eb2081c29b19d20024667851d09be145426a8103057a33dc1df940928160ae42a6858d19e21c64675874d19e61bc439b82af15250efe0048ccf02060af467b829b0086067c28e851b095a12ac25885150442087c11180af19d61d3467980290e6e018c02d8cd519e6322c6748009199e146c26f84e10a2a33bc232844d054e0bd467382cd1721040e0048ccf0a2a040c657829b19d2002466784ab09be1354a04940b21ce15342c88cf119de33dc38c84b70de22a14157c1e127c6335214dc009199e0ad467b82b3195e0a6ca0490e70b1a0ab414e8cef19e633ac67387370d650a6e0048ccf034f0acc0b7c51502070884040c21f02f9016e231820e801314740048ce905360f1c6788103195e0abc0a88041053e339c1a280812c164fec64f8cd503ae016c8b487a1223a426c16482d119da0ebc1cb4081820632bc0048ce9055e02040d382a3045d040e65f816f00720f1c678857305360024674815302060f040478411077e33540eb859d03521eac40a827f0b850efe14d800919d213849f082dd0319040e0048ce90536054c0b78c9f020633dc01c83c719e202040d38ce5077e07a401f81a90f42447429f93fb19a914fe2ce959882df05bc65f800919d20a6c0a9805f078e1354aea808f10ea03421dfc2b1045d070e022953c820700e41e38cf10ae606bc3d0911d020633bc1df8cd5078e33c42ce81d702de327c02d93bb2b32070467a8ce504ae070c676416f853601140b743bf853601141df447d8ae6075c2ce85c2820700e41e38cf10ae606bc3d487fd0f4e1e4c14d84b702050f1e14d800919d212ac9c08cef007a15fc23e8caf078e0ac467b84b7035e1ea43fe877902073f34208808f0266040a23ec29b09564e04677857f007a00246748151011e10440d787a90ffa0f94223853e878f02040d383c719ca08bc23e854581ba327a23ec29b007e05be0048ce902de52aa1e3c081053612ac9c08cef007a15fc0d787ab0efa1ea43fe80f7001233a428a83c702fa017c28a803f2b5605e21e3ccef0a36137428a8c9f08ee035c645822919e6117422283e52ba2104467a867721a50c5e208808e853731dc18b8c77078e06fc672879b19aa075414d802f03521eac3be87a90ffa147428d84af095a12ac26e827d0cfa19dc6798cf508ea17fc2bc90c72ba25694ab18cef0882284214dc1bf053633921e3cc7719e210646788c77005e07bc0d487ab102a15cc0df8ce50102038406d8c8b193e08a467986672b5a170c66a859715750ee61239528876b168c1da4081877209d404043bf801233a403195ab197d0ef616e93e08773020414dc00919d20f0465f42278a2a05f20b7c153197d02060048ce919ca02040b782b119ed05be672816f0102)) (q (ReplayFast.packedGroup 6 0x581462491a501ee4c2c90c8b3d0fd6478a79fcf3f28a6278a79fc3251d86310c27c8f3f103247048e6835317121d84622909d16793cfe6218ad125963122761cec303222fd2761cf3f188651648e68c49188e3b0c4304f3f967a2e241c78c430322063c5fa89e309f20bfc1318eff07523cf628795309e530e3c59e4f1381c23862237cc4308de2e241c28f291e7a2f0c2378b891e7e1c8462483650a1e14f441a84a309f2311c62289e30eb6063c7be446f9e7a2f0c097839510de310c7af8c3d167a3c4c1318387189245ac29d872b06ca311c2378d290dce45bc8ef4f3d9e7a30f47afc48f18853cf63928c431e7e3cf45c44f3fa36a57bc62391bb13c53cf61c0872523be04bc59e826322d6597c62386390a0e1b9c938851b25493ca641187f12a0a2cf239fcf1316791ac639095270a5213e48d98ad10e8a206440d86dd0dbe47048d487550e7e15d42f186b09e273c4c4f18387188621848dd8c469e27098c1c387211dfe2e24794830d188e3c4c1d38349239a2f0a789c3871e253ca6131838707523c4e3f387ef238247c49b18c429dff471417f92649df309a41848079074e46dc3f584d10996499a761c38716793aae3d8873e9c9b0dec8c44d9583ae36d26a0ce0d1f8207bc8344cf799ee3b341268fc699ef08ec11f8ec299eb13e49304ced89ae13642d94ce98e560d12534c3d907b611d401349798bf2195a4b8c3252515216698381b489df14ac27747d78a3e103493147a5aa763d62176c2ed05ce1a849cc43b7a42a1c5a1c9c4e109be0bca1b3c54d24790d4618983c8869b0c4c08243198632594c792431986323dac0e98f168633075c0f08f0e86270d9c18c831307960e4c13983bb06320c4c1a68367079609cc1a88f7107220edc31e8f9719da4fc479a82cd1eca4ed49b9801b00263bfc0458d9f02b604d42508970876f2a2424f8a6886a30d3413983510c72191431e8a7d1512553449a435186ce0c6418983cb04e63dc41c886e106f63e5c3ab8ced27e221ec79a91f1059a3d949b983511512423449a934d15050d4613995c31a810d361b3831906260c7c1e5431384e60c4c1a8834d094633dc5134351869a33bc1c784a3144d0d365148f3d071e22f2189c979076e0d9c1cc8f7306260cac1a68217042608547c08f1319d239321a6c32b1ee604cc79f833f05160d3472680e11b2a4f84794835129563aac126885886a301040ba434d844208a47898f810af2451c0d54313876e0c641b3897904e60d447c0834d1c9a088410a8f130af206ac3d387e10fae0edc7b48f7302660e64987834b0e661cdc1af8f5f1f0a0aac34d83131df20b2409a82991b2a006c0098086869b0edc1a88f8106ce3dcc1cc80b10f4a08dc79f809921163e1439b834d02e91e961cc827306ce0edc4bc813306a23e0418c8f691ee6084c78985792c1200d43d287a70e661f5c7bf865504223e0c2af8f5f06260b2467a932f05313dfeaea80a91d56034c6ca434d9f023dcc11b8f3f054e0d7c1a691012bb90d461db831906ce09cc1118229042e3c4c726939b006a1e9c3d487d70fc21e1c0ba83b71e7e02647b48f7307320d2c1a880b306be1ccc22080f3293a0a6416483131ebf1bbc3b14f3da37a588267ac2c91ebe0b34794941110923dfc1af865b149925e61398cf512f2128c4bb4ee58b5e4f8a6f3c86d14e9350649a8cf9893629ca67bc38d237a292a67ac3b726c933ce0888509233933c606690aa99db156489c4ceb8a6e554249ac4a3093229d21afc9351e7a0d7c1978f38875f0ebc50c838b14350eee67788bc875f0e341c78a2e86330c641d783c307760e647be8f8719d62864a17838b19e133ae1e183af04e60c646768ceb19dd33c679a82d11eca0a7c14e8eff1e3a00e48a381a899df128c51d4ced917a28a4675c38f1f0d33a68a3960899cf0a4c3504ce599ca07ac0f88fac99cb405c0f38fb48f6315d43d8415d8246063c0ae4cd5874e333e3f387ef197f47048f89362996f098c1c19236995f48647728c9f81ee452a645c263070e487c88c4c778cba19947a94acd9086435c18482fd136d29c62458a7a944714ec8b14a07a23e4a5c503435387220d4c1e54a118cb64faa4fac577006e0f924f9c65b24dd26a605480d0913b227406e80e51acd22766c680db1d49210e421896f21ae25ea421c84314620c1c52f484385fe435c51f48118446439a3eac57303de421a3d7c78521c644fa3a5c5e7049e07fa359c54d280d171628183fc8a8b140c274453f8a621f3a16fc2df09d112b62c385d8878f161c2eb43bf93e64c5427684f313f10cce7008dc90666379a1d6c59d0f690d7e79e8f5c862b417418a9040866f48648a543158666400a188c19f0b261e54a7b856a85974a4c79a42bb8036004c0af947d02b50ae61348a2c855f1c941c083a5236e20443f742ad8af2439430442a38af24e44410429b8aae2aea143ccb71a8a12dc69d42458e6e350202dc51b0956145402d42438956137426a953d29e601142184225888e46fa10fc2e721c106fe2be81ae834f503c89581fa82c31ee43e3940e829b1cdc640410384824f1205cc14d1989020602195aa8013002466780b9010233940cf82af01020a1c67240b9817200246678103055a33a2081c10319e231dc0048ccf01720bec15c8caf026a13542708161010233940f884df0576) (q (ReplayFast.packedGroup 6 0x3a2ca6b8579006a06bc3d087a90f861ff414289f50d22418c85b907281974cfc44280cb07220644888913328a6062c139924124e60a7ca8881750a2e4d5c40f80a321ba4a92065c3a316e62c9c9268a5b1dd6598c0dc80cb24823f945ff93f121450e8e99f88851a0253d4812827507a246eca7a8d352482393428394c51fca44a482e83a30fce47047be81831dd6448c5838b9d04b61c84b2f5123ab122d5c0dc945b15193406442832b1a0253d40c7902504ea04cc0888f0702ea0854110822920063f04837882100721e843d390fb0f26448caee52fb95a63baa949c03f02f9490697d808f1c1a01e49834885910a40944c29323130a4a4c4049241164d261606e8eea910b4cfc4c2888526473e148e8488584ba2214949880924832eac1c691d1a0ba060c7be4bcd807e52aa4c2d33f04ba22149498809025e598c0c692411dd64c8c77580cb04ba0dec1d387e7238226145e694570e4a4b9462e965f0dae474412d9328a4833bac4e780cb17fe4cbc4c2ceeb23464d4480180d701b609347458e0d25ba3f92442d293101234d458c8b2707021c94442818f066a26145a58b55140647bc5ab4885964e267c1d395270fce1fac5aa91c124321b9c3a984d1099622148e882fb2482289a8f2c50723c94bee047897725f63832926cb73164e4fb49268a5aa68317ecad4533fa67e4d049a48c08a6834cfc9a0934984d609f48125293a67e4a4a9a0c49b17ed4a4e1cb905d1f0a4a4c593463b8c7a18ea99fc1911ef94cbe047929b1c1934065668adb865241224c2c50b0dce340456d89850ba64e2a995c1dd25f94ca616e8fe4a647023c06d8e0ca60f01ec53352fb80fa276a96fceeb01ae3a2a968d3cd1fc944be9a8912ea59741247e094af03d64f3470652c3a586130a87fd0ff02054b0e57b860515cd4b062fd8730a57f2ea45d786a9176118ee31d8b48a5770e3c56752b784ce098454452af944e099c544529b80f601e452952978c7a18ec592526588664992949c38d071e2d9a945c30f062549fe9638b20a4a709cca2145338da214cc9d7934e8def1b6c18086f6a38f1b6497791c724a549ee1c38385143149c63128686a4df26ac1ef89aca4d7098c51452678db60c042ef5265a6060d0a930c385117944e62cf9606925f00ec497447994d211e21bac375227148f61b995bc942315b45084acd87322b32586c661161945fe270917ea46f078cad647d5805e1f524fac44d13e9339e3968ce6a18f00c4863522f80d2563a318c0b50c6147ee1ae91faa11f1534847521faa424f42415c1e31055486e1c394b8a3eb1cacacf475989fe1d628f1c573274544ee89d8746961b09549f449f38b3227ca158d2fb294203645864115a40a0ac408a4d7f8dd635fa8a6d14d08613bb639695169aff138c374927a8c9b03546bf44cf8196133a148c29121f10fd608d83f48a2340a406a8eec899f19141c38263222a1934b2f87e7099e1444a694649851649aa21dc649040e10ea8b0c3850e4247d4a2d4e4da2c239328efc26f04c62d3277fc3851dfd0ae613182b8a1c30e1c87051db80f20c240a051bf84c6267a8b7c37f0e793ed61c38fb4a2d71b9c18e8718a2d311dc013516185fe0c2451d5147861201e45b491e08f1b1e341d447f38fe60b021c9c28b23b20bbca568393040e16bc9e051398d9e486a89ac6e50dc63ec2895cfcf05ed44a61c38385160d446e351873ca22b0e1ca82464da43e19325c3c499091e2e1a885c5d310e9440618491e0a1cb174c28388749f0b0e1c7c2446d870e1914326846d271143861318cd49f8b096c7e250d7837233f4a628fc6a18b1b9ca4450ab9f9e0bd2237c2ff08dd422e314846108c60fb493f47f38fe60afa7e7c4e90b5e57fa7dac381163d3eb6392826516ad3e161c08b189f0716142ec4f81870e0e144c942658c7a0e1c1324f7f86ea4caa7b9c03d055918a631493b09ed30e0c12f95769ebf098c5514f3f9e423d440f18d8c9e534eb40c34ec382a63df2726c9b305fa25da679c5af15751f3695980cf005106ee13184ff061a0e0c08f86db09fa0ea465b85df0fce1fac44c880124320b54a3a930b2ada06ec2b7940f2c721f3264fc38509f91e363c680e698931c94b2f45ff8602476a21dc43b0bfd311e7ca82291cad31161b794b09887102432b4c159ce6037471f4b47982a316431e8b46987b2fd423a4c158c8a18ec5a64bf58a3e0d025e1c5170a3e1d225c4d56d25be55ca5a7c3c120912cf61bf95048d630e041a486b095cb0c84373959a93c7037c7a44939871a220a39fd193285511be1c284f9074a3cf4af7435798860d5c5e18b4f17ea1cfc0c7846f13c60d246248ae5167a098c2518c45288e58bc623493789f2471417f8eff023e21e490c922e8e7f2d3c5fa873f189214ec6218939126e11bc1a3817902f62b9402380b5140e2e225a7c19118862d3c4f1849f182a0c8c6794b89891e30f25a7c3571786310c4048b890dc20e2c5a78c47240e21e490c8e4d193e4cc25a7c357178620245c4838b0dc2310c5a78e4dac0a31225a7c939126e2d3a4c8c75d13210d5e6218ec31e7e311c1ab8bf51ebe278c8de8e4d171252e459e435798863cfc6238ec3127224dc8de8b8906ae3124794886086af0e441ab93d126613cfe7618f3f17ea3d7cafd89e29ebf310c76191bd17120e1437084f905fe) (ReplayFast.packedGroup 6 0x11044c28a110146017c41c8029102608b47f281dd2272122c4f9422d80be010c69a808b2956142409093ef299d029e000819f226600342c3940b014e08d411685a30bf211841eb93812b8a15ac35c8ab50a0648541598716845b029c00091330b0e010c0068d350d1211849c084250bb2177484791f31569029e8998001014e502a000d02507a23f04812822d20d207a4837866b0af2003422086351fca167400080dd20e23bac32890030d67179411d92f90f65194605f91d68c6b3f04812822d20d207a4346906f2266003494086352b0208c40824635a266018c812906903d20034220907113e618c6208808a845b40941e8906f204a19ac0068fc10af211041168fe503a2000483880dd1dd618c480185e50476182441c883d21f6438c9fe800312a118c605391d6800307442bc95d1048e20e441e911d21c64ecc0008950845b4f7c89940cba14a1942060c4151b75029e05f800c811b01a44d4400d8196207c006808d1f3a3f02046cd35045a08a4046803f018218c483480a70146529480186350ce6528c02b86b30a76468c85d46358ae63bac838866108d6095484b8847106618d40f695d51d86412231ac5990b861044aec46318cfa1604318422d811a18d41169025007e1e8a31ac08d204a00fc31a87a38182028c4c24635811a3f04812803f043a02d4801863520d219b40f489990bda393420887fb20c60f5c1ff858b1cb61e8c7f281a100c616b47e695250ad61af431647a383d208ec3d14fcd9a6a018c7e689848f4715cc2ce847d105e20c488e87a3038200048434fcd834216b47d895250d325142726c1e92c6a418c20987fa933341a42b9902503d241c4345805708224efc417883121f61e8c0818003210d18d610e9003007e34d49bd90630c6a41c43378057083e109c72681e526da412438089989c9b015c208937b0ff6418a31ac03f1a6a18d4208841f084e1fec0f281d120923f94ae78999ac6e13a23fdc4991b7518d601f85ef03a2022c0318fe48bdf4c443d090fb15ae5194775408d9f3a3f0404690690ae635047069133045234d4adb95b50ff610b4025858b12a6396c93e84090bde498c31a47fb8832015c44290770ce6418c83885990b8620c43fb84990ae1023689982291a6a465c926917680630b7482e400d903e032c006803f011a00c411094130182439c83995d92baa418c208813302223c1c25b8fcd00761fea018c03f20de34d47e08031133241a40f681d720923f9460cd63725ba018c0ac831b299d26667e0857926f6418c01e844513321044b074999a6f6418c222803f294a400c2f2805728ca196433b8eeb0c124fd483842e585ca13a2018d06f0af200c483486671332104449a8683279a3f9423e88310f4606aa4ccd06920de00fca5290030bca015c3419465279a49cc775408d903e003483780cb204a02344cc8c1920d207740f98fe52092018c0408f7c983319ac01f937b2816418c10c8577088a400c2f28609107220f487d90eb129a3baca3294ab082204441f2803b1e0d266601f949b20063934812906f26f6418c49a84450d124c8c510408da04a003440f8d351f8226640f281e903a241248348fe500c64ffcae782e32bb600fc18d808c93330034065906f1f8226642088c1920c64dec726c68d126930662228dba933341bc7e080310d1a015e24c8c1880634dec8318445093e36ea006c81f1c1a3934024913304423e8483492b903c607dca0990e7036a3f94824907320c6153438e829d05660f4c0188abb200641047838eeb03360274075899900ae003295cc221020949ce1d68fe4a2ff08ec2ce85c3102a1eca899d02501ca3832726ce0d0196207c72680e520493936726906ea247196c9de4e4d9f82383469a8e4d20c6012c8918d4103aa07ac9d0842108363f9482494690b5245fc8a282e52989448e02585791c1a21fc3d5877d0932128ca5291230c1139367e085791c1a00bc95c90c6903f3a2c9399063103e162c726930725f644ca991c23f04763bac9ce8fe4a60f3f0493990631c9a4dec8348e8b103e070c29a8045019644cc2b98e8b006a4374983878521c6421c0f681d720923f9403195ab02f54c1e24c80b2903f49cc831881f08223a2c8378e4d084601149bd844920d2199c2b69307041e44cc2c988eb2006046487ac0990bca3c1c304803321e94c1e834906f0cce3a2c7e093071fca34d406b8eeb15764fb4a5581270b5d4c1e0eb847d2676582294cc21301520592939d27307a24092939d2731c9a4a64837858d8b1a4bee1119408a53349cc40f84111d1611244fa87fd108215dc87695d10132025483890031dd6084c8eb52739d1644cc745881f24e641bc86e8fc10afe104422390eca2af3bac8ab8ad6a1db00dc87652739f8215fc01b8411257227d2926c53b0be14906069879b1dd544ce0719024a247179480150eda1da0f9240fce4d103e3a2a888c15302a205d240fc81f0196035c24f8eeb1efa060c596905d070e06445f250dd8132025497d90029c9b3834680c0e11d1522162c59298903f1124223906f2c6a418a239ce0d1f8235040ea858108e63f921e8c0e31d150e8e3d0854727a5032e44280cb10120e54afa924108220f445938a5b010609841d1902487a357d49208411072a2024a7a902504ea0e8e164832b051647648208341042e084c10a906f1f82)))) (q (q (ReplayFast.packedGroup 6 0x41bc0b290690ada064c74580070412070470693cd1fca078482484610cce164c47582b321ea400a104c007001a0004018906f02ca41a40c9856d0882070470693cd00863f942ce84610cce164c47590030bca1ed43048eeb107a017c419808b0822170a0e0c00d000200c4837816520d2064c680400782ca41a40188fc1000e35040eb92d0800f0034000803120de059483481931d1600d422096090f421ea488e87870166001c04a8eeb01c238347be93cd00be4a040c18fe52b56417484d82cf2091064e2b684410412400c0cd85e503263f0411084552826439c839906307a6116c70693cd1fca16740e0445ba1ce418c0f181f70ae23f9482487f52c860acc14e87c31e0e410418a940e88ab064c7e0822100920824801856d08aa38349e68fe521ce418c13a82790cb2104c86c8eeb2c5252aa22ac1931f82088422084551fca48dc41887f70ae2439c8314455a73a11520c9c2092006179422081931c1a4f347f281d70412400c2f2856d0cce182441e90e30355064e2b684410faa1eac3be86670c11059683780310002003433b85a302ca3f940c98e8b08b6150c2568531000200c42c3847d200602642f285a30cee12b420883c7001a110469a802b03be43a482487850f061c0487590fb13ea21149fe90631dd6092c861818520b9150e000803102ca3f940c986770a8608dc13c4543800200c429fc5a30cee45f222dc00d000200c40b28fe503263a2c2d1867708b63f0425680e10a633834212846088fb084c2fc885888b70034000803102ca3f940c98e8b0b4619dc83784412c121ea43c383d12006430429f846101c24e0470641938b4619dc8378fa11f82082480185e503264b2c0ea8e0d0a623bac42287b908fa00f422d4531807e19dca55915126ca09f20c9cfa11f82082480185790b4619dc0c98eeb0a861e8443f81ad1c1a11f683184251f05064e10490031f423f0433b834d209211f4706803f00be021c082827d03260c4a23ed3950f4244740de434d84fa0f041a641bd80b23df40c1905d04960b3c0de42098bf206620b2c0310b46000433b8d3527e2072c037806d0c9e4202018c00102ca00c40a1c58d1c1a3e7468040319f820594006844108fa41a42b98143200600c47f281d704123a2c1e893212719082622085ee806305942988e0d20e2179c1048001001a110408281ed209218d474590dd07a21e0c87d8ad703fe3bac129803127d918d6031803f25ba56ac0a892a08a63003422087d50f521e1c3fe83d10ae214c20a1cfc108fa08240a181648a63418c22c8e8a82873f04834800d08824c140a18e8b012600d43d780b288fb3f041048165244e000222dd0e32a25115606d8eea841305948388001001a110411482170c4a3a2c80190dd0bce0f443c2878321c643ec0ff8ad72c2a094c775905d0f3641a42b9938d03da454482441c183c24124159829d03823c1a0dac41910550596838906f0bc60004006844102ca41a42cc865b142220e441e90fb102643ac0da82091c1a116c7f284552006585456b874b0c8e3bac04c846900be4d0c745445591d6084c2c88593020a41cc83181e108aa41241598f0688b7010c69a871d00c6400c56b8eeb157652ac04593e1024e14242d74209836a41c40068441142221043c3883d21d620cc2b89063041248dc7f2420980020034220871d21ce400c1108e8b013200ac05941b5a0e200342208a1110821e1c41e90e3107243ec7e087d51c1a06d48018ad71dd60f441048e8a87a300d4874420980be4d0caa69464836b00342208a11107a438c7e087d51c1a20cc41c911d0cb6068c0da8fe503ae11f4b048951277606b42088e8b00723bac83180a51e0e017c1eb810f251906d67e087d51c1a00042b1819922823a2a0ccc21525c1059683790710002003422081651f42161c74581991c1a23ac801809927be3f943a587bd0f0e02cc01980371e0e418c15e9381084a14c4902808e833300047d08e8b20e20034220802b07a2161c2f1871d04263f940da810521ce06642cf804d03be418c783904907a615dc15a829d20e6070682084550d224b9a0b2d06f20e2000400684411f82070470681651d1600d410483d1a0060264059878321f62b5c9fe8eeb0f365852104c00d000241c483781c11c1a0594745820901ae3baa104c05f13525534940808a82cb3f042bc844102ca400c104857928ca10442129063045b574401e87f907c908267758ad70c6e57420b2cd35042a029429c816483833f042bc907103823a2c10492411fc908260ea93950f4244749e793bb04b2474477541c18af241c41049003045a3f94b0a805903aa167c22d81c0845b00bc2bc879b22ad08262bc800d088208247f281d5272a1eac3be95d0841302940008215001a0414104941103d6412416e82d915310006812822d07a20002116cfc1204a08b483481e9000200342208634845b000489e9025000208b41e8cf9d07a108b60009025001a11047e0822d20d207a431ac0e31d1617be22c88e120c508b67e09025130a4094838800122660034220879b1fca07440718e8b08b24c1483190031b7610442f740a7813243fc0594001a04a0f4483780a720d215b48128669000244cc0068441045a4f347f281dd0b3a03743598eeb200608648eb422da0de41c42f18a69014e4094834866922660004021819f001a) (ReplayFast.packedGroup 6 0xc2441d4b6b8ada448a21dc72f08750dae3af836a928f15e44a34ae5868e52f2563c347272d25c63ae897091970d1c8ec42c5868e0b12161c34705850b1e1a382c685830d1c16042bf868e0afa442c45911090e4e1a3947e86b70d6c1c9431187ae0c42176c2ed2821231e1a38cae91730d1c90047f3868e0cd2321c3470fe5045608a92d286bb0d7490f43a7868e513a1bbc11511710dae1b592da86e742744d54369871e471a1acd3ed038e04b40c6434786ee045608a905e84cb0d6492b411586e62dac1a383a7024642440c7811506f62b945b5826506d10e9e5b58265210e0da41ae83730e423e141a3952713150da61b98af884cb46ec5b5872104ca421c1b98347158e0dcc4c5426596d643045b5836911760d741b9831d0dce09947c18f850e4219641a388c711962a7c57882632cbe0e9c29686430c821fa439e91a90d4e217c755849515bd2dae1ae908717c20d1c1b990e1152d2c7658e923516d532fe1c789a697c32f848438381068e0dcc870886115452f868dd837306d2020c294834707022f84afb8f5f19a92f861b4808307021c8c2948265068e22ec15791b319aa0bec3518be1197e57bcb0286d7098e3eb624f8aaa997f26249d3898097c31a8c17d86e7098e098c57ec49f153521c62478bf290d721ac65f88709327045c29c90d8854b0e2c1c6899284cb0a941328afd06ba2f7a57ec265054a0d1c1b48c0d1f5a31ba572ca0315e10996152826506e62bda132c36906e60a941324ac7abde2aca132c721068e020c1328a9e854b417c89d84a306e60d741b48769158e0a9484890c506f62bf44308be0958f0da43b4913b06ba0dcc2518ae5218a2b1c57ec5292bee2bf2862cbad181e21841c68b2895cb0c741b4835d06e60d1c87f86e70e42274427c8a050d461c5c2839554854b0c6c1a38ae50d460a948d9837b218944ee843913b227a0dcc1ae8ac6a27b0d1c1b9835d22c22a9a89dd087068e128c45e921d24ae21ec8f88373227622ec8dd908d13e144ee45e8723236a2bf2899c30f23d944c62dd92fca22746ec4e150ff8a520e644c68ac7154213e41bf8ef1255943d627693d4a1cf12dc7a750dd83464bb40c650c38a52430a86cc0bd02ed430eaba9344810b048c87c80850f9943061b9835d158942ee8ae81a8a137127c24c8be4822b14d408a4f3b83e60764796427b84f64a6c79d400d805a0032326c64d1ac5425e0eb8dc09e273c4c7474c49870231227ebc52d1fad421e1b48f82a10351ac9dc853096ef148426f8718907704cc41d830316ed41de63c80e1191939266c68f5103de3c324f1cd9113c63922839c3092cb541c603c8df2a0d304bca3587cd030d0b7e17082dea0c736347a784171ea13aae755918ea0bf0dcc2614fd78a5e0d5a7e6c0dd01c635227cfc0e11c593e0e1b980829e7701f44e54d799076210a6b5cd791ad6075c6b44ee181c238a2715c0e101b638aa2edc4110bb50b9610d90e684f3088c13c42e385c60b921dbc5d90a0e0eda767c48509322ffa361c9cf060e2dca1dbc6c3076d3b0e76180e31d9d0f661ec83db22d13b0e7618e329d9f035c7674ec381ba39aa726c53b2871380e29c817c88b7116c67f47b5832205d235bc6b72275064e3da81931f91350624c8a549a03161c4b7c96f2821310e0a992dc838307047d58dd703de40823d1c5710f46375a4b7c5a927ba01bc4b7460f8086018c2a195e30115182e79d8b0c8a83182c2a0860e904b15b491b85e5104921fe43f933b246d082632f820890cf01844334b4fac6e169a55ac0d71dc11ed60c987b51f552a666c980e11c95215e28c88569333146494749858a0e58948d58c4292df01b484048e1a46605ea453c03f290d21662059342908f128483b48319062497c7eb483190620754b098fb2906336a40e98df0905701a49a1481f903e417c20c8e02903f104c20a8e048fff125424c8a6687830acc1e08174812302449a14545895615123fdc49f091630fa2fac72725d617d23fcc5f7087d0d9ea5483670cad1fde22690ec8f6b07546eb47af81d61dc23d1c0db1d9d1ae60aa814909d1194632882612b6119469358a5c8c9f161c89244738b2611ca31bc8bb041d18d688f81868bdf447c0c6458d8b56195a21fc171087e00c22b8c0e501ba35d214cc33d0d3e0a622a1c04327f514c609882f488fb204c127864688e7014445d83fc88b7038c6494455a1f6571a13dd29b12dd08261dc8247222507060e08da903ea3eea0e0c1e903ce38120c9cf9f03ce07446db4165a0b6060c7bc414382a63de2065c41107f500c60b88520801b04d4adc4007835a4182000c001000e050c0188001000e19cc00684411a6a3f040b292cb019638349e68fe503ae41a42c0961b22864db42088427084a1c0483184e9032600f42bf83e520061ffc3c481bd07a23a2a0dec03f2c6d032e7e085ed0ce601cc0ea8d4108e63f942d1879b019505967e0800700620004006844102ca38340c99003037a3a2c01a83d10f0a438c84381ad0ae6418c8348425228506f6114867304f1064e003800115a64c1496f41659f8200c40008007001a01cc0c98fe502ca400c680802f0ce6110422c822920c615fc20a83e50fea447406d8eeb1efa09ec0de8b4e82cb001c0008ad3260a05920c9c031000e17b4898800082cb3a2c4538eea800f00c4000800d0882)) (q (ReplayFast.packedGroup 6 0x8741c8884906a509ce44991510786223c1828976832b0654ae189b100260efc0ca8c6b04e625948a88265163909ce00983bf043a0654635827303220db429e881d2432590418991ff079109ceae181b9893227a20cad5c3032a06e424c8b90837306e40c8821d06da22dc3b1827314120f220cac1b92b860ec40c88013077e0db410e853d032a20741bd88c68373570c00981b9117312644d641b9ab860644009836d043a248c13983c9063e06e424c897283730c140dc826111723f1c26d8ae8916f0874a1e928b1ee1065610e819510934edc1e44195843a50f47b883050625004e0ca821d2316514c08896630246017c0094837a25e084214bc43300520d0414b92648f6f0b1c07982c08ebf141c45b471b8dca141c38d4749811e52ac9b5950c879b0e2c1c68b06878b267c4fb89b306d30c140dc909d071e0da4907887887870e3c1c58b188647436c4da42a583c23c8210ec325054a0db40c8853b043a1d7c31192910e8d0876152933106da0644a208809043a0f1415b829f06461d1c11487b7079a0c7c95b902507860ecc52543c390920ece80783311fe90c8e19183c506da06441529441017614ec802933107660f0c0c492d5106e22ac88f43c586da0644152944101764cc4ae1839906460adc3a483c30e8e08a41e6837b063e0f141308267151e09841338de68e934cc415b8191288214ec96a8749106e0eccb0088a98932229230dd5c312450f0e152933105660adc1b681910a7640141e187412b2d0ec6293852506ad0d5624c89ea854b0c94ae18809043a522c1528355152629445208a79150e14ac3ec8a8c86ab0a9410e8bc504e6570c1d8880906aa2e4424c8b9c86ab202430d838b06aa2d5a30dc38b06aa435a1d8cac117bd0a96404821d0646522c17d82a5076228fc51c83af23190ec640483af0762186c37096051515186e30d918d1501186e1d886db2c090ec64548974854b08745e282732b862024191861b29160bec1d882a5160e20245cd8809071a46345c942a5843a2f1413981912b860c8c821861b07620a941c5880912ce0d545aa496783220e2c404807906aa0c7c0c5942f295637649958db8854b2024a4582a487632024a458191054a0ec44b389b189322e3a4b3d50b103a4864971811d09a2259c0c443b198aa2b3c5a142a585f60ec44db89b1054a46321d8c38b07620d544d143b185f60d548c6899c86ab06e41d8826106a9186e40483232916196417d861b07323b445058cbe9da33b745274a0b94162d9624c8bc8941731545058b648c37186c4e04c55a59e12641ab4bc5864a2f14404821d29160c8c1df8c55150a2a2c5498a4f147e14b41324c55978a570c7688c55093231c2768cbc52b863b446368c5189323142768c323178a570c404892309462e6c5678b54978b2f14ae183991da2570c5e284a30936313a5e2d5c3178a0e646f384a319f13b765178a4b259e292241bc2b303220ecc1e1818b2c0252ac0d0855d106d2f1676e95c329160e645e286c510da0d5c03c92c8978b3b74ae18809043a2f14251849b22622e2a5e2c4a309362f1276ed5c30646248a768c86d18a539264368bc69b7f1aa497f435587660d5265fcbdd13862d9c76e8b18987b4d9c822484996ce06e41aa461b8c3632fc4ca461ba31a271a1e2d35320510ec613081b907610d561aa8fd287633f2c42493f127da3fbc81382551da10d5642493f127da3fd481c82551db50a867248c3d1b0e07d478b421d8c36087415083b307624cc4ac882ab23e90a8610e861b0e560d54150421d8c361cac1aa8a23241a0ecc1e28343043a4e1a47dc26104da2d4a459cef503ba3bea456d0291c32037c74748a992f646344be461b864a20241c883590322488ca29861b2916454482185530aca22b447d889312b6156c1f186d5037258dc03c8dbe914313cc25e488f93f227ec8c689ee8c37570c30d9151110f12644a0461b864a221c404819124460474ae182fb2916454430d88a111524b3c459461b80f2126430d8356910f0c94404945305f6522c8a8855b111e221c1c7918d112945460c890432446139427084db244a0d541c8952106ba568405a87b4a1af12645a24b4389322d0a4f3c86d13cd282e36c84f90e4214a450586a905e213c41a593550bc611142bb92f90fc50bc636c87210d520bc49784acfaae60e3c9808ace9dbb55cc1c787d110f2446261ece4903d2079c6cb4afb880e30f21add3a527264f2a086c28b05de043400f94cc821b232c103820505163bb41ad82bf0582046c08686d31db90d6e4658205068e54840d881b302620d6a13cc6c728920c94163827915f522e613090d68c8706940cf86428d6f22e435b9324a24709b489151438d920b1a8a0c3952a412b8e5718756a27b0dec8cf44f589ea48d2009c01302b544ee24f9556a247099c50e4c01891e300287fc1a5033e0b0286dc6fd24d931163af8c44963b2c745f14493892647da009c15f0a12022c00980431d5543661a382bd285943460d28555033e159c36a82c0916f1b9445b50c59b3e3d6406f8e56a183179486d8200a12b0ca41615087872a0d1c93a505f868e153c0d9861f04152b0624c8bca957f2b0455f954d15791b0ea9b86c2836b19840da420983b6082249bc385126d3e0e1a393749d570d1ca314caf868e4342094c3d902512f861ec90949077) (q (ReplayFast.packedGroup 6 0x2b140c88ab324ae21f43f8813f01060e0419bd6330209064602e8ac5027e020c0c8888f0fd2049c8d38af8832304fc041805d158a223c0c787e8827f064409f8af910122acc19b84c32c52262c02e8ac51b7e0b56a458084827f2024559962913160174562925710f2486445d82d5010a03dc279813f02090cde404837100ba232419b86c712e20dac192875d25d61ada02ec05d1316514c041805d131657d40c7918915660dec54f8ef123762be413a830128b6463443e80850fe214d4a778112866f14ec19b8ac528c201744c5433795f258a4404933113162acc07b9257066e21e216ac05d158a06448d284c30e460d1c3da92a1284a2b9c0bc85232916021427984a710122acc099925709a621dc20090af235236fc57c82d50d460bac277873b15be4b0c28385d324f210ba16ac32503220d1c9508ae70f6a0b1c0249295030e126c905876115ed017602e90871565017608f835d0322217c0418af905fe22ec1a9808525b2129c279875b070a1b8457b826f0922327c1d487e70fd622648e0880d24320b54977956d00ba16841ea435d86ba020c17f885f15f20d4c3ee875b15ee09bc461435d820a233447d846f09850d4e1a388cd0fa2020c95e832507220d740c583530f6a4a8494a8761007e4b0c77e47d191760214279811f09860bfca2d8721070a1b8443c8eff24321f440a082d503b6041242fc85f156624142618873010a522c0418aa5098621cc042948b01060cac0dd8a9e920b217c55988cd11f6020c1958a9f11ae06ea47dc39103220d74998487390e64b2242fc133237a4af442f87e995f220244c580832cce202404187e9239a2b12462c4ab1c9a02ac9f3485f918a217a447c8c5111e48a426148c58616041242fca9f07323bc4a3b908715891fa6373888f098622ec18e91bb010a262c2968399068e130c1a490490e460e048db8769074a13443f487eb2352486442f9650911f2324466888f0e4a0e04afc8af729b25974887488fac562be41958399111d1f7696c84c3239a1f7455948c3823e0e1477f8c9f07521c8456f87eb0986466490c91a5010a03dc8f547dd820a11be5678a9e877313e4999811f05fe11bcac99257075205041a787dd077121ae775818320b90e2e08c838b0d4621aa1c5c119071621ae44b9087111e21ac24f8abc90d721ac45bc49f130d21ae57e886b0105223e041898b153e2b14435c30d1de251da1c5c0830da2130c843838b158a262c424c3492a450e2e27b85292a16206c40e91a9100247548f38982810b2bc4042838b210e2ac21c5c849031e262427c838b01060bfc1c289370a1e14f441187f107523bc454e4849810a46f4558838b01062a741c186e11092262427c82ff2c0a130c8d280f71de2537498548498716020c8dd921b15e50e2e04288c5032220241c894531562262427c835d234a4ba42614085810a2b0a1bfc3b10a790216042898909f22314461837f01064af44048ab10dc20e2c132960507620d1c2619623132602dc503921286ff21241bf8a9c909302144c484f910921f9c3f791c123e2126424f853d06ae2b74247850f15d628f4aa64849953a02144c483991de2211eb3383a8810b58a424f8add010a484a13ad1ef09850216284818f02464244b3188c5118604940668a9d021e057c04282d7020a09d49f6924f15610f3e33683ce8fef02fcaae4113822651523b1c1a326051b1670e81d51fcd1936ad790390cda41fa30bc617205e197481846178cce198481a43cf8cca19ac83d43cb886e118a1e2caed15450f0e7a481f51b210ede3908a0486df14a4390886b0e750db628b817a86d3432c6fb43518aee1fda182c2e7058109e69319358843b23ec957401383220c14009836f043a1d741e5839113220f3c62286c7289209e44b890ff21b2189c30b8f830ab215941db430580260f0c182836f0a7640144ad89592b86510462680bb090a281c62e430580260f0c10e8c4506a20e64ae1830486a3004c1e1951906de0874622880928824cc41a8836d06d2570c67c4369878a13fc187836886db239c2ad836c879313fc89943698b760da492d8b668787004c10e8c452b864cc41a883c3094631421e1c0f72b860e6436c84a30d8a21b47248b4125ca21e490c81112296279a1b6ca152c010d46a1d915080af015c1a840139012004a1a8c84718621254625431f861e4a1497143138a7242bca729230860b21b4625401386da087400983050322570c92988bd0626126c5c54313860a0db410e80130322494c476430580260db410e8313060a0644ae19253189e126c63743058626004c1b6821d07920644ae1925320860d441e18305063e2b3c30dccf915110c160c8813306da08740c48305025a0c0c0439070879b3f6c9f08dfe827f047c09f43c98626004c1b6821d0322570c92991bb12090c4e189801306da08740c892532b86128c24c8c528627004c1b6821d0dc20644ae191bb24a6186c1a8960507160e3c189435183220db41c89151060a2b3c2ad431389322c4a182c21d06a109ce24c849f16f50656a7c864d01b2037c71f4013a916004c0ca8273173631c44fc8b55159e2a2a139c19500260db40c8830504e62d9c5ce8b9313660f348c6830f147509ce1b68191060a09cc183811f07860c4c5ab8bdf240e21e43e8884f15190c4e18383c3231a2d2c5678a80860b) (ReplayFast.packedGroup 6 0x4c0d192ec80270de40138191046e005c00983d726ee156c1ec840112390f662ad80170aa6004ca268501046e134a013c237004e130c1ec891d093a247a1ecc0131292156c1ec848c898708dc009944d1292156c280891307b224ca246c02700265134280893312ba12744b143d9802e0f64a85840191260c34a3d43d98802005a05fc0bf00b90ee611b8766802f005c1bc896500260f5c9bb889512b608dc261892086f3123400943378c4a0172009c23706f2004c1ec89168027156c009833707720de444343b987720cdc2a9c4f715a2100640c91c107b50f8e0c7832487b70e1c88c43d989320cda1dcc337002e16841bcc0270ac2154c00983b911190cde19b888d00260de42a983370ac20ee61dc862e86f30cdc013c02706a753fc02e4337802e004c11b895b07c624742b285530daa24f41a9855b04c60cdc1bc876707ae111483c4337802e004c11b85650aa61b541ec833720750f6600b876686f3005c00982370aca154c36a876721090d4e49e801712b6004c1f1895d046e15942a986d50ac2255c316876d242d00962769234802701741a9805d002650ec00b8561004a156c108840104c60f641bc818f07b617321bcc013080250ec1bc89090932240a1bcc53b06f205e41318013002e480c99c876b054e4c6a200c40112390f6e00b83bf0a764b5438f943b07b60ec429e881923820e1c8dc43db918224221ecc25d2c5650ec02e80130ab60f6400b83db0b9b256c2d0c499127d0f6e1ed8909114611be1c3952d2a550f6e46083b12bed0f6600b892111fe24741d88938803f0d1ca204017802e007c8dd8237235a0f6c308808908de24b448e807b0b9a0f644468a690ab619cc2d045cd88de24f423791ad0c22125449645a184c60e1c6c681831bb111be11b91ad0c2211bc269c49f122511be23783db098713e4568881923821c842ad83870eaa18e4534446fa35a184401383d708de4bdc24f893288df46b424c83d51281100624c891687b746ec44991bb235a009c02e94ff0932222a1ead44700b90d4e3158352878b104c7084353817e0d4a1dcc3d707b6589a1c5c34916790dc699083d086bb1c8477f43538a7255e219bc67314d108d61a38234864b0d1c6d842d586f2017211ac23500b909d6363960c84570864115833e846f004c02e4191910e2572091cba917460f7c5d24113846e0172082c4f70e7e542a042c20f05d60b1a041c535068e517202ec105010a14d402e81230322020c1a388bb0226263c27b838b13020e1499984c3233222da0c8c10505a9048e02e84f9020a021445d948b0106048c46788d303222b2435884c32332127c5704191820a0214a458083117601748439155156e2bd42614123820a0214a4580830232017427c8133061a0e2c0918191154e45542618ad1103a20048cd86a3112e3eb20c8c4f902eb24dc3e2931682470c34082808500ba1c949148937093e130c8cc8aaa820b0d4c09191bd00ba05d40418191072209d454a80f7228e04120c8c353024646f40c8833684eb048c1a991a5098605d4041805d09da149429e88192382516c8de834725422ab424c805c83230d4c02e918906f606448f78861098506461a9827506a6048c8de91bb00ba13b45519235156d048e0c883b911aa23441ae812302ea020c19283810e4a0d4c02e908d1032208c8e087f10eaa2a8c1e29115024a4acc1a4810f06e10ee619281750106488402e436b868e3df21aec32503220d72192c19106a605d4041805d15920c944c1908d07220c344118aa70fe204bc0c48a9706f60daa192c19115921b641a9805d09da46241bd874504e906468dd819106490abe39983490ed23df20c8c05d09da149429e88230fe2206c85781750106041415791e105f60c243218190855f017427685250a7a20648e0817501060e0439290a7103a48641a9897f06120abc09e834901ee0dc68d284c2864b017427685250a7a208c3f8817523760c921a9c18f06a60dc419bc98102ea020c1c2805d09da149429e88230fe20cda1c8c4ed0a4a14f441187f1103a486440c91c111320e1437083b90ead0dc61a9805d09da149429e88230fe2207490c81750106041418491e1020a0174b208a9486a7421c02e84ed0a4a14f441187f102ea020c1a9835d13062b241868a97070e0dae77883a886bb017427685250a7a20648e081750106515c4c7817501060e0402e84ed0a4a14f440c91c128ae208c3f88f5f108d0d4e843812f00ba13b4292853d10461fc40ba80830dce0c74a358105064a0e0413483a906120642192c1050106260c184925c8323208c3f88819238222044bf92c7222a26341a485cd098505d61cc92bd101206440ba84c3287623ea0bac19128a60d7440c91c106a64aec4bf835306ba20648e092bb032248940ba881d1002017485f8aa3064a4b342518aa082eb0d7440c91c106a606440ba88bf11f6130c95d8a9a86bb423402e435380ba42340c8835328a626021a9c8b5032223ec02e84c311da207440081910f322adc36c92f1061e04120c8c17500ba0644370835306ba593424c8abf0c722b8a1aec48f00b90d4e0c88aef00b906460c8805d117a2a9c846872502ea2aac259881923822a54972838d27121b643aa8aaf156e18e43b085070ba6442caa68683038646aa0c8c4a300b905d624f805c827f0d1c0ba405d80ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x274e056925093a314641a249c584d201e46f149b584c62cda421c0cf12cd20ee6bc8acd1076210a4d6c32f1fd526861978331201920ee41d89d2932719fc0894991817e0cdc230498f8a9a195a4c6ca4514da0d2452946978d2e448219ec33d258125666708ce30e6e3372122c51d0a3625641228d2c9317383471187371c3d262672a80e31ead261e02f80169307260c71380e31d49260e06e95d692ff24f44ab897e930311147b9497f927e35ba4bacf53088a3d3a4b9c0cf12c525c66b980dd1ba924f606d893c81134924949808892cf045c084802892cb553c194475d85160ca230ec4350c3a1d724b1c109022e005a4aecd891b1a07446c34201a1f61f0c14182850016151c100495b814601a401449599a7e14824abc0e51f99096e243824d04b63d0a398c69f0e6125562d98808929307946ee494186ae12642428c56927f037406b8d52927b03947cf42cb85963d12499cce5126607bc7d4493383ea3392496c4992841140e49185032b15248e24c849b04d5140e28189232a9a128c5fc492392463002281c26b17ee553449143f58956140c1fa88869247128c2488bfe81eb03d4014492189ce130c0c443b789ee0eda30bc57722a50a36148828d072d0f3e1e78616923f16cc2b5491d857a0aa487c44bb85660a7487c4275a162427a0bdc34702f502f605e9622804b09ac25d89c5134200944ff9459117a08dc4e8921b13fa27fc4e2827526c1009611b89d113420e1c25d89c510c227f48e688bb117a00944f844bb84d64d84135823713a20e0425d89f10dca22ec4ff886113f912ee1a3823713a213b4292908d1036208c85787f1017e18b407b884d0976268435183dd0716233c4ff46e5972a22ec3b546e38dc61b9435b861f0e9900061a38000918342341ab486d97f221b4607405d91820172115c22b00b909d613a805c8ec71d8c02e48939126017248bd55900b90a5e14b805c92274c7c02e4909a1b20172086c10d00b9241682f805c887710ec02e488191020172481d27100b923fea6d805c8a6714cc02e436386c6017247dcf7f00b9217e42f805c8c5318a402e437586ea017246acc4700b9234e91e805c91a3540c02e480990120172105c20b00b9233e94e805c919b2dd402e423384660172464d50100b92316acb805c86c30d8402e47d39d9201723e6d04300b918b69bf805c8c574c7402e4627a19e017230fc62d00b9186630c805c8447088c02e41b183620172110c22100b908a6114805c817702ec02e421b84360172109c21300b9085e10b805c842b085402e4207840e017205ac0b500b9185630a805c847308e402e43658c4e017219ac61f00b906ce0d9805c845f08bc02e4205840a0172169cceb00b90b0e315805c84f309e402e42af834a067c0888327057d0a062c4856a84d708dc10cc33513ee0d1c60482af043214ec0b88c6f0ed21c841408bdb04d63bfc45e839525e90a061c083491d16035c435421980ba48f41a389550f9a4dfc10c85610b3630245a9833513ee553c87c88bd05021b8417f811f196d086602e83470f9a05f405a937f181209ac91e833513ee25542b085ef05a6553c1ca802917b6103c1b282192c5e31b210ccc0904d62d4c19a89f700ba1b1c18e82c3058e2a2413e82e704320c2467b8fea86cb30245a9838704d60abc1a38c6f0ed20d941a4886b0c72409412a95b30332400a169c33513ee302445e83971dfe0b4c3908c6e8f9b2d4c07b833513ee30248a38a8886cb3024b308c6e855f0d1c02e89552086540c1578179200a04243e886350f9a1582157c33513ee0d1c604853b18de1c841578bdb237a09ac77f88bc866b0d1c0c7833518c60174a818c4b21220dec604962b237631bc636918d23420c045ed839511790b4e6048b5307064554631872b06ca14ec195962b13ee06ec27982ff023e31b43e986c70fce1fac850889924321b84169813d050203dc8fd47f78fee0172461c34702f122fe8dd9485117d17561c185d4918314eca8f48bfac561d9245bc80d0e310f1e2d483c6916b411c37890649147135c27284e32155115688e8454912b1c843928bde8027004c4624279802609e23b1c0130ec5224e009908a852f004c14b459b8026166a447c01321b9223600990809117004c83445f5802617d2298c0130a61221e00995a08c6b004c31a45ef802617ba440c01324c921ce0098d7e90bf004c89a4629802618a23e6c0130f991f5e00987d6908f004c503480d80264852404c0131f611fa6009929e8fbb004ca7647d18026447a13bc01304ed1ed600995f88f33004c5cf47618026558a3a7c0130e9d1d76009954a8e7f004cb004131802604c2383c013250d16de00985b68d6f004c931464380264772087c013021d05ce00981728867004c219462f802642e2316c013212515ae009856a8053004c0144625861e0bc2311c62303da07bc6ff4623a4763eda2ecc4110bb1184600984e92b4205fc05740bd816e02f42d045cd9a0649a465842cb9f0e0b2c7b245a18026447c0c44565868e3eca2b0c55b0aa7154c242848f1895156e248849b094630fa2a9cc5b09323102269c3471ffd130e3738396893b188c02e448da61201721ebc36507ad05ae0b5816907b11006383876687b352fc02e4231846201721ebc72b28390de6802805c832313e43e98f3d1dfd009e28c9336802f) (ReplayFast.packedGroup 6 0x287205cc4df09c2003415982a702060bd4164803b057a0d1c208819f02de02e468d8d251a42343434883310f220a141da87c91a461eec0fe416f9a12340c67f8cfb1a0a15ec1988f9d040232343fa8037088e0f9205cc00d054e0d1c26f84e10566040c17a82bd009a137426a816f1a5e3e741a8842f0172150a1a8c1f909be138417a851b096216a455d80af111a0d420b7c4df059208dc02684ab09aa0e840b78d171a2a3e7422d87191a2607cc479445b83f2137c27082f50a3612c42d48abb015e223422d416f87420cc41009108820700ec0d98237001a0a9c15e82b3068e067c28e84ab02de00241a281031f3a34bc6a28d051a4234541d08331141a4afc5d88b5f1a7e172c166941b27e225620b7c03b046e003415382b3068e086c6978d051a4234541d0882d02de3382416c4dd09aa50449f0842e8f23137426a842f00c64dac6614103833e24fc00682b3057a0a9c01d810309ba1354a08828688b731ec06c8ca286a3320406c8ca6850f10bc088854282070d1c11b84df09aa040c38c823304c3044441d423389be135438c851d03f20d142558d1b19fa349468f8d0d19b60cc40ee8a4914a21aa4527410383f208cc11b83b504c2324467e8d1d1a4a343466d8d2301320f4c2bd86910bce20b43df810284c30d1c22d8261050e0d4464442618a3a0d1c0fc834519f6335c198826086a314741a381f9068a0e841438cd919be0cc42238ba4850f0e8411d81d9143909fe1a3835104fe33fc6498cdd19020a1c6984351992233f466d8c7f1a460a1e04c81db11c509fe11b828704fe323a143c51d068e07e41a28331050e0e8466b8260850f290c5af8cd7059a07c463a427f99f6037c63d4261945e2d7c1848111134d00ee0d98237001a0a9c15e82b3068e24fc208819f0a3a137c27085150442084c1118009068a1d3401d826105ea05f46978d211a2a325c6708331059a08945b142618b521e04a0d417d82fa34ac1a88c9282fb137c27082f502fa098439b828706a2323c13f8c88850f344466f827f86620b345b642619a7a0d4464c417d99220d4468e403b89ba1354214400d84c20d1c28a800d19fe08840be400d846e0a1c15a84e1007642d413082a9068e14741138a09282600241a28cfd196233ec63c92b5066226e44b682fd0f22003201dc3470a2a00ec7ce817c80770d1c28a803b129a002201dc411068e0a1c2c8826104fe010c154819f0962066c113941325e632c46818cfb1a0a3284075803b07a60cc404e95dd0f721dc402a8a068f2308043c8427f846e34ac67f8d2f044223ac2bb8c93001211344fa85e50ffa210413f860884c30a1c1a38411033e28145058009044e4bcc7ce8261196a34ac6538d2f007615dc4a0426180120aa4130833101ba328a130c34704ba08dc28e82a9068a0ad413083a1194909865218261161d28361d081f31485282e1a38515129b28240be428789ba135421585cd050e34f41138a09001234247ce8d450aee32e401d8411033e4bcc6568941929a1ee4875844507c909c60f982708b9b08841134287844e24fc25582870b9a340c1ab8f9d088a3412143c227141200241a3819f0a3a137428a84d5050e34ac11b8f9d0e9a34ec2ba87371282426441c90fb129a32a4979842a928309bc25bc26d14c10a1e1138287068e067c26e84d508564bcc06e8ca6850f089c5048009033e3e744a08287096e1cdc50292f3193625343df877d088a185a504c93f2ac92506113893f033e146c50292f323462502503c0b5005125062558940940b137426a842a844f0d1c11349ff93ee11344fecd3d0e6e34aa4fbcc930e6e32621a8c09906a127c61a3817c927f146c28a845d1f3a117a48cccd30a4123de24c8a8c91cf07dc48c48b7831223dc3e8461b926a186a453c867010d225e82381e11fc11fae8328e0703ee411a3a9c8a7290e010c089461d807e011c0ad45bd8d460c7a266c38507521f9c3f791c123e24c5c8e243c98d4623fa1ccc4f92c7e55aa12dc7cf141a1872044c05f011105dea8591d30ba905065b483a880ff43e40144013826601cc1cc830907521f9c3f587ef238248648f8813901ee004c26684d1023e1d5c3a991050a1e1c7c29e807f028208641a3941d02ed086663891cd173905dea788bcd007e57542f7886f21522e6c31e92d90eb608620a0c3470e4a1c7c44a8bdd16ce14ec18e86c702fa0b1c7ce874c80ff1c940398309243204e407b880102660e6437785bd07921bd410c86a300fe0504047889718ce2e4ca788bcd10dd05065dc889717a501fe351871f026612dc1a3807f112a14ec24e874c80ff0d1c1cc807f173a14ec47f407f872a21bc1a094ab0eba0114825401380e60c2409c80f72306050403f84cb0eae441400984f909e604cc1cc8219116e18e40bb825b0c8a2d2c5ab910d16a905de95290a30a2e017c5e6817729561d2402290e518c922de6198c35221a30a2009c4cb0ea61c943ab910509f213cc99392ef04b613e42798133011e18e4009425b98ae317c8868c5c8027428c5aa88e716962c645ab80cf002506de0db825a8c4b43fc45b452d8a5a18923fbc0db127d0b5616a87f685e314b4178433d8d3e0cf24f4c03d2a25256e0d0895a8877185421d469b834a1a6c2b54747868e1d1a3fcc1710ff1279e0ee917e910354844404533846e14ca4c9c993045d)) (q (ReplayFast.packedGroup 6 0x1d3603983471dd2036c7034713846e09f2383c41128511b361a38ee90d7b035c74346b3a1fa083c0bc91448d3b1a04837465f868e076c0fa865b9fc21e6c8324089868e0222314c3471d8512d626f84b4850b1ffc142849f14e518761a38f7685a70d1c169461783c6075c6b5824d1b4508061008616894b24cc25246179faa185c6ca8da68c2f07bc4a2460b9bf237d42268d568c0b525c10745eb889e54f22f4c5ab0d3902e601f80a3017117363058ad68b3b19ac7ac457b8af641fc83e865f206515ee84190370cb619a481c4543957256741d4417989b24aa20b9c37902e605e2264cce70ad50f161e28e0f083241d21e2c4150789125e26484968a071af4366856a876b0ed44b344b78892026486043ad83ae0eb225ac4dd095e247a256cecf17ed08067ea81ed040112966fb91b11b4d12261d8888288b73e14593838d1755114e11b8a1c881b166c31a43f3806e15dc22690f68497092c47443e7868e3a2a037c13105f101b6037806d2cae53121f0c11107250f4e0cf81a304610f1ea748520876b02dcb11439f8a7248fa1a8c4ab086a0fcc206870685e3166c8d142e585e2111427842d38a761d32143c1710be2114c21f428594ce1264531427f9d62035c72b4261a9ae0d0212fcab51cf50926283962509c64a0c15b8712848b078c784423da136508a119cfc31f46078c6d642259a82296a100c1e103ee36820fdc3471cf505f61a3900282b70d1c812414d8eb64b62091c31b01df028c30e815b0173017c014405b8602463201dd5c12119002611084ab001a1e5400482230a3614542328357044a32542228c968013088c00482a70b9900261a3805b044200ec1098008807734bc68a803b1a42325c255800d0f2a34ec28d851508ca147426e81f906620d1411b81230736351c69b8cc90306089423b8bb31782104c2448d3f0d022f1a02dc51b0a2a12ac00687950442119428e805b0e3a00241a38345044e0af43a680ef013205343a980b8829b17946958d1113fa4fca05cc2bd046e1c74004803b006e113405c8d1b1902040c699803b001a1aa469a814d0b521a04256414d89be135438c8d2d082e306a077c4ab001a1e5464a8c93191e27dc19894e080b7173428d8515095600343ca822108ca14741a382bd0e9a00ec1a3805b057a12ac00687950a3a08dc1098009068a05f41f083df01de02e464789f706622f2a077c4df09c20bd40068d1b1a1e33741668a3516e20c24088926e8173026487487830f1243ec3be95dd0c2e0cc439b8d1680b70af4255800d0f2a32546958d3d1a3a1cdc11b8449020500ee11085152755003601d834701de003201dc0b90e660034255820f033e12bc26f84e109aa08dc1a3805b00760b9419b8629001207ec212814d057a0a9c38c820104660bd413042018b5a1db469a8d0b1a4e0e8428141fb801a00ec17280090956083c0cf84af0c520ffc02d834709ba135421883b50b5218b426f84e1054e0bd413f414d801a0d1c0a6405b80b600320b7c51502f502e61a380b881db15b42ce86b2817302e400684ab057a03b20a6c4ab01d902e600680b901df12ac10782b30c5902e600680b909560a9c076c62d041d02e6255800d041e00ec19b851d05a608dc05c8851096e194205cc00d017212ac107851d046e0b4c02d8cfd19fe33ec682821b0299016e408822100b502e6300803b8a2a12ac006820f0a3602fc231400d8a3a24fc1a3800d05660af41538237007603b405c816f01de340c67f8cfb1742040c2268c8d041a0536004834506622ec4528834f05fa08043ed410397fa29e4184811113d503be49f8347001a0acc15e82a7007603b405c816f0c021454077810303e607c40ec824512b216a49f1814d190d040e07780ed017208dc00682a7057a0acc1a3893f0a3a12ac26f810314aa18144ff8a5d041a131c004834511e6290c69983311a2d040e0778411127e0d1c00682b3057a0a9c01d80ed017205bc1d0839f1a563314694857703f627fc4fb90ed012a060c65340ef927e0d1c00682b3057a0a9c01d80ed017205bc11b8103041a002411b810303f62ff411e80ef088a344211ec4451a5507ee1d081691989040e0fd83a11a56324c226810283f718045fe8445044a32520b7c2371a3633f468e8d251a1a1cdc0778009041a32442268bfd020709a453c40ef846e14740fc8331068a2ec4528834f04be57a43ed40ed8076003415382bd05660d1c208819f0a3a12bc25285150e661d3430f821b1f3a165c004819b0206346c67e8d1d1a4a343464883d30af61a441988099006e0d3c3ef87db0f8e43ac429882721f6080414483e70d5e17ac2f481fb01da03bc25a86db100608f411d92448207147400682a7068e0af428a874d033e12bc30f82b30206137c27082f5046e05bc2e5826082df08dc26f84d50e320982081c51d001a0d1c15e85150e9a067c257861f09ba13542d48286817300ec11b800d054e0af415983470956137c270810305ea02e4004821b1a5e35146828d21074205bc26388f303e607c469f93df190905be01d80b90012086c682800d056634841a38d2f07420af46a284df09c20a9c08182f5046e12acac08d4302de23cc0f983c71a7d05be01d80b90012086c682800d056634841a38d2f07420a9c08184df09c20bd411b82bd09aa1c642e5879b27c632ac642824903e2) (q (ReplayFast.packedGroup 6 0x3ec2f18577089a203a553c237117628e429284f914621a8c25e8135826a0ea2418c1350e3a05a44184aa5846e300a0a2c14513e12a8e28c817a903f05a44cc941e868f0d1c40f4173868e05ca1dac3470769097e1a3825e95430d1ca9a439f868e0e7a1e9c34707a52a7e1a38f9a878f0d1c1e34261868e098254ec34722212a6e1a391c293170d1c4c547a3868e1e8a4e8c34713a123861a388e093270d1c4c9448d868e1232315c3470c551b8e1a386e2817b0d1c05e4379868e0de2199c3470665233e1a388ce95330d1c99c4a97868e45021ecc34707b121ae1a3886a86db0d1c1b64279868e09e2507c347141d0c4e1a38312852f0d1c14b4913868e244a54ac347178507061a381c08beb0d1c2fa4a89868e2a62534c3471c0515c61a3857091030d1c4404a63868e2fd2529c34719d10c561a38314949f0d1c57f435f868e0d7a51ec347161528d61a39622918b0d1c4624239868e08e250ac34729ad28361a38f4c94170d1ca904a09868e5072502c347255527fe1a3945484170d1c10549fd868e4baa117c347045d18be1a3862e93ef0d1c72e49eb868e3a124d7c3471a59269e1a38fde92b30d1c7dd494d868e3a0a4a2c3471fb925061a3901e927f0d1c7ba4933868e34aa48fc3471c1123ce1a38e8891d30d1c7bd48e3868e3f8a468c3471f8122d61a38fa4912f0d1c7dc4113868e044a446c3471e21214e1a38da884630d1c1184851868e3d72418c3471e0120b61a38cfe904f0d1c7834811868e33123ffc34719011fd61a38d1a8fd70d1c69a4343868e0d0a1a0c34706811f261a38e008f7b0d1c70247af868e40823ccc3471c151e461a38fc88f130d1c7d54777868e35623b9c3471c951db61a38ec48ea70d1c793474d868e36da38ec3471e951b361a38d928d7b0d1c7b346bb868e39aa34ec3471bad197e1a38eba8cb70d1c7194345868e0d1219fc347067d18b61a38fec8c430d1c6e4460f868e35d22e1c3471d5117061a390108ac70d1c6f84521868e3f92262c347209111fe1a38e0c87830d1c820434d868e3baa17ec34720b90b8e26f82f709890b3e1a390250c423a2a13ec63b04d5092e21c852084070c2417e89ae83ff069416241abab0a15aa0c9c34711a105961a3862c82930cbc167824a81ff294c52a847f14ad02361f1883a81030d1c040408b868e3efc833887f1c110206adf805f1352044a03bc347032500ae087946e802f0d1c41d8ada800f0d1c003902301ba3ba47bc8183068e001c81180e31d0e037477480e51c0e42445e64007846e0d1c003906b04fa19e48374007868e005c0038d2f00563a1c36680e301c2408c7038f7904260234021805f0102060c80094ab0116411c82d85e7013214240a4825303fe33cc3dc8fe10ee64f22015c347000e0884811802b068e001c11080170c7201dc70380ff0d0e02fc30d40ff800e067c05c80492956519408384270976467203bc347000e08840729022802f0d1c00b8ee900ee001c11086bc80ef0d1c8118017005703747744017868e03fc70380170cbe408a00bc347000e03fc703816500561e6c7f081df208e005c1a383c080570d1c07f8e07000e0594743802b20ca1fac0f18fe10e3a48bc14e900120b640fc19f8ff90336179c04c82b304a6080c46f8f0500ee1ebc3dc4165868e0594110902282cb0d1c02481f503b641947f080692802050eaa7895a81ff001c07f8639068e067c05c805f0086022ca5595bf254a145c083945481ff0d1c0038d2f01fe0d1c743800702ca084c8008099008652ac02f808b1fc21d2c3de87870286225c832842520c200dc3bb4165868e3a1c071902281ff2aec30793ec811b0d1c2cf85990cb5001e1a386cd1f7a18e41a68e0700be001c04681652c1603fc78290650d7600e42b9859922061eac40a85c30822104c045804520c105961a386cd069a381c00381650471050e1a3814282cb0d1c0a18bcc811b0d1c7de808d204607a40e8865a811b0d1c7de8d2f2c1603fc83281d71fc2068455d93ed0ac616c416e82d905c61e640ac8113011e023457d95a881ff0d1c11b80178d3a09f2003c3470d9a3ef4823800703da074c32d4007868e411c7de80071e0a00e400b874d068e1b343cd8fe102ca3ef200bc34703563ef40038f0500721b341a68e0700be18e483286bb0ae6166488187a70f560b1c3c988150b8610442099061008a163c1fe928d002e12cc09980e901fd06ae1a38fbd000e3c1401c83930d9a0d347038639022600fc05c80e90356419435d85730b32440c3d387ab058e1e4c40a85c30822104c94490610266163c1fe84b301fd06ae2e087a10e99001e1a386cd069a381c02f8fbd008206ac83287530f42022c21280068ea70d1c0d59065069a381c02086cd00be170400b80410d9a041ca5545c1868e43ec88e86cd20021e6cae38fe083570d1c7de85b50ae6166433081ab0f5620542e085c3116a1d4c83641ab868e06ac7de4753868e1044209942920c11d361a381a91f790d361a386cd1f7a01cc017874d0f360d347f09047106206a41a38fbd0d9a05963d0911d22b605923a6c3470c72419435d857325610d361a380e520461b347de879b1fc207541a3869d06991b361a38ee90d9a037481146cd868e3ba4366821520022b5c3df881704aa179c3a68e0708d62c3483287130cb2191c9ef859f1fc1) (ReplayFast.packedGroup 6 0x22429c892d17c9022611b805b0d2a063c4e584f90dc208dc0448be900b61a540c789cb09f22b4440e9219103247043908911121a2dbc07c80f715aa21345f786a70d5a2c848e68ba3071a4b943aa84d10dbe190409e813b0a9601e496240f9846e553c0448be900b61a540c789cb09f22b4440c91c10e42243c4f880f90d461aa45f791cd063a2e8c16380491642123c1c680750eaa166c07dc63908f103e611b954f01122fa4253805b0d2a063c4e584f915a2206c8d490af1032470439085291222243448784bd09721cec07d80f90aee09ec8e68ba3017e1e5c5f280551642180c22192e50fca1b7c36e816684f708dc02d85290e421a540c789cb09f22b4440d91a90e76180440e8801103247043998bef0ece1b6492a90f30de618e444d8bec811308dc02d8695031e272c27c8ad1103a200440d91a91032470439085290e6622ec08c8bef0ece27c443086d924aa0dec31c874516de042c044827b0d4643cc39d86f317da25ae300889b8b6a1a0a13dc23723f209ec4c54745846e1a540c7805b139613e4370d23516411a5611b890f02f6230c023873f06f608dc02d886117de1c8445d810917d243d484693330e8a20645b786d723820c744458755164217fe32280748a470f2402d962b0a46423440c91c12bea17fc8dd8c3a8bff516c8dd8b828a470f2428291bb18590f262ff86ef00b642440c7837b10c21a541e4962b15362efc29188828d2b128c02d45ff8d2a016c25185fe8d2b515c43d91f100b657dc84685270d2a27643e989d48d2b515cb17805b10f20c34afb85270a46486446c80e5027203dc4f880bf165917fe37783c900b626ec18688d916210f2611b83c90ed61a542ff8c388d2b0f2402d84f72c56483401286a3061a466ca0b8387166909ce8e6805b0c2646ec45d82730dc20e1434a889b185e0e444ef489b870a1b8491a960509da2762139c05b091e01d41a982728d2b2ce4b0289968c270f2429d91cb01dd0f2634a962b28b20f24180830d13550f2634a805b2c56516429d83c91356184c58143c989ee0e14a0b83c92335184e1c386128deb598c09289ff019a043a34ac5ff00b61a545c295f513be0c3446c8b388d2b016c90d8b3882ef098c0bb46138db2505c1e486f481df1a5430982fb1262226c4ee9663031e0f8c088947101dd226e1848a6a8d2b0e1c59b461380b6184c61d8ccf136a0ea2309c05b091e01d4309814d8932306a02dc237029a30cc5f5805b13b60c3434a8c3528f62cca34ac2370d2a2ee45f5814d1866016c4ed84ff061a2ccc29d86d9070e098ca3c85df079209aa02dc237029a30cc34a8bb917d658ac61a95f50a0a42445bf8c2906f6016a0a6c14d2376276a0a6c23711362dfc5f582ff16660e1c34a8bb904c60ea477f87e70e42470461a909d029a09aa44dc695239a2ee234ac89b0d2a46ec6194695913608dc5f583810656141434a962b1869226e599823717d6276c1c0896b1136305a4b5c23717d6059407b914714cd23961a98074913708dc5f589db1666098cb178c330882226c61a83d500ad227e28f82d2913708dc39289db17d60d2477c8a668247553c0c7966307c6044409147978176281a37bc34906d517fe2ff86f70f2e0e1c599479793b60c3488c887d0fe253ec1d446f790c208dc2ff88710dee1ccc377876706f60e1c1db86a30a6a0464584894b13e2136c0258885031a4a243cb898a90e31aa4407c861076f13dc29483b70736465237bc9d90db258141c38b308bff1414848837b0bfe57d4430869598522ee41a48a028bff42441bd850524722dfc02d8c2880eb308403a8871183d01d611b8be7113e275c44d8c2509ee129c292908d10322074411880124321fc44078b7d28561bdcb2086950eb21aac03a84050bfe2cba407c237113630945f3880f28b257dc5da489fac56203a44dc80f113658ac4eb489b901e22ec60f908d1032470444d8bb507aa308c9638b2e913708dc45d8c1f17ce47341c88b7c901f226c45d8c272af62b4411b889b184e203c5da8be7103247048e6945b16f9226e11b8c2509ee309c4078bb517ce2b4440e8801243221c460f86a9020a2df4afa89d7063e2992438c7d32786304a407c23717ce21c461284f7101e2b42438c23717ce46ec4eb956b101f208c3f8838b165d1c5617f84cc8d3f137445146999eae439c77b463f807e010c11c44ad8d3e1a6416243bb8c861c521b7c237143628b41a48a1c819308dc256849910e1031e0638a4101920f541dd40c9846e28ec51880c7148214ec51f84f719de22f4064836f145e23fc3518a1923360e1ca0b436f846e031c5208a3f147628c4afb8525093e28e48cc8a32819308dc0638a41146258ac56640c7947608dc518927b06de03244b5956b1032470406388bd046e28c42018a1886df46ec064c237147e13dc36c836f12d60ca441d956b232603221b7d0bd2121032611b8a3111ca466c51c86a30a6a04643e98cae818f28ec06391bb12d5031e11b8a31018e098c50c40c7846e28c4ab588230fe2560c45d8a3909da2b44411878f0fe2206c85788192382460440780c7093e28ca063c0c30c7213b43a286dd0dbe1b5c294889b113e131c85186a3146e12f425c836f0192031c31f80f901f655ba407c8bb147213b43a286dd0dbe1b5c294889b093e28cc26386a3154e12f425c836f01ce)))) (q (q (ReplayFast.packedGroup 6 0xadc14f913f1afa35c400286910f61055e245803b090a11ac2da8c9d122235a432f8a1113e6078c070883903ee3acc7148e9f21f609cc75c82151d6a422475e82dd298a055c19449119d7e35a41148ee0921f0e840ec8452921b09349fe4901982a035c0718eda84170cac1054781854e0cfa11bc2370f0103fe11b80fe847b08dc11e4017846e005a046c2370119116e11b845a91fb08dc8914103846e040a112c2370449100611b8400907708dc41d48fb846e25923aec2370eb90a3611b828c8dcb08dc372486d846e21b2476c2371241130e11b84c291cb08dca8d489b846e4252449c237252d1b0e11b86c2911708dc95f4651846e19423f2c23714b51ed611b891a8f2b08dc5bc477b846e29523b5c23717e51da611b8bfa8ecf08dc5b84765846e2fe23b0c23717ed1d6e11b89148eb308dc5924755846e295a3a2c237174d1c6e11b8bfe8def08dc5d446e1846e301236fc23718211b7611b8c0c8d6308dc5fe46ad846e2972355c23714b11a9e11b8a5e8d2b08dc5304641846e2732309c237139d180e11b8bae8bff08dc52145d5846e2d7a2e2c2371749159e11b89b88a9708dc5d54523846e23f2266c2370ec912f611b8768894f08dc3b54443846e2caa202c237161d100e11b8b2287f708dc59343d7846e2ca2194c23706510f2611b8c0e873f08dc6054397846e301a1c6c23717610dce11b8bac86b308dc5b942459bd607bc122424986e60e341f583370a72059405f811311e228d49a8818f049208dc19b885700ea20ec194801729960d62124c5d304910d6611b833710ae01d411c825d02261d1c160833905260d6444987610e3608041df883b14c22a3426680c6871b0594027811907f90dce1b9942902c90dce19b8373071a0fac1f7853902ca0d4c05f84630a3610e41cb8683130a0d9a1cbc4210ba6106c34b8886871b23ec16a821510ad0dce19b80bf04710d6e149833e86a31b9c145831d026242aa13dc5070b8909ce0bc85072c4a13947e7400d895600343ca41738a6a05ca132c2370ed21d9c33a826509b645aa132c2370ce219e411a876706b62e620c8c42d0075059e157814d8aaa067c2b386d503fd04f629a91990da2252c46983fa81f31a1c3a1868a81df145c28f94ea81133e442098f8880eb0e54145834080b74a9401d404784c6175201dc05b0946022409e83c901f203bc01d814d177a24c429d8725003e230c0238109126e2e0c0978187091e166c03a414d846e03bc044814d0a7603e45dd8381027a13e401d86e51856149484682651032007c45e91c11186011c373954f063a222caa385ff166905361ea80ee827b02241e480ef094604f44ee83d5004904f6b1580ee81f300ec07791a5270e011c1eb88c900ba03e442390d281f3184c04440ef807603e4a2f814d00b604f40448167103247040c8945b027a022407788bd08062c0a0c8c03b237a03e20b3d08d2ad62762077c0f901de02220a6c14d01f104f607c8089027a03be1e4827301dd04f602d84a3187103e609e88bb0112016c09e80f904ba059c5db8b110a4a13b41c392ad046e022409e816716220e1c02d8bb709da2efc01d898d199e48d48808b61287e26ea0b3c2370112016c09e80f904ba0e040b38c2f1672149427692ad211a208c8dd87f113be44044c6416781120e0402d813d01f209741a48cd4827b08dc01d808907921d9c61d86f7177903ee11b839681f346ec044805b01f222ec01d80fb262604f44dd871516c20c747a48309148904f602d8525262600ec09e8265170a1b9c18e954f0f9a222c2478074827b022402d8381262647f207dc089176e24a44938c2f0d62276201dc03b01f302241318269143d00ee07c80fb239a00ea07dc08901f604f401d814d01f6265a0a6c523011104f602d84f90e2a2c0a07dc03b01f2022407d813d0a4609cc012413d81f600ec044852300b603e445d89d9211a20648e091cd06e503ee01d80f90112473402d8273032223b201dc0f90112016c09e81670e4a053401d8eff01f60f54476403b80b6063c07c88bb07aa276401d802481f703e418e86c721fe14ec469954f07aa22ec02d808907021c9424784a300ea30ac2cd908d1032470407d8754829b04f407c83d50299059e588818f137604f4044805b03222d840b384a31775059e48087b501f1053602d84a3166904f6044805b027a05341c08cd50946126461c848f11ca30720a6c13d0112016c5df90e1162104f602d818f027a26ec5df956b10461fc40c78b11137602248808a44827b022402d818f01f21c941c0834913be13e445d8c2f211a206440e91c12432429c8ed8a6c81f3022402d83c901f202241e4805b091e01d41a9814c81f3128c61b4089846e02245f880f917d21b9411b890f01f22fa40448bf100b608dc89d8351213503e611b808917e203e45f786c7046e03e45f7805b01122fc409e8ba3241a1d6caa9413d846e03e45f7805b211a20648e084ed0a4a09945b7823701122fc448787b524fe2fb207cc23700b6423440e92190a4a02245f880f92c56272c8a58b6f28b2059a07cc23700b6423440e921910022064253808917e214ec48780f713fe27c44e580f917ca02dc1cf813d174651641488b6f0052413c3bd87592c82015435584a3091e101209ec23700b6149409e4167974604f649c8b2081f308dc4964089846e) (ReplayFast.packedGroup 6 0x77c1b74057827e045c08c836d2322015a0a2c13f01fe0a9c10d8179057a045c08c807f15460f6419b953d035a130c9518145098e202401d85c700aa278c1d09062835b04fc07f82a7057a05bc088811900fe0ac41ec81ad0a1a278c41d828f11462024375818509d106b609f8119022e0cdca9e80ff054e0af41ec81ad0d42551440441ad89b2138c215417993a205ea07fc13f022e05bc088810900fe0ac400f83d9045e02a44b1806900d6019c554833911920b042c480ff0d2e14c441d89e281ff08bc1588aa906720b042c484f50be60f64321880d0b8e1d7c2d9859b125619c455080fe81230ee4550407f812208d4117819300fe007c7ec813f054e23848d782b1296a547425e82ca80ff278c506813f0232024411a822f066e083c0a291af00fd0516ab8823c812304fc08b82b107b202a42d0407f864a20ea03bc07f012219ec0b88169045205e441680bf0c36015c03b8427083e05120bcc0910cf6087405f893504d209ca0aac7410979041e00e839302a649e2048c07f012200fc08381552baa023c28384a7261a0ee2083c09100fe041c0c7808e828b00fc7ce8145097a1d0c0ff83650dc6129a083c091007e01fc0b881691f3a041c56c842910ea138c26e8409050e229c2f88741095a054c0b38281058d041e048803f00fe05a422c8243038610745028743020e051635c88a6820f1be41dc4091820e02440d68571086246ac42c4091820e08a44168145020e1e8c0bc91ab012106b608381458a020ffc02a4107910a015203fc2290e3a01fc07286cc80ff08a438e881100fe041c06e85c2820f19ec01f8145295501fe08381e700fe00ea083c1e7127e3e74446861d0ae608a438e8107082202fc0d687ab102a4efc47486710c35079e01f82290e3a11640e180dd0b861fcca5541c18cea193a0cdc577088a44b486340779f3a01dc0e094030e1a066c0f3869d03d61e220f3c1f103ca214a0cdc5630aca079c2e04145a8ca142401f8581033613348bc855d0e8205142d3419ba8ca142419182af024202e2083c88d03d2187203fc93f0826187202cc519118501562168347007500b61108055005a397a02ac1b10426088473282231d2617940cf80591aba1c4c32c8055050621149b795dd1c6e3a34049818300be52ac0c28029020e12ec15d40558442084c73282231d2617944f583311cee0aa474b87370aea426441c90fb108a183c71b402d8442084c73282231d2617944f5819f0e2619643038e770662094c0168e970f720af441495dd0126031471b8069036201fa016c7c7033617944f582531d2e0af472080eb033a0a24164854927c24fb40e38d5d1c6e0154016809d0ee1181e11089eb042639941118e9305523a5c39b85750cbe3a34197834f0fc61df4303465fa2be0b9c38985ad27da196474a93f71c6d016611089eb042639941118e9300b21efc141877d066239dc1548e970e6e15d4303d0990293196438940598442084c73282231d2617944f588451c6e016473b833126de181a02cc059044227ac1118e93054e0a7473e81df02923a340c1813e85071eec3f087b90f8e27ac1a787371d2e0aa415a82bd1cee39f472080eb0505183e4f5832f0c0f3a340c18e4e85070b3414142778a76483447f84a6828b14ec13b8145003d0de629d88d306f2211a2d8d199007515a607d90908acf14ecb31818f0dea007cadf92a689eb08e4a5b822e896f0d2485644b184461182239c0bf0469101e258888687eb3b1c162439b863a51aa1b8c40700750cce07b816485e7429401d427392461d84251876484a715d439b95330c0d078e4bb84f512f9078629c80bf047208d405481e10ba611cc0b28a350ad2060c28d881f106d078605f8353032605944818239057a060c11a80a901a201ac00783d90caa17e432b858d0a9a0fd4159881f098e0ff20cbc337058613320abc2e10dfe0ca2002c22304260014245848502ae065c4f98dcf000e36640c18e130736094c22941578446084c11085b5091600ec216848503c2357c6ab8d510eee284414e82b5056620e46aa8d611a961f0c0ab41e18446084c33081e103c615b40c18d911b160a7451e84b683c719840f0856d142220e487d87c303c618843e4809904a64ff20f1c1e31b8e372c14e82b5056637146e88d81065a503a0f1c4b721120cc46f9829d1bd1078602885931bf2373c003829d0566179c6f690ef1b09065e2da82230e2608842348005091600ec21681e1032e36f40348abb27da03442d8812f01561acc29c8916832f078417d85b5091600ec1098221000a05e424286610b3215b45088839107a43ec41985bf06160c3c37881e3032e1ddc54487992bbe060c154833283c736bc6e893ed0552362c097818305e5065e1109089032e353c6b08d5b27da0aa40c18185072a355485983310acd065eaef8331032e0aa46c781831bd1065e70b81831b390016245848508d619842cc80050442084c11181970c1e35246b68d7b013215b450890c1107a0cc44198d710b7e0a741548d730de235f20cbc48b090a11ac0708e2b1c72196c50889f3107207dc3e18e31053a0ad41598e2f1c7a38940abc331281d0016245848508d619842cc81570ae600143ea81ef267900160cb8d7b13e607b40028d72832f08a410b8d491ada00d41b8913e800b065c2cc8a110bc620f487188211aca)) (q (ReplayFast.packedGroup 6 0xc14437818d06f60f8c8fe834904ba0b3a1f1c26b091e2f3a1ebc26b060a0e6445e812f09f210d42cd886f031a0dec1eb821d07ba117a1ebc30504d62f548ef91fc879309ac634821d07ba123c630843508bd059e0c98083060a09ac1d8855302ce009427c853d103a48641e480f7022e042498588bd025e061c2cd894f0736258456a895e8793154c46185170792061c27284768793230c28c813f010612f418280cf051a3e1c8d79260851b06141468797029a0e6c50480fa82cf154c041909107c604440b38125051a1e5a1cbc30516820e2c629437385fe047c03c826915710c4e01d946708550b8617086e90dd643fc1ba808e860b12ec0c980bf02ca1f4c0c780f7072e0094135908d109a087440c881d0d460f748e09219119e1b7c56a83c901ee0c141b98313117a1b9c18e83d7097a4b9438b84d123920ed2189c30524ae0dca182c26b095a0c141e4886d119a1b7ca85881b0fa60e5c05f8312860b473418244ad860a47342534305860a129c18288bd11760e5c45f802509e60f5c5c486ac860b22f418284bb119a22ec13586df072e13b425644bb8eca1264135430590da0f2445e88cd0dbe09ac27b93332a160dec40e909110020094182919b217e127c351839707d6252a256d23507ad12961b8847683c30cdc0f0449387c2159a076c66901d90a5e14b8612848b01cc122445d83de21fa1d9c3b302b500260049298843b13b410e424b8a72092a165c515059502de05b955e87371b9c1cd4411882214321fbc41107ed0ff620883fc87f310441fc44318822177201dc431007510a6214803a885710ac01d43f187e200ea1f5c3eb00750fbe1f7803a8843108401d441d883a00ea20dc41b007510be2e9803a885b172401d43ed87da00ea213c5cf007510962e5803a883f107c01d4423884e00ea20cc5d10075105e212803a882b108c01d440b8a0200ea204c40b00750f16204803a876b141c01d436580be1d221a8c3e10fd10d1eab584f9023e0bfc3cf432380f209a40a04311951e44045ac423384660c1e36281ef212d0a5628f80ad068504ae095829485e31374a68406d80da072a085c10b1ab6035c6bb410b81b6038471a408f8d6e187c8c3408181020444040853b011e054c461408f810214ec4f88a1701090206047853b083a108c1838179008a46648938a9f0d9e461c28e808102160ca437f88a6821701140bc8307084610748cc912701021b3c8c3855522e25754a5585ee81031b3c16091870a3a15448b18f8305d21edc28f855505e20204085430783864664b1a4305917a009417f830707910b366c680e11c8d0b2e28d800d08b90aee20984191b990abe216803b055e104c20c8dda855f10b401d8ddd082a40aa053c037088e029a14bc9fb0692270a147cdef201e037c73c42858a1200ea141c19f0b0e171c140c643101a1322139ca0b052d09967f58ecd202e173480d4259894a239c67289491b55091e2ce8f948487428c01d41c983920b74182423d878a064210ec52522b1082616184bc83ff259c4f841eb801a0a3ca5d831083cf1c7436681f50c3906d6217803a835b20c42e04179a1fa4664107416f8ffe24cc20b89ae82af09bc47e41458e5612f209bc11913e103b62b689e6805b00b402a87a30116012c0518137033e03b487e820f26ba1404010914c81db022c7ce80070cb2110410680ed01ca1ebc3c888250c5903b634e874d0f7a03b43104137805a022c03b8687017e022c03b82310bf21e8c9d6800708e204dc3ff8e4d050a26141dc413781ca1ebc3c8887f0f11022e04580e501c21aea045c69d01c61dda016c6790cfe001c0ab8411028a001c06d80e1005a238c4d3875313ee1db44f980bf030612641128945070e289a016c0e1005a23cc110808a805b038409b802d12b227ac0178951042a1e8422a84d2826f21fc4f9813709320964513415780761044142849f091602fc29c87cf14f505163a687bd123e2dac4f9882f089211543bb82150c4104de06d80e1026e051454481830cb505162b68221042a022c0da88b4826f2534110889681ff1b346c58a3d1b2e36746cc85e50cd2094a048c4530c8a1d5202bc13f00ae010408894ab130501fe40683b880af015c0bd851505622a8c1ec813f02220acc08b8239045e2aa40548963116e01d40358329218a055c387888680af278c17d805701fe08e202bc13705f605e4158813f07b202444b1820702222a8c03a883b00fe0ce40d68a3502de0af40d992a3101a1d8c8f280570b8e2a2449583a1044904de17d81ad056201fc0c2809103ce04dc7948aa901be1dcc7288e531c860e84104413781220ac409f82fb035a079c0f88913036628d4088801f046a18040a2821d270a124c1b78969143628b409b90ac835b28d4158813f003e01a455d8963035902466c682fb027e045c0b7807f0562007c1ec809103d63c840ef817901520ce47a382cd018e52ec1a883b91eb105e609f822f054e05e20f5c13f00d2071c4b182e702f1024609f82fb0562007c1ec809100d22aec4b183b5035b08d40a294b4812304fc1588913054e3d1c15e8f5705f6363408b8109003e0f641b68f21035a0b340ef80c70122124c54c8265154217fa048c71d0152086c9d685311ea63d542cd88ed0e6e024455241e7856236343668d89121e091c11d8d9b275a362a0d6c71d1e42) (q (ReplayFast.packedGroup 6 0x3d8c2d481c704823d8416e8f5b074207cc229402b80560a6cad4402b8342048c0318057007e0294014802b010d048e7538f47023b03646c7411b90fa1fc49234105885e0092002c167072e048c0b384f9000a041408e8079018e01ec1da811b07aa10bc5288ad1104605dc8b587f10d46286c4268263070e04d208ec12302ce13e408d811d000a0f8c01283d514a22b4440e921910324704390830b148e059407b813b14360e1c853411d82ce001445d84a3004a0f5409c88230f1e047209cc12309f2558208ec1230236126400282f109f209a418481050fe21dfc1d491db02720dec08e80f7059e02c44f882270a722d8c373831d22550f2618b838d06e2010401f822709d10e3618b83712956021c23b851b10cd0d4e28b89f0820b00140918353020a059c1ea84f9071a48d4202435387c60092199c33710ad0016002811b82ce0f8c012848f0e8a0d4c1f340818852020401d400582ce046c0028be307e22f5c5b2833307910fc600287d316c900162518123061a236408d8b1f000a2c5c1a3c49f0b610016091830d11b20414580812f004a2c7c24e853b11b6237c46e86d909f204cc8468819103a208c469954f238220043f8878f233651d435186a505a61c7c8dc875106f6453c50d818d00f209a4167859b268252ac0588b15022600146ef411b8236059c1a38123061a55ac40e88011032470427c849f10e20f6c215919a868f059c1f1802516ca0d4c2478bd0826f14d409b411b8c061b6409184ff0e420f8c012873302ce0ee4294960515a20dec40c881b103a47048d4880124aa18e41f885d5025e553c0c6811b11161cec4b586f28237127c29a81190a46102c08d83470b361714242874487e3048c27f8ad1103a200429490bf093e2e0437b86a307e110ae3518b1707e3102c584434787d650ca08dd347023621a48c283f100a5048e091816686371a043894123868e10ac091831b07c110ae2158105093212b21e4c0bf079112b61358b6289270d4c012446d841e450c8934435804a10bc1b9442b84d60f9e24c85c4868f059c1a38025061626f41a9848f137d0f8e2518166868f196499a816682ef22ec5244175866e0092082c10502ea14140ba816702ee2f64846909110460dec3f8963314a105deb158174820b05d4088816502ea059c1858347179205dc08286a90a0a2c5a1a3d1bb02e90c2e24c816682eb059c0ba834707c60c2c4e343e382ea0d1c0b388bb13821bb484643d783660fb42ca434782ea059cab58347104601e43f888f5143505d60ba89c902ce13e449b850f0a7a0e443e28bd911762f8a0bac167072e0f540b38175138e0e14a96963312d905d61ea8167093e16c41c8816709f205d45eb43c9909a087435183dd119d0e5e2518024861705dc4ca41678a96292c134830b02ce22541cb8b671dfe444a1cbca4b0a960e5c4e1830904d2059c44a807908b60e662a183a9099649621cbc90702450dce1b884288643125421741678616152c525845b06422d9c2b489c306e622ec0b3432186160e5c4e183210a16124a1cbc45b06160f542a58a4b04d201e41848013063a1c4c6ea430b8a96292c1348bdd06160f244e184ff072e292c2a58bdd06160e621e4d62b17be2e34525854b04d2446443e839b8fe2492a1cccbdf28f62c621cbc45b060b14ec36c85df07521a8c3f391c123721c7c16991e9093a129a135c11102c908ae250802482cf13cc5e94025845622f413581672c56009427c830507221c5437291de8457059ca2c822a85fb0ed41b8803a85e3127c1da422b8ca204bc13581672c56009427c853b060a1b94115816513e20ec4058853d10461fc43c782cf124629d2167c0790612039c1d480c321a908ae0b3962b004a0c1407b839901ee059c38986510a7608ac00c82cf094e342c7ac883702d208bc15383b2859f007400c81670a76234c37287130ca258ac012830504d61b9c18e82cf150658842478725211a29f440c881d019e103c8e092192a8e429c31c91c905e20ed444342cf80f20c242e08cfd028220dc4d6422b81ee553c0b3853b11a61b9438986512c56009418280870456259c3cb82cf0d8e0c74839816704d62a0cb10848f211a087453e881907ba4704467954714ea125431c837119e10b3e0b3962b004a0c1425389c52c5e2a3a115c12f034205ac1cd88af0aba3cfa0b3c2cf02ca0bf41678167031e0094135956b103a200490c8397117a0f241eb8b1b072a01d414591cd142a08ac1628b590b7a28a21ebc721060a0d241c08ef914510f261cb88bd04d60c14ab588230fe2098c1c583872c0a0ea436b82fb0c92248c5e3439784d60c14188c6ed2ad50bf64918c52859f059c0c78025060a03dc1678b5b228e2a42167c11702120bf41358167031e009427c80f7060a046416783b10a7a207490c930b117a05a41cb83c910de166c1888c5909020d5a1cbc26b060a0ec429e88230fe212f41a484b7072e0e2c1f38b4d089a08721e4c30507332c6c8a38a4c85fb04640b3816901ee09ac0c7802509f20c140cf81a3129e25840898601062212dc48542cf8232042408b816702da05a407b818f004a12f4135830507920e64ab588bd103220148e083d7059e030c0c182fd07c60c4462c846d16990c46182826b073222f48e6956b10461fc456a831085fb0c141a4838105f90b3e097826b09f2) (ReplayFast.packedGroup 6 0x230a0acc4090075051e2bc873727f206fa09dc72b077104c6346802481db00ac02b80bf01d9049e47b8a7881db0894075c26329ea126451040af892a1dea053c495093e02fc53940a58bca03b2015c02b01ca00ac09880a7056602940578005053a2744a8840af814a029c0158131053a2a62053c02b01d6029c0ed81f11e49029e01580eb1e42077c7a4402b824e00ac05280af0462161c053802502724494335813b0e063d62093c127015e03ac7978f5303b23db209dc02b0276029c05280af0462161c01281390b46176420b91250dde049c075866b0e3a3c8479b8f491eae3d3c4ba85e50aea1cdc35a860d1dee20e415387c315324df47a34127814a02bc11880a7004a00ac093870d038204e663b8f550cd63e4a093c0a5015e08c405380250056049c3278482824f02bc0158711027200ac05280af046204ec6668126815f029c012826d015e3e740af813b007e00ac2c080a719823d240a384231eb21c345a785d6828f029c11540af8056160409d80a7014a08bc02180af1982051c21883170bb218c428580610b4d051e0528f371c8e02640758f21198200ac117804307b21604211841f082e3d3c4c1844700be021c0ac874b1eaa4db42d185ed0dde190c2b5880d13121a3c274892f028e3bda0acc037014a3cdc04c90de82773634057c0af014f02940758659014e362c0ac86cd1b1a36240b381d91f3a36446cc82b5053a36740d38d8e814f029401580a70cf608d431f813b179a0584043413b8056029433d82310b0e18fc1e98675027610bc38586fd0b8e506c4338630827747bc1dc40a781d61e94015813b1f3a19bc19b937b014a3d647a28e571f2e029c7c4413b8cb202941b58f451f2a04ec15a829d1f32069c7b2416180c2061a052c0eb014a0564106816102cf35340718d8c82c302940758159041a058479080df1c8505860ed80a501d6056410682cc82b32574098c13103aa076c786413181d6591479040a581d600ac0bb815f014a108c0ac81311e49056601580a5084605dc0b0813182b20c5a052c1770056029409881610e1a059c78681d10862105c7a7803d0afe27a43d487fd07ca25d422393051c8d07460158f0d0cb219ec33a8f531eaa178c0e8844103bb4dec4ba41d180560ab4151803d1dee3d3c0a881cb862e105a0b3c02b026205dc05281610e1a07440b380250cf619d411c863f1e323c6c2f181cb26f63c542bb84452ba220e4409913908d209a406441cb81ba3a7c02f8631083e284cadf41678cca19ac78d936d1e3105860af92431e1d04c60bb80eb0f4902960bb80eb0f4a00ac0bb815f01d63c943868f21014a19ec9b680250cca3cc2052c02b02ee057c0758f250e1a3c2465e8f21034608e431f8f2f014a19ac01286751e62178c0b083290262169cae289811e55058665e815102963bd42d380392b8a0ab42228f2a82bf03ac0af8f2103ca3c220afc1d903a63c3209dc0eb1d5d0486090815e827310bc38682470049049e02181270296018431941278086161c2d385db0e020c9c433863281d700ac9ef802b0b522aec44e40af84da0092015c16700560a8405796470276072c07540ff807e3062075c02b0542059c0579647024e0ef40158167015e591c09c8122815f07740e88f168057049c0fb80eb01fe086c09182dd245e02bc01540ff81d607dc09380ff0b7216b4b21939d024608349f182b081ff03ac0fb812701fe015c10683bd024503fe07581f702ce049c0f380ff046a0ac49f68abb0aae46f4ad440ff841a0ad407f81f51f163e3c7b081a71e8103ae093816703ee03ac15a81f303d20acc459816103ba3c8c7978669034e05dc78f41a78662179412941619f163cb47b08057041a3d0411d833102c220a2075c2b503e607a47ce82b31166086c07581dd1c9e3d047b0809904760cc40d340eb9e463c7c34880eb06620a243e187db04d20d2a0fbc29d024d07ce79981dd1f1d07a63a981dd0c39059e0938f5102ce3cfc79081d71e1a0ad47ab81771e6e07a47ce8e4705660a7404c8ef71e8e2a640758033281e1f2c3c387790166040422084b303861a620f4c1d71e1a05dc79b82b51eae15bc38e8f530bca1cdc14e8f4715321a44129834f0b7648420b3c1270272059c16e812302ee0a8403193cb026a072e982805682ef083402b416782721c7409393e127e24fb415082b11eaa3e7410682b51ea616e454c8f570bc6094a09cc12705b20a749f082a0824f059c09c8f511e9207dc0938d8c827304e4aca416782ce3cec7b581dd1e49059e7a882a51e91049eaca8127027304e47ce8056824f56540218063010e18c41428cc127c2049c7724139ab2a059c0f983c30086077479280631986021c31882850272059c0f981dd1e4a4f8c1e141679ed607c40ec8d971e5a04ee03181cb0b5a04d209cc5af024e4f82057c1a11f3a0ac40318043068a147c057802928e2021a09ac3cf027100ae9f6802b000a04d42e183311d4504d60158005153204d406c8a3c826b00149ff81352a7e187209ac1e927fe4fc4002813502760cc42e688e882773c2c7a18f9d0cc604e63438024826b04d406a8e44826b001419880d50ee5048e1af811d867e0012015c02b1e723d1c002835f02463a9c09a93e3023904d611f88510b5a16a47b18f6115ae198c87d87c101f609c416e8f5a82472144034939d1576))))) (q (q (q (ReplayFast.packedGroup 6 0xa7c15582a70206258c0a9806909aa137c69382f70e2e0232081c22f022654f433e94ab02bd030608c90910ac206240b4818d02e6030419f8005062a03241a494ab0206044ca9e867d02bd040e159820f044624240b18e990205058e826832f1ff903060b9818d031215840b1811902d2258c4c3821315a601a4789865903360304a3389790d05030674c80c11c3e358c6d68035055a178c4bc8e20833715342ab93192b523a6419580c11b82387c6b18dad1c3637bc1688035055a0e8c4f440c181c23a4472c8e6103aa03020b9c18d0312058c848816d02d205cc19f8987115a03240c2839d0115061673980e11bc505ce0028173062a52ac456832d051d05ce00280a9130e20dc456828f065a1faa0b1c0210319057e0a8819082b30f14a4641538152274c41b4151892a1fea0a5c6ff058104e620380288243085411082d4821f282414040ff8b360bca06ec713004a1244250824301fe03d424d810f01b603746f0865d1bbe4c1409082551b85043e01284910942090c07f80f509363b6431e812081ff09bc133875881bb03d401284a10486126c06e810f01fe1c4c7aa813520624c1409c902d1f3a3ebc6dd81d703da3f4462182648273009424d84a30922116461f40ff8e26009425084910936037409c8f552072052c6838417205a107c211820d1f5e36ec9ef80ff1fa2095c0e9902720360b7c0a9870d0651052e6838ff3046234047e8824d01fd04e620b8229205a3e747d7857f2c21043e06e80f5004a128424d84910cba1984087930504861c4c09c8ff104aa048209cd30504864f7c7e28121817e2cea087c243004a1c4c09c813501fe4f7c24b40ff967605a40b240f5804a128424884a301ea037406b80ff0cba198408787131cdd043e12187131cda32342c0896f09522d2207fc0d701ba1c4c73840f581ea38ec07187131db103d601286650cba198407a8ef31dde0c6c76b40f5804a198433284a101fe03d424d87131daa32842c0896f1d8238b420b8ed3006e043c75b821b1d96179c04c824f2a5d043e2bf960e81ff1c4c49e40f581ea1c4c3fb40f592ae1c4c6b740ed878a00ea05cc57b0d0a0092031c221005e1a0433c80b914e6018c78d8f8d199607b40eb81ef1ede3cc407f8d9a817300bc33c86810442085411480b5091e03d408780ed114a29bc23a847b0a2e02e2076c0b504520854110802f0d0219e407a80ed02423c6c7c68ccb01fe075c798410f816a08a410a8221005e1a0433c80f5091e135c27284e309ba0dc47e78b3b14de56fc07681b71e6103d6247819101ea00ec27284e309ba10241b88fcf167629bc06882451bd6185c6c440f587ba0ed4205835705d6087407b805905a60ee2031c02f0d0202ec05a893b14e6018c0a8807913ca0a140ac85b680c729cc49d802f0cf21a041108215017602d40908063198e03d41b8814b00be11ea07acb3f187e56fc235848680c706f403193e125ba0b6408780f482a31a0411082151b1631cc6cb8d870b9a07b40eb8d671b2236240d08069029620aa076c02f091e1a0432c8221042a08a409080ed19763c647858f1701fe178c2cc8a111e1211f441c40ed844200bc3408121045203b47c58cc903ae03fc79741218632018c09040ed8cb215e42f18609107a20cc8718839102643ec0178681042a0bec0de80ed1e822b5c4108ead2c163bea076c48f0b3216fc32386ef11b20ee4064875b0a76061c05cc6f51799019e05c80bb016a02fc015802f01da06fc660806714e6123c537814b003605442cd889c82a306fc0af414b86e202ec05f814a80cf03b4660802b017e06fc05c80bb005e12642428a7b06e2019c0a5c79702c605cc189808702a2052c46184e90a761bfc1dc4163850a0ed447d4067805612642428a7b124602fc0df80ed017602d40178067003619d40678478817302fc015802f0336061400d801d01da3d2405c892302c619ec0ee40b9817e089405d80b514e6128c247802514de10bc33a8a7708f255a405c828506a106160cd80bf005603b411281211e92058c53984a3004a10bc53b83012ad255040634163913a00ac1128a0d01da3d240178499124610bc33d8a8b12ea0614186842102c625da0dfc8a91155066e05d80bf033604840c881bf034a15540cf8ac7224d06fe3cb8191017e05cc175820f0f6d048605d808707c2044414281210f2d066e07680bf017602d400e806780ce057e02f863480cf102400d8f51113a06446c6895b00ce254c79086b31ea61174786402f805e03b47ac4089892a127c3b0402f838200940178601066e19f4339822304520cd446a8f911f2e3c7409f827f01c2367c020960b01123dc40f6938e805f00bc72b813f04fe03846cf804100be0c94043402f9f2a07041b58221017e085478e8f450bca06fc6cf802f0336051c7c4815f1f3106fe0e08025037e3ac45e6805f212204443f98059091a0a320dfcf95042a3d142f282211e3a15e405f81c1004a07447cb868315ae4dec3df8f890efa36940df41d18cee4f347c883ad1e6907060e084831f2a199c11b8f908383128424d84a30922064c61f83710c02088c10b822911aa3c747a2813f06da09fc070803507a211d46cf8785279a08dcb0590e30632440c7c841bf8af211141164089819602220bbc23108b208ba0b3c32f0009058620488670075057e17590b7097e) (ReplayFast.packedGroup 6 0x4e12054cdd5012337e4335802500d719d46ff40559dce03646ff404d9ae6371c56b8dfa8013000400280110346002427384e509c2136c08b8054805b0044004812d12c5008e33c847480030044004812d12c60cac000800909ca00449a88476802302bc08b8011000200249c187d1033e0f644c9871280230004004812d03361cfc9c1896680030024096812f09ce13940548023016e00b402689930226066c339867d038e16cc404800106b60012000c0a9016e00b402681131326008c24e867d0022062c0b6800909c217c4000812d09ca136c848832b00d61cc408c81170bd6021c048404d8022062c01680b7004602a4000800909ce139427084db033e01343088295000a0a9c035867f09ce136c15e82b3113e052a035c06b06290046011802d016e02a40008009025a139c27284db212205fc068817b003e14d4008808715120c4c1fc80bd022619f404840bd854e0af4159814b00d502de05480af82d21cfc0d281228047002409680af02d21cfc011818a815f02a4117804d001204b4848805702fe021c4bf40a9801204b44d48020812305440da4055840a221a016c0010ac10086004812d0002068c39f818b02da424408b81ff010e0814085817301910006004812d025e03c42708001034a02f40bf896704960a6405b4001804200040048021033602f40bf85390e7e00b405b8055012202a41968205000902a62888e8e81233b7c80780d51cf101560048021033602f40bf85390e7e00b405b821700a900b60cd84e10fa2013c0208195000200b4035c0c1023900b641b821713320d02010c00909ce139427084db0042062c0b4802d02d60244027888704960ccc0354091a2e600840c5802d02d605a400487d1009a08e419b8208805b00840c58169005a01ae1048021031605a402ac5390012139c27284e109b6118442b804f04960d044438837033e044a016c5390012139c27284e109b619fc199846104960d040278837110e067c4c94021801205fc05e81a3024500260c6800900824244a554009804204640c4816d02d2063484881170212051401686790cfe1a0402a81a30012258c2cd806900d602a407982ab05160a7c5118201018e02bc01d825d0121052e3408719077102be14580c70526097426a8ced02a61d8c1eb8091815e02440f18968812301ec27e80911c2902be1c2838f08a502a60c6818902d205b408c8021028a00b402a8963001202a41a0813b0a3a02ac8b287050e1e0b02055c6f9029502a60a2802d031a06240b4816d0232008402a811712c601ac03480090152068c340867f000a20dcad4935109aa137c2a788f1007601bc98c816f047a0cb41d78db319a10156340867f022e264c0db819f054e0af40028055041e164c1998a0f08c610e41fe81ff00d600ec1da83b880ab064411e8055065e0cb415d8ff6805b06340c48145004204640b6816902d600b40578993046a06dc15382b3057a19ec24e808b02aa45b41dc8967015643245bb4155800a1274177892b018e0dbc19b8389041e08f2057c02d022e0634084818902d6166c0a2802102da05a4054896300d202bc338867b066a0cdc2f994b3096a0f1a057c239283e20dc9a8800d08ca022c83b815501ca320a016c117031a04240c4816b0b360514010811902d2055c2fd934112c604ec396806900d607840de823905660af40d98283041e189449583b5005a0abc11e839d015d06f6338867b10be25520abc2350cf6022c199953d055e08f40aac39d01910516010818902da05a40c681570e2605140aa8234828b1474054814482af1c4c0128109022e00840c4816d02d206340b5859b037a074411780a92966055c83b8209078d07460458025054e507c10d800502ae26846e180e11cc506f611c82bd230e12f20dbc7811325068621782fc828b051441b418581c207ea0afc15f106e0c520afc005106e03060d08c3c8043045c0c6818902d205b406081b7030a06f40af87cf0042261c3298e9b01c238820afc185031a06240b4819b02da03040af8005036e096c0108987040e066c230846310ae298ca0f8075053e09242a68585077602340e0ce8101c237fa0dec185031a06240b4816d023203040af8005036e081c0cd80f70c7206f410984610f9e0f74010898703821a0c2c2824883832d1c10e827c837b08e41538857068106160c6818902d2066c06081b70152085c19b8025037a070431c95af0942128c0c2863b083e284a0e0c26f1086224a0dec0c1066e00940c6818902d206dc10b819b000206f47398e8f073a23f20dec337042e02a442180210ca6261c81c80df1c4106de060818d031205a40b6815f000a070419f415f8656057c3f581b703820c520afc32b02be06f48038331208a0706153822f02260cdc38941bd9a7206de054883682bf0cac0db80a901e6057c41b40f3815203cc447829f00d20b8c41b41b7865a0cbc220819b1cce3fec15580f3054e40247d3857d006a06bc3d487870166024c014805f01c2374a0cdc1a50346282c002831503360686197832d1ff5066e0d281a31416001461e831482e70e04002415f9a320cb469c4103804a248c251893a8183040c0c680c1019a033c0c4816d02d24244a5581ff031205a40d0819f02d6282c0898713000a293c0df867d060d040e0c68973018304640c4816d02d2063484885610182)) (q (ReplayFast.packedGroup 6 0xcc473a403d817e00dc02b81650092002201bc16504d60c5c028808700be0bcc030800d082a219c00c841707d64fec01a80050b26067c15982bd054e396c01e885708c6461c21b807f03d6005c41d8037298640f201ec223066e18641618025099a163432640378caa23ac09a4035806a01442c980bf1cb655fa01ac03d006e00d405f8361146a507c024c18312fd00f601a803c806f00d401b803d84260d141538360806f0c5c028808700be0bcc0068415082e058401b8035001a113c3298134806f0cdc34385ab12f211ca01ac035017e0cca01ac03500a200dc2c9819f08661464028800d211e02fc1b0817b10ae0a9c10d8181067d00de39584bd004a067c05f83610212215c11180ff0ca6193201ac0510b261f4c1fe403381c2002e02487130007012400182211aae088c6fc82131b8e17940058dfd0ac61cdc04c83f31bea15d432c81a72132379442082a70f0e360c01980b308821812001c00b0092369c05282c1006e371c0018df9093a0cd4114867d1aae37dc01a8069227d000e01b8dc70092029432c8563001637f46d3857d0e6e179484c8147107220f44a3800321f6438caee914906560cbc6f9803d1b6a080412786771bf500f616082e7039215647c14037814a19642b1800b1bfa369c2be8049042e08546fc8d570e6e00d40a381af0a8e178c3d38dfb10aa19dc33c83690d5d002e01b8dc7014e37e402482151aae1124049832b006e371c02482131b4e01346c1803d0f561df43d487870f4e1e4c10a8d57006a029c6fc806b0166002c04a91751ae612cc9d68dfb14220afc6ff80911bed024e01b8dc7009208546ab80a71bf211242b180a71bf200f43d387e1006e371c02482131b4e01346c1834f0e721cd43d5877d0f521e1c3c982151aae00d42bc86a318fa02cc005809b012e45d407e880309e6202c25c95d107ba03540548dfa809b00f43d487870f421f0c01b8dc70092084c6d382151aae00d40d1806b18fe01342c7804f09821c1c85b82ab08823794059809300160274195820705121a3c36a8763076a20341e28886813b00dc6e38049042a355c1098da7006a00f43d48787009a42dc22080b3012a35cc049806b09821eac3be80a7013a37e2026c0f7007a1eac3be87a90ffa1e1c3d387e10f421f0c01b8dc70092084c6d382151aae00d40538df900d61a8c2b18c7d1bea182c4fa83e9016612cc049800b0136025c04a8d7305563794026832b013b4eb41088dfb295228446ff87031bed0136144834f0d261ce4a4c9648807b00dc6e380490426369c10a8d57006a029c6fc8579035d00de0538df900d6179401b8da70af200f402687b90f7e438c3be88211b06130485b84410c1257443338dfb1bfe37dc38194a9016d01360578037014e37e40fc80a10f4e027c061809d121a094402695dd1b6a37cc10f832b05ce006c1558eaa8143029c6fc80371b4e20841558d82813f35cc2b1809f065e028c6f9409f8fc207e40538037022602c46fc85630092097463e95dd013e02841a787350e72524428940af814e37e401b8da703f2158c6f2833122f60014aee833f018a35cc051c1831b2100f60538df91bea111401b8da71bea00f40538df90af2179415684a12c21024638190cc806f029c0248221012237d43058036812302440538df90ac601241108d570b22179402890b71b0643bc06040918552110401b8df500a2029c6fc8563009208846ab85910bca028a01bc0a71bf2158c02482211aae026401b90e90f0643ec15480912bb9029e02480a50cfe37fa052c713009101a602485631b4e08a46ab809903f21e843d490fb0f0e0f442208dff132652d49c28dfb009a42243a58df31b6a01a417381ce80d702bc39980490ac637e40358221042616446ab8dc7013217941f98df500a20aa4051c2bd1bca43bc6c1406b9bf201ac6fb8da70146371c16a866700d637dc2b68733213220f406a90e3216e20846c140a39bf237fc6d38049042a355c01a80a30cb219e46fd84490bc60ab2051c06b1bee199c012406b9bfe1c0c0248dff0d02129a024c0a500d637ec6ea8665004a02f44b880a50092028c3cd964e8147028c6ea80e31aae02fc11240a39baa158c6c88971073a060c6f94049814a01ac6fd8df90bc6375433280250d1236440718d5712e208346e38241009236d42cf80a308aa1ecc41c88170c8e12142458541085e1ccc1dc40a3814a37542b1806b1bf609a40518dfd055237940fe83310edd028e2ba87370eea4262024c20d1b8e161c02480a30ac616a4034818304e6059c6f940a59baa038c4b88d57014a09644958f9d273a04d2052cdd51b22038c6ab89711bee31fc0688df9026a029c0528231017e05c40b493ad08e2494415f40a5841a371c052939d1b6903566fb8df508260642068cdd51bee19b40128d9101c6355c0688da7066e185419a80bb02d2360c16382bf0d36165c7508413019637d2068cdd501c63e746ab40c18552379205ec67b1bfd02de89b8dfe815314fc035409186623792035c0a91baa01ac012866b1bf23e746d380910882116413684a11b7637d2048cdd500d600943358df90b0202446ff40af8e8637fa054cdd501c6355a048d3850e8637540718d5701523e7404840a99baa038c6ab8dfd0ac6369c2be80a90b0219bc982802504da09bc250849b1b764c3c6fa873302ee) (q (ReplayFast.packedGroup 6 0x26c04e840b13de13ac4fc85190a7627ec05f80010136279430991a100e902fe04d853b13f61aa430989b3285621943f88047808e267a04fc09b13f2027c1bd809b0c2602bc055d45710fa1fc4a7e8976813f026c4fc86c306f6027420589ef09d6184c4cf918d04c6027a051c2fb0d86050c233409d8136104404e84eb09b227e430980a313f602a44cf947b05f607fc36140a98136184c1a48c8b133d028e000809b13f2184c0e78ae507020bec050d1bf0609027e18289fa813b02a404dc0970222598c282828513fe14ec0c7813f00b2424404d81250519026e0008150812f04440ae966300be27fc29d818f00b204fc8488505051a598a049c37306e207f403781850392024a04ac0010a52149c3584093abfa15aa03ec0730341013e4a0844d0d7500b600088ee804b473ca854021876a10d2008c317010e10242144001817e00440ba802508c2028408981a3000204342fc80210926263c07f402184d602fc008817508c20fbc1f680250142044c00085f9021a068c24988f103ea146c2c68094800300440ba800101e202fc01280a1022611840fd802d0126124c04b816511e2008413580f7009e146c0b6837b02c203141dc80ab012a01f404d849f14e101f605f8011004a097404e848b00fa127c38d8203028227b204ec011017e05d423081fb0002026e1f683b501da043a04ac317082a229a008c0bf0022025c07a40118942025c179939e8003000400880bf02920252000c011000202fc049816503d2028c01288f10226161408e836d034607d40a781ca802305d4000809b0b02052405f80010022027420b8a9d062d027604f8194802302fc1ec80930a7200048b9845f14d202741b6814f012e065418b8423083e01040088886814702fc00082b314d1009e1848079001500060008149004d025e0c9809902c9009e04b8027017e027e017809914d1025e01380bf1201009e000802d00a10006000809701c2009c05f811302da23c204bc0bf0049000605184930001009e7d080a08003028c0688001072643fc0b7870702ea009a000c0d10146037407980ef03d200b40008025012e05dc2288457013e062407d83b881df047407780ff8002024c135831703e903be07080ee81e716042c280ef817e118206ec5a30126195a068c5390146037405181fd020a01bc01680d1028e057c1c9912121fd034605181fd020a01bc016816f0772025c07080ef0abe0344109821508c20fac9c081f481a3028c0fe806f01a2055a077c1d503550376037810b01fe25e432b8231059617da051c0a30b46024c88b40a381ba065c0d3809983060022016c2c30a6e02640908463113e1b1c21b84390142044c3998441014603cc4f882b7005a05ac046825f069e1f8c3be85411cfe035c77140a38a6e0b0c04c812108c6227c36380b701dd026616180bf012900960518024812f026401240118cb2025a002c0110009000e00180248047008c012420186420092087c10f000906860d0802482b30564012406380c60092081c659020503d632c80f481bb196406e41ff8c92001209dc13b000907f6213802483f70ccc01241f984ee00120fbc32b052d07d6124802481f303e4012407580ea00120f9c32b106d07c6195845a83df0f1c00241ed84c200120f5c219000904ae095800483d3264401241e78eba00120f2c6590dc9078e002836300490786315802483bf009421d800483bb127401241db852200120ecca97000907563b1800483a70094195890483a33bb400241cf8a6600120e4c8730049071e1958fb4838b294c00241bd8fae00920dbc32b1d5506d68e68004835f0f5401241a7919200120cfd1630009065e1b080048317455400241898e9e00120c2d277004905fe505800482e75444002416f941200120b6c32b26a105aea2c800482cf441c002416190de00120afc4330009055e317800482ab0cac32a414b8e5e00120a3c72d000905163958004826b1854012411d8d020092086c6790049042e33b802481ff19bc01240fd8c96009207dc5c7004903ce195821081e31a0c01240e3866a0092070c67d004903561a1800481a30a4c00240c586720012060c33b000902f61458004816f196425340b3865603ea057c395000900b601681830325014e0d880528153046420840a78fca09d435540a591960012051c3370129028600084b0813f081c002409d8a2a146c22f409b8e1a065a04ac09508c1024618e82c7057e02441004099866e1a2204bc80d0b4a175a04ac0010471024e29c80bf0c320f2a03fc725073101be2168024806b1a2c01a406b91760ee2034c5a901d900f62c584ab07fe00f202bd1bd000900de05a8535095601bc01b86eb1102057c00240518cb212f2026cb5107062e5a024c50305a500f62559319044d00de37383b8806b19340124001800218dc006c001041e164c02880cb08162c243608e5b02f200340cf891d026e3e741108797016a04b4204888700660ee405c86892a8500ce2fb85ab0ad500461ca810c800301442c9801104f600d4002800d032622ec1fe816505660af4000818109861c6420d84e8802309ac05f8035000a00dc01e8223042601442c98e5b13e2164c0288e5b001a067c15982bd054e04641fe885711e2092c0bd843703fe10240088181030601c4176803b09b21a842b581c51076002c0c28e2b0066) (ReplayFast.packedGroup 6 0x4513825d14e622ac18e86e72a9e0dac0ff872303e245bc43584852cbe1a8c061804914f500f601e94f502b500f618e803d008e02ec0008011026653d4513871d035a133c0b4869d14f611b4025c3170041011e000800714e608e431b94f5009d00f60008011026601dc0458629062e070ca558021133500ce000835709320c7437381ff0e4600441c08ef9150100a6019802910920042019c011006600a454682692c5d00ce000801109fe0ec429e88192382515c0144031800200441d88cf4805300a443191f110b6470400880312ad644641bd817f22521bbc0194031805221943f88011061a00c41d48263282e2d5a018c02910c647c4377837b02fe00c4019c075007600b40194031809a42348944029805200ec377801102660ca4018403b807a015a018c03b0052004418686ef0266239474081c100e600f41e6803101ae3b9c04c94ab03623edc1bb81d720a500f605e8161015e02640f6403b8dde0ee2018c011018e06ec51290bf145900a6008830d0dde00a401983b9007600bc00080ad00ea004409980310652349a01dc00100ea03541dc802f02d2060c01e84c51a4e02147fe8ee7050e1fe421f905520ae52a412a905920a21cdc5a840338dde04ec019803b02d2076c01a8147029602d43cb87d1008e4c1419e8199041a0b1436a83670b0602e2023c6ef0276051c38f8011061a00fc01e84c5022a03040c6904d00be0e740138eff018d00fe05780a4807b00440998328807704ec0174033802204cc86881d9065100a63778029027600b40a68169005d00b609d8147002204cc0178169006a076c2cd8161005a03041948114805b02d42f7402982de01d4008830d0dde04cc1dc802f02d2076c01a859b00660dc45f0812908f2129421e8029005a00ec110821502164fc41948ffd20a63f6c7738fb7049a478a01dc169002204cc01d8423065204c47ce83a680770dec01f807100aa50340988953032100ce0b786ef077200bc0b481db006a166c03a8032806b05c44694033802204cc2088169016a00b623c8011026600a420784770a36221c58285e9113500460238011005a127c142402d8002011c05081b90002011c0548033006a07740c5802c806b000402395f7068e0ec2019c03b0002011c05480470a5200f400884d9106a57dc4308819238200041db86a306f600247c08033017a0fd40ff40118022025c01a80010022025c02380a1037200040ee8047005a02a2021c53b11a5004600080110a6a141409b94d51612512c9a386c1019601bc20d8001008e12640518889030a15aa01fcde32052036c56540118142011c04b8011245a2c2435180ab007e269440789a2807f00040508047070e00ec43081b8807700041aa8046802300040238097015200ec04b8011005a00f60008047014206e2016c001008e14ec016881d100202841df83b12bee067c0b586a3285622e201dc097006b00b441187f11032470405080ab006a28044d1897b28b647841c58387136e0beca8481fe806b00b440c91c1008e00cc4be846f134900ce1ed8871133900b600080a1077e0dfc0234011812e00442718047005a127c214402d8002011c05081dd07720044271802d09be01140e1858b0126396c0418119026e2c2401a86c1020e00ca016c001007a00ec2c58953026e0fda008c001008e004401e80e3005a012c09b83f700760dc4051402d800204d402380a103ba0ee4008803d2a7a00b409b803b06e208a40ac403d893e0642008c001007e010c00080a103ba0ee401f80b5002200b40e1803d083a020c44384e90302066a049c2290002010e09b953d002100fe05081dd008e005401f80450086010409b83a706520c5c09780930145028602380a123760c5c05f8087008a008405140bf800222ec05091bb062e0ed4023800f00360074096805f031a0dec05f8479079218e436b875710f647c424c88c0817f46ec05180468157000402380a989321902051c001014502860008047237602840d080a38932123c4f040a1893e011a04ec1050321026e0008499093e018a023c09b008e06bc4fd8613013a26cca2d887d0fe2267c7b48976813b000404d89e5013a12144f6409d800204bc04e818d0136011c37389e5112203340678495013f0dc41da81a10042011409c409d8002026c02381af13f627943098891015e267c0fb848513da098c057837b0a5e553c18e809d03061f342cd409d8e7a312435180498c72189c23c40478092027c29a8047013a026c4fc889113f602a4057816100125354a19812b13e2012c4ad80bd03a200da04fc001013627e44f2861313de01244fd91a1008e02bc004809b009227ec4fc861300ea02f40a3811505f6027a024c04702d6026c4fc8613070202aa023c09b13f2184c024945710fa1fc402389b28093000404d89b30c2602844fd838503ba27e404e89e5112207e40a2899f0d46098c24289ed03be499c27d931506e2012403780808143026c4fc86c30c26027ea3d899e813b026c4fc8613013a102c4f7809f13661b0c36d80a1124a27ea050c09b13f2027c36189b309d6184c1c280a0813f027c05f809b13f203444fd809b001227c405d84db031a184c0b380a3237e51da068c001013e002405f89f109b6063404d89e5013a102c4f7852b09b227e430986a92a9e234c4cf895b04c60be48b780bc817f)))) (q (q (ReplayFast.packedGroup 6 0x4cc00388d303ba003400a81690132002415382bd0302227c00b869f05c20bd423b93fb004e008c1868003003a037c06c8e30804706bc545848f14fd00760018e6901a63b3200bc0050a7607740068015057a067c008800700120dec0b480f7035e02341918001000a3fa40d78011018e005c54283911515005e008837d118e21e4a2b40158002001400680070a7627c4106801502f2005c13480ea802f077439985c1203240547f585770bca426441c883f21f61f841a7832f0662404c805818301660b9c76688451f8d00560008011000a06bc007400d800200140d78011001a003e18683091516126453b400d8002001c00281dd046207840b482c70d9e1afc00681d5016a14ec1e981f30fba17f42f086b71fd202140d7891919fa348468e8cb30fea0a8c1348263073a53d42258883145500360f08169058e02d40ee823107a614ec008813311a606bc0068797010e553c0ed883b02aa000c03d806f01f1003600085570a76234c0ee83d303c202d43e882bf046206bc00881330036082c0b580c5031a2f342cd81531076000c0728cfc800f00140d7853b03ba1ccc008922b000e05cc0fc817b01ee1a8c1559291057a071410a802b001a0d3c3ef90e3001e0c347b695391e1d003e00281af150a2134545400d802200ac00281af0d7a1c7418682631455001e008800d000e001491586bd061a0c24007871d04c606bc515400f800200140d7801102660efc12e8381150a2a2c53b852b2559003600291a5000200440068133000a06bc47d825d05f61f3402e853b01ee0a7c0bd821502460dec0a0807b00f2018c0df809b090a103453d400d800a017429d81dd001a0adc15988c4801b46940024007800a4694002801f01ee00149158007002204cc006806700f60c5c01883a11b1900360028011005606bc54594f52c5d001e0008109000e00140d781dd0022097400681a505561e5c44f800f00c6102424c8485004658bc62e400f800200440998317093e12540138a72801b0004003811d000a0854915801102660dd40919319016604bc0c38bcd147a01ec0c84007800a14ec0ee94eb0e8e0dac551805905564a447b28aa1066208547a24005801e22ec1dc802f001e00740088133026e001c00280bb016a003445d8329002e0d241dc8535095607cc0e3801500f2374c70c833105ae37ba00bc011026614d42558365062e041c04380650bde102c16f400d801a0044099800f026e001c00280b511760ee400e853509560e4c15f80172a9e1e5c0f980150612009c0b1831700ca102c1744015800e00141a48014802f0044099800f026e001405d88bb07720074259883b036e3c0c7db801b01d200e40438101004e42ea006c001000e00141a4800f11760ee409b801d0a6a0884a40820d05520ae41d94005801e22ec00e8535002204cc0b98017000a00a40198183001a00b4b18944a8067003c45d83b90022007400b8133057e02f441d8f031f6e00e429a817303b604dc05a80290306212c7738ffd005a01cc1e687ad2ba640741149054805b003c45d83b9002204cc41d802700aa00541ae80c6805300040088133001e14d400e8173026e02d445d883b0772005c1c981db006a001c25585ef209a2f342cd839d004e07bc063871f1dfd005e0008011026614d40b981db026e00d445d8ec70652079c097803f015e07440ec82c5111e45b43698036800f005c000801d0052209c00780331d8e234401c8011026604dc1b5853500f209a423f815b06ca310ca538229069a14840be95d3000d005e0008029001e00cc76388d105f6004409988bb002e0074413802d00762a3446c8a2c80770044164803b0fde47c4ab5947b144d00ee01c83a5075606a413187a10f860e040ce9167078100b600788bb005900ce008800f005222ec262830d061200b65158a9321c22a2a014c06b001d007608c800e802b0004093400f8002004400a84f9076214f441187f1001e007453c91011689007624c8015801e2a340078015005200445ab838704c60c2403c83990e4a07aa00ac00f0022007400a8c6709e62d5c0008385189e004408f82ff090a098c62f8c9f00fa2ae200ac0010022003c08f84f9076214f440e921923b60054543401d800200440078029026631c41df83b10a7a208c3f888f516b900561c88010801f003c0088311001e0044a7a835c801f0004014802d006600b400780110266007400a88f9010e00ea007c0c7001e09a40088079061200ec8948721073100ee000849f03422e1a007c001018e00440998317001e021c022802100762e1c894403b84d2004c008400f801e006402f8269002217bc1bd8012806726c45cd402d80660d240148011005a53d40da8a8b16aa0c2403c8721070e0e62016c033069206d400080112ad6208c3f88033069200a401e804714ee22c42408075007600b453f4047a202004201ec001168500ce0148011006600f4ab588230fe2012488a8a2a807b00445458b550e420e1c77c4033802200cc01e956b10461fc40238049aa0e0042023c001002213cc18e956b10461fc437381ff21860e2c3518a21092a0ed40828718807b000418e86e71fae0044099803d061209a401384c50b820c5c08e83b503fe1c640f8911a807b00047eb831d0dce553c455803d04ba289c023810d099e29ec0ff916f0d46189c2cd8478808f) (ReplayFast.packedGroup 6 0x16a003c00300020794250855b06e2040c29d80b70d8e0ed4040870d0dfa109420c8627011e0c4c25786b9071900160018001005e156c081837900a1000e0008003000a003400386a300121dec45d80a70d560f741ef8021091e1d52004c0010022000c27c8005001a06bc04a853d103a4864b2080130002000c002800d000e1b9c0978009001602241b881a100421514011400d801e000c846881d2432200424c80010022001c3518005001a1da2007c0010022000c27c80070d460014004876906ae1b4404a853d103a200490c800d863e1dea004c4990007001c35180050022000c37086cb02321b441cf800f0dba1c8c0f891b910f2200490c831f0fc9000e00680010012001c25982eb0032000c00881330095003600080050ec214ac00884f3000e1a8c1cf8015114203dc1fd800d10b64704996800f801202ec00c800300e600143da80070d4600440ed859b02c2003a006c005073e001c351800c802b002405d80b5000a1ed43e88019000e1a8c0088807215e470442e904f06b2553c2cd818d24120582004c005001200040028089000a00643da800706e2061400a80170dba14ec00f87dd13e203f4084809908f1005e00a8019000a00741cf87b50036553c00b859b06a6129200ac01906e2001400e8011073e13fc00386a3022e010c1a986dd002a11d431c935480470004b2c401d800200640018007003a1b2401192d70041008e001801102660c5a00ec6cb000d006e0018073000e1a8c0028011001f1e741ac4009826e1b82001c00700121b2c00080050dc200243b0800700221b243f280790402006c28a8003001e449c70d83df03420062007c001002201e470e80070d92045c3e680350362014c311823307ee1bec18e870900d20732001c01b0a2a004400280090fca01e40d7800708021c14001830306b2003c08b81b1012204bc2d7806c801f000400480070d92449c007401b8002001c00486c911a6449c004800f80360272004c005003a00241ac80070d4600141cf8011209e216c8e086dd25760fea004c009000a007436e8011073e13fc00386a3223221e4400800d802a466a004c001000a04bc00786e10f6a0dec0048137031a02ec0f8812b00190076002800f0dc21b44003400f800a0e7c00386a3002204cc00783590d86047c827885b11320fec42787e4801f0004002839f00221d8436c800f008612cc00386cf224e13fc351816b03e21c948dc887710f242bc40084ef0de616d40c8400f802a003a00bc0f7227a0022007c001000a1b741cf87610db20b92003c001004604bc00780050fca00743708761000e1b740088133004a0c5c00b839f002a0ee4354852d0db24634278837b089a06345e68e9c804b004400780050fca01e400e86e1000e1b74012839f0772250a012c0010046001404480168047003c00283590fca004400386dd159e0fea00ec1190002001487880890815003e00080050112003c00884f9000a001c04a853d1032226400e84430f2a55cc34a401d8002001400e849908050076000801109f2001491a801389321d9a007c001000a005c009800f0a3e00140038095003a110c49c8074803b0004002800710c2003c1bd812f031a005c1dc819b2a9e145c469800c802f0ed4082916a801f001c0078001000a1c8424c86b0801f000400884f9000a001c04a853d1032470424c875b0d62002c252805b019a033c31c80250ea21da436b809e80170004002848f0ed5001e00881dd0a7606bc0cf82d30e8e227c00d8017021a001c02d8019001601e400740078232001a005c00701ee077429d819f035e002c018400783ba14ec0cf82d3000e005c4f882210589003e0008005001d005e0ee872904160f4c0d981bd002d006600080050031006e0008005011100663b084850e35005e00080050191001e0ee853b033e001c00082fb035e3fa40058015800a00443f2830f073d002e000801107620014005830f002712643b4400b80161a9a007c6a70fca0ec400540078002077429d819f035e0014008800700f21a9c3f2877b0a4e002e49c8452800f001c00581dd05a6147429d819f002204cc00789f1054e01040898087003207ca007c001000e002c008813303ba227c00280bb179a021c03284770191001e0008007034a14ec0d78005002204cc14f82d705b627c40c680bb11f600362cd80c8800f077416987270a76067cb1d88d30002006c0d78005002204cc47d808710763fa400180790d4e1aac3f2877b018e14ac3ec4005802204cc00281af001a0ca40b58381000200140088133000e06bc006832902d60bec29d8013018602644f880b1002a005c12e800f03a604f200bc00d05f6004c06180110266001c002853b013227c40588015035e0ca40b583a90fda1e2c073807b0b62003a00ac01100f209a43c64013802204cc00281af001a0ca4097816b05f6063416b8013001e01e4134807e8027000408c86d107e9003e0008005035e005413194f5091228aa006c001000a00440d7800f000a14ec008813311a6005c0438061001a017c86a400d8002005c039800d04ba00140d7801102663fa41df8ab9023e004c00a816b018d005e000800d04ba00147f4853b0022234c0d78027000601ec00a81f903c61b3c08e91270321005600281af00220e041d487ef23e258bc542908d15150036002853b0022)) (q (ReplayFast.packedGroup 2 0xc24d84a309420ed43b0826f0ab60dc4373812f09d2052468540058006000424d84a30ec2040c2ad853b000a1284003800b189a002414289e511ae2cfa004c0010a760dc404089fd00121afc13c85a50b46016c28d843d09d2010c3e84009952a00248f4400b80020dc436383b5152a47a404080098bea) (q (ReplayFast.packedGroup 1 0x126c002876100a2313c1378007189a002488c887d073629ca004c0010ec20e1c59f40078002000c24d84a30ec229cc0038b8b28b60e1408d40078002) (ReplayFast.packedGroup 0 0x180010946)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34029 : (runProg 6 (evenMask 217) (s34029,get4 s34029 0) p34029).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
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
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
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
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h40 h63 h64 h78 h79 h84 h87 h90 h112 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u26 := (R u90 Z1307 90)
  have u104 := (R u40 Z2049 40)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u111 := (R u109 (R u107 (R u79 Z2421 79) 107) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u79 (R u78 Z648 78) 79) 109)
  have good : Claims4 f s34029 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3649,Z7601,(R u1 Z3 1)⟩,⟨(R Z1067 u22 22),Z5054,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1784,Z5770,Z1784,Z1784⟩,⟨Z2734,Z6848,Z2734,Z2734⟩⟩,⟨⟨Z165,(R Z4064 u22 22),(R Z7848 u64 64),Z165⟩,⟨Z1254,(R (R Z5403 u84 84) u112 112),Z1254,Z1254⟩,⟨(R u40 Z2051 40),Z5994,(R u40 Z2051 40),(R u40 Z2051 40)⟩,⟨Z2884,(R Z7000 u64 64),Z2884,Z2884⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4518,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1420,(R Z5521 u87 87),Z1420,Z1420⟩,⟨(R u107 Z2270 107),Z6462,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3087,Z7229,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z756 79),(R Z4954 u22 22),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R u63 Z1576 63),Z5676,(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R u113 Z2549 113),Z6751,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3357,(R Z7373 u16 16),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3763,Z7655,(R u65 Z28 65)⟩,⟨Z1133,(R (R Z5332 u84 84) u87 87),Z1133,Z1133⟩,⟨Z1877,(R Z5797 u112 112),Z1877,Z1877⟩,⟨Z2774,(R Z6882 u64 64),Z2774,Z2774⟩⟩,⟨⟨(R u1 Z213 1),(R Z4268 u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u90 Z1337 90),(R (R Z5427 u22 22) u87 87),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u40 (R u8 Z2068 8) 40),Z6122,(R u40 (R u8 Z2068 8) 40),(R u40 (R u8 Z2068 8) 40)⟩,⟨Z2942,(R Z7054 u16 16),Z2942,Z2942⟩⟩,⟨⟨(R u107 Z542 107),Z4580,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1449,(R Z5542 u87 87),Z1449,Z1449⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),Z6554,(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,⟨(R u63 (R u45 Z3108 45) 63),(R Z7308 u16 16),(R u63 (R u45 Z3108 45) 63),(R u63 (R u45 Z3108 45) 63)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4975 u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1636,Z5703,Z1636,Z1636⟩,⟨(R u49 Z2591 49),Z6779,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3488,Z7406,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3816,(R Z7704 u64 64),(R u65 Z63 65)⟩,⟨Z1152,(R Z5361 u84 84),Z1152,Z1152⟩,⟨Z1943,Z5819,Z1943,Z1943⟩,⟨(R u63 Z2802 63),Z6912,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R Z296 u72 72),(R Z4344 u22 22),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u90 Z1355 90),(R Z5457 u22 22),(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨Z2201,(R Z6246 u16 16),Z2201,Z2201⟩,⟨(R u90 Z2982 90),Z7083,(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R Z590 u16 16),Z4644,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1515 u77 77),(R Z5562 u87 87),(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨(R u49 Z2491 49),Z6682,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3186,(R Z7327 u16 16),Z3186,Z3186⟩⟩,⟨⟨Z959,Z5006,Z959,Z959⟩,⟨Z1668,Z5725,Z1668,Z1668⟩,⟨Z2650,(R Z6805 u64 64),Z2650,Z2650⟩,⟨Z3545,(R Z7460 u64 64),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3861,Z7778,(R u65 Z116 65)⟩,⟨(R u8 Z1207 8),(R Z5380 u84 84),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R Z1992 u104 104),Z5848,(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨(R u40 Z2846 40),(R Z6958 u64 64),(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨(R u40 (R u8 Z366 8) 40),(R Z4388 u87 87),(R u40 (R u8 Z366 8) 40),(R u40 (R u8 Z366 8) 40)⟩,⟨Z1393,(R Z5478 u22 22),Z1393,Z1393⟩,⟨(R u107 Z2234 107),Z6386,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u63 (R u43 Z3018 43) 63),Z7128,(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩,⟨⟨Z615,Z4714,Z615,Z615⟩,⟨(R u78 Z1553 78),Z5654,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u113 Z2516 113),Z6729,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3308,(R Z7348 u16 16),Z3308,Z3308⟩⟩,⟨⟨Z998,Z5029,Z998,Z998⟩,⟨Z1746,Z5747,Z1746,Z1746⟩,⟨Z2681,Z6826,Z2681,Z2681⟩,⟨Z3602,Z7535,Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3708,(R Z7632 u64 64),(R u1 Z9 1)⟩,⟨(R Z1089 u87 87),(R (R Z5317 u22 22) u84 84),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u107 Z1818 107),(R Z5779 u112 112),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R Z2757 u22 22),Z6853,(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R Z189 u72 72),Z4090,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1279 u26 26),(R (R Z5408 u84 84) u112 112),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u40 Z2055 40),Z6046,(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R Z2890 u104 104),Z7006,(R Z2890 u104 104),(R Z2890 u104 104)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R Z4536 u112 112),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1430,(R Z5528 u87 87),Z1430,Z1430⟩,⟨(R u107 Z2277 107),Z6486,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3094,(R Z7293 u16 16),Z3094,Z3094⟩⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u111 111),(R Z4960 u22 22),(R (R u79 (R Z773 u77 77) 79) u111 111),(R (R u79 (R Z773 u77 77) 79) u111 111)⟩,⟨Z1583,Z5681,Z1583,Z1583⟩,⟨(R u113 Z2553 113),(R Z6765 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3380,(R (R Z7382 u16 16) u64 64),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3771,(R Z7666 u64 64),(R u65 Z34 65)⟩,⟨Z1137,(R (R Z5336 u84 84) u87 87),Z1137,Z1137⟩,⟨(R Z1884 u104 104),(R Z5802 u112 112),(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨Z2779,Z6886,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z232 65),(R Z4292 u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1342 90),(R Z5444 u22 22),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6142,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2958,(R Z7059 u16 16),Z2958,Z2958⟩⟩,⟨⟨(R u107 (R u79 Z551 79) 107),Z4599,(R u107 (R u79 Z551 79) 107),(R u107 (R u79 Z551 79) 107)⟩,⟨(R Z1464 u84 84),(R Z5547 u87 87),(R Z1464 u84 84),(R Z1464 u84 84)⟩,⟨(R u45 Z2332 45),Z6570,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 Z3139 109),(R Z7312 u16 16),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R (R Z904 u22 22) u26 26),Z4992,(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5711,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2605 113),Z6784,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3495,Z7424,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3823,(R Z7740 u64 64),(R u65 Z67 65)⟩,⟨Z1158,(R Z5367 u84 84),Z1158,Z1158⟩,⟨(R u40 Z1959 40),Z5826,(R u40 Z1959 40),(R u40 Z1959 40)⟩,⟨Z2816,(R Z6922 u16 16),Z2816,Z2816⟩⟩,⟨⟨(R u8 Z307 8),(R (R Z4350 u22 22) u112 112),(R u8 Z307 8),(R u8 Z307 8)⟩,⟨Z1360,(R Z5461 u22 22),Z1360,Z1360⟩,⟨Z2206,(R Z6278 u16 16),Z2206,Z2206⟩,⟨(R u90 Z2987 90),Z7092,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z596,Z4664,Z596,Z596⟩,⟨Z1523,(R (R Z5567 u87 87) u112 112),Z1523,Z1523⟩,⟨(R u49 Z2502 49),Z6713,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3207,(R Z7333 u16 16),Z3207,Z3207⟩⟩,⟨⟨(R (R Z984 u84 84) u87 87),Z5010,(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1672,Z5729,Z1672,Z1672⟩,⟨Z2660,Z6809,Z2660,Z2660⟩,⟨Z3559,Z7503,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3868,(R Z7790 u64 64),(R u65 Z126 65)⟩,⟨(R u8 Z1218 8),(R Z5386 u84 84),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z1996,Z5858,Z1996,Z1996⟩,⟨Z2853,Z6972,Z2853,Z2853⟩⟩,⟨⟨Z406,(R (R Z4404 u87 87) u112 112),Z406,Z406⟩,⟨Z1398,(R Z5486 u22 22),Z1398,Z1398⟩,⟨(R (R u107 Z2241 107) u111 111),Z6410,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R u107 Z3041 107),Z7141,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u78 Z708 78),(R (R Z4938 u84 84) u87 87),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R u90 (R u78 Z1557 78) 90),Z5659,(R u90 (R u78 Z1557 78) 90),(R u90 (R u78 Z1557 78) 90)⟩,⟨(R u113 Z2520 113),Z6733,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R (R Z3314 u112 112) u127 127),(R Z7354 u16 16),(R (R Z3314 u112 112) u127 127),(R (R Z3314 u112 112) u127 127)⟩⟩,⟨⟨Z1002,Z5033,Z1002,Z1002⟩,⟨Z1756,Z5755,Z1756,Z1756⟩,⟨(R u49 Z2699 49),Z6831,(R u49 Z2699 49),(R u49 Z2699 49)⟩,⟨Z3615,Z7561,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3733,Z7643,(R u65 Z20 65)⟩,⟨(R Z1094 u87 87),(R (R (R Z5322 u22 22) u84 84) u112 112),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1837,Z5784,Z1837,Z1837⟩,⟨Z2762,Z6858,Z2762,Z2762⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),(R Z4102 u112 112),(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨(R u90 Z1286 90),(R Z5413 u84 84),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u40 (R u8 Z2059 8) 40),Z6062,(R u40 (R u8 Z2059 8) 40),(R u40 (R u8 Z2059 8) 40)⟩,⟨(R u49 Z2902 49),(R Z7021 u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z4555,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R Z1434 u26 26),(R Z5533 u87 87),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u45 Z2309 45),Z6506,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3098,(R Z7298 u16 16),Z3098,Z3098⟩⟩,⟨⟨(R u79 (R u78 Z806 78) 79),(R Z4964 u22 22),(R u79 (R u78 Z806 78) 79),(R u79 (R u78 Z806 78) 79)⟩,⟨(R u79 Z1601 79),Z5685,(R u79 Z1601 79),(R u79 Z1601 79)⟩,⟨(R u113 Z2557 113),(R Z6769 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3412,(R (R Z7391 u16 16) u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3794,Z7679,(R u1 Z39 1)⟩,⟨Z1143,(R Z5353 u84 84),Z1143,Z1143⟩,⟨(R Z1888 u104 104),(R Z5807 u112 112),(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨Z2783,Z6891,Z2783,Z2783⟩⟩,⟨⟨Z247,(R Z4302 u84 84),Z247,Z247⟩,⟨(R u90 Z1346 90),(R Z5448 u22 22),(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6186,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2970 u26 26),(R (R Z7067 u16 16) u64 64),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u107 Z558 107),Z4610,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1471,(R Z5553 u87 87),Z1471,Z1471⟩,⟨(R u109 Z2360 109),Z6590,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3153 u127 127),(R Z7317 u16 16),(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩,⟨⟨(R u90 Z926 90),Z4996,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1657,Z5715,Z1657,Z1657⟩,⟨(R u113 Z2617 113),Z6794,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3501,(R Z7443 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3842,(R Z7753 u64 64),(R u65 Z71 65)⟩,⟨Z1162,(R Z5371 u84 84),Z1162,Z1162⟩,⟨Z1976,Z5832,Z1976,Z1976⟩,⟨(R Z2836 u87 87),(R Z6928 u16 16),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4358 u22 22),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1371,(R Z5466 u22 22),Z1371,Z1371⟩,⟨(R u43 Z2224 43),Z6306,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u90 Z2991 90),Z7110,(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨Z605,Z4680,Z605,Z605⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R Z5575 u87 87),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u113 Z2508 113),Z6718,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R (R u63 (R Z3232 u47 47) 63) u64 64),(R Z7338 u16 16),(R (R u63 (R Z3232 u47 47) 63) u64 64),(R (R u63 (R Z3232 u47 47) 63) u64 64)⟩⟩,⟨⟨Z990,Z5017,Z990,Z990⟩,⟨Z1678,Z5735,Z1678,Z1678⟩,⟨Z2668,Z6816,Z2668,Z2668⟩,⟨Z3575,Z7509,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z139,Z3878,(R Z7795 u64 64),Z139⟩,⟨(R Z1223 u22 22),(R Z5391 u84 84),(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨Z2038,(R Z5866 u112 112),Z2038,Z2038⟩,⟨Z2868,Z6979,Z2868,Z2868⟩⟩,⟨⟨(R u65 Z434 65),(R Z4414 u87 87),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1408,(R (R Z5494 u22 22) u112 112),Z1408,Z1408⟩,⟨(R u43 Z2245 43),Z6430,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3067,Z7167,Z3067,Z3067⟩⟩,⟨⟨(R u78 Z712 78),(R Z4943 u84 84),(R u78 Z712 78),(R u78 Z712 78)⟩,⟨(R u78 Z1561 78),Z5664,(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨(R u49 Z2525 49),Z6737,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3321,(R (R Z7361 u16 16) u64 64),Z3321,Z3321⟩⟩,⟨⟨Z1006,Z5043,Z1006,Z1006⟩,⟨Z1772,Z5759,Z1772,Z1772⟩,⟨(R u113 Z2713 113),Z6839,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3619,Z7573,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3758,Z7648,(R u65 Z24 65)⟩,⟨Z1127,(R (R Z5328 u84 84) u87 87),Z1127,Z1127⟩,⟨(R u40 Z1856 40),Z5792,(R u40 Z1856 40),(R u40 Z1856 40)⟩,⟨Z2770,(R Z6862 u64 64),Z2770,Z2770⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4256 u22 22) u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1306,(R (R Z5421 u22 22) u87 87),Z1306,Z1306⟩,⟨(R u40 (R u8 Z2064 8) 40),Z6094,(R u40 (R u8 Z2064 8) 40),(R u40 (R u8 Z2064 8) 40)⟩,⟨(R u113 Z2924 113),(R Z7033 u64 64),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z4564,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u90 Z1440 90),(R (R Z5537 u87 87) u112 112),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u109 Z2316 109),(R Z6530 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3102,(R Z7303 u16 16),Z3102,Z3102⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4971 u87 87),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1625,(R Z5698 u112 112),Z1625,Z1625⟩,⟨(R u49 Z2576 49),(R Z6775 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3433,(R (R Z7397 u16 16) u64 64),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3810,(R Z7686 u64 64),(R u1 Z43 1)⟩,⟨Z1147,(R Z5357 u84 84),Z1147,Z1147⟩,⟨(R u109 Z1925 109),Z5812,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2787,Z6897,Z2787,Z2787⟩⟩,⟨⟨Z283,(R Z4330 u22 22),Z283,Z283⟩,⟨(R u90 Z1350 90),(R Z5452 u22 22),(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨Z2176,Z6226,Z2176,Z2176⟩,⟨Z2975,Z7072,Z2975,Z2975⟩⟩,⟨⟨(R Z586 u16 16),Z4628,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1503,(R Z5557 u87 87),Z1503,Z1503⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6626 u64 64),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3178,(R Z7321 u16 16),Z3178,Z3178⟩⟩,⟨⟨Z941,Z5002,Z941,Z941⟩,⟨Z1661,(R Z5720 u112 112),Z1661,Z1661⟩,⟨Z2645,Z6798,Z2645,Z2645⟩,⟨Z3521,Z7453,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3854,(R Z7768 u64 64),(R u1 Z91 1)⟩,⟨Z1166,(R Z5376 u84 84),Z1166,Z1166⟩,⟨Z1988,Z5839,Z1988,Z1988⟩,⟨Z2840,(R Z6945 u64 64),Z2840,Z2840⟩⟩,⟨⟨(R u8 Z359 8),(R Z4364 u22 22),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1388,(R Z5470 u22 22),Z1388,Z1388⟩,⟨(R u107 Z2229 107),Z6358,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u63 (R u43 Z3005 43) 63),Z7115,(R u63 (R u43 Z3005 43) 63),(R u63 (R u43 Z3005 43) 63)⟩⟩,⟨⟨Z611,(R Z4698 u112 112),Z611,Z611⟩,⟨Z1549,(R Z5581 u87 87),Z1549,Z1549⟩,⟨(R u113 Z2512 113),Z6722,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u63 (R Z3237 u47 47) 63),(R (R Z7342 u16 16) u64 64),(R u63 (R Z3237 u47 47) 63),(R u63 (R Z3237 u47 47) 63)⟩⟩,⟨⟨Z994,Z5023,Z994,Z994⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5741,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2677 u84 84),Z6821,(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3589,Z7526,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3883,(R Z7832 u64 64),(R u8 Z158 8)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u87 87),(R Z5395 u84 84),(R (R (R Z1250 u72 72) u84 84) u87 87),(R (R (R Z1250 u72 72) u84 84) u87 87)⟩,⟨(R (R Z2046 u104 104) u111 111),Z5982,(R (R Z2046 u104 104) u111 111),(R (R Z2046 u104 104) u111 111)⟩,⟨Z2875,(R Z6991 u64 64),Z2875,Z2875⟩⟩,⟨⟨Z463,(R Z4494 u112 112),Z463,Z463⟩,⟨Z1412,(R (R Z5500 u22 22) u112 112),Z1412,Z1412⟩,⟨(R u43 Z2249 43),(R Z6446 u64 64),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3079,(R Z7180 u16 16),Z3079,Z3079⟩⟩,⟨⟨(R u78 (R Z720 u77 77) 78),(R Z4948 u84 84),(R u78 (R Z720 u77 77) 78),(R u78 (R Z720 u77 77) 78)⟩,⟨(R u78 Z1565 78),Z5670,(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨(R u49 Z2529 49),Z6743,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3326,(R Z7366 u16 16),Z3326,Z3326⟩⟩,⟨⟨Z1042,(R Z5048 u112 112),Z1042,Z1042⟩,⟨Z1779,Z5764,Z1779,Z1779⟩,⟨(R u113 Z2720 113),Z6844,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3635,Z7584,Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3651,(R Z7604 u64 64),(R u1 Z4 1)⟩,⟨Z1068,(R (R (R Z5313 u22 22) u84 84) u87 87),Z1068,Z1068⟩,⟨(R u43 Z1801 43),Z5772,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2742,Z6849,Z2742,Z2742⟩⟩,⟨⟨Z176,(R Z4066 u87 87),(R Z7850 u64 64),Z176⟩,⟨(R Z1275 u26 26),(R Z5404 u84 84),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u40 Z2052 40),Z5998,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R Z2887 u104 104),Z7001,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z4524,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1421,(R Z5523 u87 87),Z1421,Z1421⟩,⟨(R u107 Z2271 107),Z6466,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3089,(R Z7256 u64 64),Z3089,Z3089⟩⟩,⟨⟨(R u79 Z758 79),(R Z4955 u22 22),(R u79 Z758 79),(R u79 Z758 79)⟩,⟨Z1577,Z5677,Z1577,Z1577⟩,⟨(R u113 Z2550 113),Z6754,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3372,(R Z7374 u16 16),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3764,Z7656,(R u65 Z29 65)⟩,⟨Z1134,(R (R Z5333 u84 84) u87 87),Z1134,Z1134⟩,⟨Z1878,Z5798,Z1878,Z1878⟩,⟨Z2775,(R Z6883 u64 64),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z221 65),(R Z4272 u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 Z1339 90),(R (R Z5428 u22 22) u87 87),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u40 (R u8 Z2069 8) 40),Z6126,(R u40 (R u8 Z2069 8) 40),(R u40 (R u8 Z2069 8) 40)⟩,⟨Z2946,(R Z7055 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R u107 (R u79 Z545 79) 107),Z4592,(R u107 (R u79 Z545 79) 107),(R u107 (R u79 Z545 79) 107)⟩,⟨(R u90 Z1451 90),(R Z5543 u87 87),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨Z2329,Z6558,Z2329,Z2329⟩,⟨(R u45 Z3115 45),(R Z7309 u16 16),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4976 u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1647 u64 64),Z5708,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u113 Z2602 113),Z6780,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3489,(R Z7410 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3817,Z7708,(R u65 Z64 65)⟩,⟨Z1153,(R Z5363 u84 84),Z1153,Z1153⟩,⟨Z1949,(R Z5823 u112 112),Z1949,Z1949⟩,⟨(R u63 Z2805 63),(R Z6918 u16 16),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z300,(R Z4346 u22 22),Z300,Z300⟩,⟨(R u90 Z1356 90),(R Z5458 u22 22),(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨Z2202,(R Z6254 u16 16),Z2202,Z2202⟩,⟨Z2983,Z7085,Z2983,Z2983⟩⟩,⟨⟨(R Z591 u16 16),Z4652,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1516 u77 77),(R Z5563 u87 87),(R Z1516 u77 77),(R Z1516 u77 77)⟩,⟨(R u49 Z2495 49),Z6690,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3195,(R Z7329 u16 16),Z3195,Z3195⟩⟩,⟨⟨Z960,(R Z5007 u112 112),Z960,Z960⟩,⟨Z1669,Z5726,Z1669,Z1669⟩,⟨Z2651,Z6806,Z2651,Z2651⟩,⟨Z3553,(R Z7482 u64 64),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3863,(R Z7781 u64 64),(R u65 Z117 65)⟩,⟨(R u8 Z1209 8),(R Z5382 u84 84),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R Z1993 u104 104),(R Z5853 u112 112),(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨Z2847,Z6959,Z2847,Z2847⟩⟩,⟨⟨(R u40 (R u8 Z369 8) 40),(R Z4392 u87 87),(R u40 (R u8 Z369 8) 40),(R u40 (R u8 Z369 8) 40)⟩,⟨Z1394,(R Z5479 u22 22),Z1394,Z1394⟩,⟨(R u107 Z2238 107),Z6394,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 Z3028 107),Z7133,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z616,Z4716,Z616,Z616⟩,⟨Z1554,Z5655,Z1554,Z1554⟩,⟨(R u113 Z2517 113),(R Z6730 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R (R Z3311 u112 112) u127 127),(R Z7350 u16 16),(R (R Z3311 u112 112) u127 127),(R (R Z3311 u112 112) u127 127)⟩⟩,⟨⟨Z999,Z5030,Z999,Z999⟩,⟨Z1748,Z5750,Z1748,Z1748⟩,⟨(R u49 Z2682 49),(R Z6828 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3604,Z7536,Z3604,Z3604⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3710,Z7633,(R u1 Z12 1)⟩,⟨(R Z1090 u87 87),(R (R Z5318 u22 22) u84 84),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u107 Z1819 107),(R Z5780 u112 112),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R Z2758 u22 22),Z6854,(R Z2758 u22 22),(R Z2758 u22 22)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z4092,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u90 Z1281 90),(R (R Z5409 u84 84) u112 112),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u40 (R u8 Z2056 8) 40),Z6050,(R u40 (R u8 Z2056 8) 40),(R u40 (R u8 Z2056 8) 40)⟩,⟨(R Z2891 u104 104),(R Z7008 u64 64),(R Z2891 u104 104),(R Z2891 u104 104)⟩⟩,⟨⟨(R u78 Z492 78),Z4538,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1431,(R Z5529 u87 87),Z1431,Z1431⟩,⟨(R u107 Z2278 107),(R Z6490 u64 64),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3095,(R Z7294 u16 16),Z3095,Z3095⟩⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u111 111),(R (R Z4961 u22 22) u112 112),(R (R u79 (R Z774 u77 77) 79) u111 111),(R (R u79 (R Z774 u77 77) 79) u111 111)⟩,⟨(R u63 Z1585 63),(R Z5682 u112 112),(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R u113 Z2554 113),(R Z6766 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3395,(R Z7388 u16 16),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3773,Z7668,(R u1 Z36 1)⟩,⟨Z1138,(R (R Z5337 u84 84) u87 87),Z1138,Z1138⟩,⟨(R Z1885 u104 104),Z5803,(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨Z2780,Z6888,Z2780,Z2780⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4294 u84 84) u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u90 Z1343 90),(R Z5445 u22 22),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6154,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2960,(R Z7060 u16 16),Z2960,Z2960⟩⟩,⟨⟨(R u107 Z554 107),Z4600,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1466,(R Z5549 u87 87),Z1466,Z1466⟩,⟨(R u45 Z2334 45),Z6574,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 Z3141 109),(R Z7313 u16 16),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R (R Z905 u22 22) u26 26),Z4993,(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z5712 u112 112),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u113 Z2612 113),Z6788,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3496,Z7425,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3825,Z7741,(R u65 Z68 65)⟩,⟨Z1159,(R (R Z5368 u84 84) u112 112),Z1159,Z1159⟩,⟨Z1960,(R Z5828 u112 112),Z1960,Z1960⟩,⟨Z2819,(R Z6923 u16 16),Z2819,Z2819⟩⟩,⟨⟨(R u8 Z310 8),(R (R Z4351 u22 22) u112 112),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1361,(R Z5462 u22 22),Z1361,Z1361⟩,⟨(R u43 Z2213 43),(R Z6282 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u90 Z2988 90),Z7095,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z599,Z4668,Z599,Z599⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R Z5572 u87 87) u112 112),(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R u49 Z2505 49),Z6714,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3208,(R Z7334 u16 16),Z3208,Z3208⟩⟩,⟨⟨(R (R Z985 u84 84) u87 87),Z5012,(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1674,Z5730,Z1674,Z1674⟩,⟨Z2662,Z6810,Z2662,Z2662⟩,⟨Z3560,Z7504,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3873,Z7791,(R u65 Z127 65)⟩,⟨Z1219,(R Z5387 u84 84),Z1219,Z1219⟩,⟨(R u40 Z2006 40),Z5860,(R u40 Z2006 40),(R u40 Z2006 40)⟩,⟨(R u40 Z2856 40),Z6973,(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4406 u87 87),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1399,(R Z5488 u22 22),Z1399,Z1399⟩,⟨Z2242,Z6414,Z2242,Z2242⟩,⟨(R u107 Z3045 107),(R Z7144 u64 64),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u78 Z709 78),(R Z4940 u84 84),(R u78 Z709 78),(R u78 Z709 78)⟩,⟨(R u90 Z1558 90),Z5660,(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R u113 Z2521 113),Z6734,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R (R Z3315 u112 112) u127 127),(R Z7357 u16 16),(R (R Z3315 u112 112) u127 127),(R (R Z3315 u112 112) u127 127)⟩⟩,⟨⟨Z1003,Z5034,Z1003,Z1003⟩,⟨Z1768,(R Z5756 u112 112),Z1768,Z1768⟩,⟨(R u49 Z2700 49),Z6834,(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3616,Z7568,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3737,Z7644,(R u65 Z21 65)⟩,⟨Z1122,(R (R Z5323 u22 22) u84 84),Z1122,Z1122⟩,⟨(R u40 Z1849 40),Z5789,(R u40 Z1849 40),(R u40 Z1849 40)⟩,⟨Z2763,Z6859,Z2763,Z2763⟩⟩,⟨⟨Z194,(R Z4104 u112 112),Z194,Z194⟩,⟨(R u90 Z1287 90),(R Z5415 u84 84),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u40 Z2060 40),Z6066,(R u40 Z2060 40),(R u40 Z2060 40)⟩,⟨(R u49 Z2911 49),Z7027,(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨(R u78 Z498 78),Z4556,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R Z1435 u26 26),(R Z5534 u87 87),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R (R u45 Z2312 45) u47 47),Z6514,(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨Z3099,(R Z7299 u16 16),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z809 79),(R Z4967 u87 87),(R u79 Z809 79),(R u79 Z809 79)⟩,⟨(R u79 Z1604 79),(R Z5693 u112 112),(R u79 Z1604 79),(R u79 Z1604 79)⟩,⟨(R u113 Z2558 113),(R Z6770 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3417,(R Z7392 u16 16),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3795,(R Z7681 u64 64),(R u1 Z40 1)⟩,⟨Z1144,(R Z5354 u84 84),Z1144,Z1144⟩,⟨(R Z1889 u104 104),(R Z5808 u112 112),(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨Z2784,Z6892,Z2784,Z2784⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),(R Z4304 u84 84),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R u90 Z1347 90),(R (R Z5449 u22 22) u112 112),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2155,Z6194,Z2155,Z2155⟩,⟨(R Z2971 u26 26),Z7068,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z565,Z4616,Z565,Z565⟩,⟨Z1477,(R (R Z5554 u87 87) u112 112),Z1477,Z1477⟩,⟨(R u109 Z2361 109),Z6594,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3158,(R Z7318 u16 16),Z3158,Z3158⟩⟩,⟨⟨(R u90 Z927 90),(R Z4997 u112 112),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1658,Z5717,Z1658,Z1658⟩,⟨Z2626,Z6795,Z2626,Z2626⟩,⟨Z3506,Z7444,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z87,Z3845,(R Z7762 u64 64),Z87⟩,⟨Z1163,(R Z5373 u84 84),Z1163,Z1163⟩,⟨Z1979,Z5833,Z1979,Z1979⟩,⟨(R (R Z2837 u87 87) u127 127),(R Z6929 u16 16),(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨(R u8 Z354 8),(R Z4359 u22 22),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1383,(R Z5467 u22 22),Z1383,Z1383⟩,⟨(R (R u43 Z2225 43) u47 47),Z6310,(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨(R u90 Z2992 90),Z7111,(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨Z608,Z4684,Z608,Z608⟩,⟨(R u90 Z1546 90),(R (R Z5577 u87 87) u112 112),(R u90 Z1546 90),(R u90 Z1546 90)⟩,⟨(R u113 Z2509 113),Z6719,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R (R u63 (R Z3234 u47 47) 63) u64 64),(R Z7339 u16 16),(R (R u63 (R Z3234 u47 47) 63) u64 64),(R (R u63 (R Z3234 u47 47) 63) u64 64)⟩⟩,⟨⟨Z991,Z5018,Z991,Z991⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5738 u112 112),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2671,(R Z6817 u64 64),Z2671,Z2671⟩,⟨Z3579,(R Z7511 u64 64),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z141,Z3880,(R Z7796 u64 64),Z141⟩,⟨Z1242,(R (R Z5392 u84 84) u112 112),Z1242,Z1242⟩,⟨Z2041,(R Z5966 u16 16),Z2041,Z2041⟩,⟨Z2870,(R Z6981 u64 64),Z2870,Z2870⟩⟩,⟨⟨(R u65 Z440 65),(R Z4416 u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1409,(R Z5496 u22 22),Z1409,Z1409⟩,⟨(R u43 Z2246 43),Z6434,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z3073 u64 64),(R Z7169 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u78 Z713 78),(R Z4944 u84 84),(R u78 Z713 78),(R u78 Z713 78)⟩,⟨(R u90 (R u78 Z1562 78) 90),(R Z5667 u112 112),(R u90 (R u78 Z1562 78) 90),(R u90 (R u78 Z1562 78) 90)⟩,⟨(R u49 Z2526 49),Z6738,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3322,(R Z7362 u16 16),Z3322,Z3322⟩⟩,⟨⟨Z1007,Z5044,Z1007,Z1007⟩,⟨Z1774,Z5761,Z1774,Z1774⟩,⟨(R u113 Z2714 113),Z6840,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3620,Z7575,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3759,Z7649,(R u65 Z25 65)⟩,⟨Z1128,(R (R Z5329 u84 84) u87 87),Z1128,Z1128⟩,⟨Z1866,Z5793,Z1866,Z1866⟩,⟨Z2771,(R Z6868 u64 64),Z2771,Z2771⟩⟩,⟨⟨(R u1 Z201 1),(R Z4265 u84 84),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u90 Z1334 90),(R (R Z5422 u22 22) u87 87),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u40 (R u8 Z2065 8) 40),Z6102,(R u40 (R u8 Z2065 8) 40),(R u40 (R u8 Z2065 8) 40)⟩,⟨(R u113 Z2928 113),(R Z7035 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u90 Z505 90),(R Z4570 u112 112),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u90 Z1442 90),(R Z5538 u87 87),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u109 Z2322 109),Z6534,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3103,(R Z7304 u16 16),Z3103,Z3103⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4972 u87 87),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1626,(R Z5699 u112 112),Z1626,Z1626⟩,⟨(R u49 Z2578 49),(R Z6776 u16 16),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3434,Z7399,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3811,(R Z7687 u64 64),(R u1 Z44 1)⟩,⟨Z1149,(R (R Z5358 u84 84) u112 112),Z1149,Z1149⟩,⟨(R u109 Z1930 109),Z5814,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u63 Z2795 63),Z6898,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4331 u22 22),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u90 Z1351 90),(R Z5454 u22 22),(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨Z2177,(R Z6234 u16 16),Z2177,Z2177⟩,⟨(R u90 Z2976 90),Z7073,(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4630 u112 112),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1505,(R Z5559 u87 87),Z1505,Z1505⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6638,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R Z3179 u64 64),(R Z7322 u16 16),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z954,Z5003,Z954,Z954⟩,⟨Z1662,Z5721,Z1662,Z1662⟩,⟨Z2646,Z6801,Z2646,Z2646⟩,⟨Z3522,Z7456,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3858,Z7772,(R u1 Z100 1)⟩,⟨Z1167,(R (R Z5377 u84 84) u112 112),Z1167,Z1167⟩,⟨Z1989,(R Z5843 u112 112),Z1989,Z1989⟩,⟨Z2841,Z6947,Z2841,Z2841⟩⟩,⟨⟨(R u40 (R u8 Z360 8) 40),(R Z4377 u87 87),(R u40 (R u8 Z360 8) 40),(R u40 (R u8 Z360 8) 40)⟩,⟨Z1389,(R Z5471 u22 22),Z1389,Z1389⟩,⟨(R u107 Z2230 107),Z6362,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u43 Z3009 43),(R Z7117 u64 64),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z612,(R Z4700 u112 112),Z612,Z612⟩,⟨(R u90 Z1550 90),(R Z5582 u87 87),(R u90 Z1550 90),(R u90 Z1550 90)⟩,⟨(R u113 Z2513 113),Z6723,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3301,(R Z7343 u16 16),Z3301,Z3301⟩⟩,⟨⟨Z995,(R Z5024 u112 112),Z995,Z995⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5743 u112 112),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2678 u84 84),Z6822,(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3598,(R Z7530 u64 64),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3885,Z7843,(R u8 Z159 8)⟩,⟨(R (R Z1251 u72 72) u87 87),(R (R Z5398 u84 84) u112 112),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨(R (R Z2047 u104 104) u111 111),Z5986,(R (R Z2047 u104 104) u111 111),(R (R Z2047 u104 104) u111 111)⟩,⟨Z2877,Z6992,Z2877,Z2877⟩⟩,⟨⟨Z474,(R Z4496 u112 112),Z474,Z474⟩,⟨Z1413,(R (R Z5501 u22 22) u112 112),Z1413,Z1413⟩,⟨(R u43 Z2250 43),Z6450,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3082,(R Z7183 u16 16),Z3082,Z3082⟩⟩,⟨⟨(R u78 (R Z721 u77 77) 78),(R Z4949 u84 84),(R u78 (R Z721 u77 77) 78),(R u78 (R Z721 u77 77) 78)⟩,⟨Z1572,Z5672,Z1572,Z1572⟩,⟨(R u49 Z2530 49),Z6744,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3327,(R Z7367 u16 16),Z3327,Z3327⟩⟩,⟨⟨(R Z1063 u22 22),(R Z5049 u112 112),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1780,Z5765,Z1780,Z1780⟩,⟨(R u113 Z2725 113),Z6845,(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3637,(R Z7587 u64 64),Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3680,Z7608,(R u1 Z7 1)⟩,⟨Z1076,(R (R Z5315 u22 22) u84 84),Z1076,Z1076⟩,⟨Z1807,(R Z5774 u112 112),Z1807,Z1807⟩,⟨Z2748,Z6851,Z2748,Z2748⟩⟩,⟨⟨Z182,(R Z4068 u87 87),(R Z7851 u64 64),Z182⟩,⟨(R Z1276 u26 26),(R Z5405 u84 84),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u40 (R u8 Z2053 8) 40),Z6014,(R u40 (R u8 Z2053 8) 40),(R u40 (R u8 Z2053 8) 40)⟩,⟨Z2888,Z7004,Z2888,Z2888⟩⟩,⟨⟨(R u78 Z486 78),Z4528,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1422,(R Z5526 u87 87),Z1422,Z1422⟩,⟨(R u107 Z2272 107),Z6478,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3090,Z7261,Z3090,Z3090⟩⟩,⟨⟨(R u79 Z767 79),(R Z4956 u22 22),(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R u63 Z1579 63),Z5678,(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u113 Z2551 113),Z6760,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3375,(R Z7375 u16 16),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3765,(R Z7659 u64 64),(R u65 Z30 65)⟩,⟨Z1135,(R (R Z5334 u84 84) u87 87),Z1135,Z1135⟩,⟨Z1879,Z5799,Z1879,Z1879⟩,⟨Z2776,Z6884,Z2776,Z2776⟩⟩,⟨⟨(R u65 Z226 65),(R Z4282 u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 Z1340 90),(R (R Z5429 u22 22) u87 87),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2102,Z6130,Z2102,Z2102⟩,⟨Z2949,(R Z7056 u16 16),Z2949,Z2949⟩⟩,⟨⟨(R u107 Z547 107),Z4596,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u90 Z1452 90),(R Z5544 u87 87),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u45 Z2330 45),Z6562,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u63 (R u45 Z3121 45) 63),(R Z7310 u16 16),(R u63 (R u45 Z3121 45) 63),(R u63 (R u45 Z3121 45) 63)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4977 u87 87),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1648 u16 16) u64 64),Z5709,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2603 113),Z6781,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3491,Z7414,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3818,(R Z7711 u64 64),(R u65 Z65 65)⟩,⟨Z1154,(R Z5364 u84 84),Z1154,Z1154⟩,⟨(R u40 Z1955 40),Z5824,(R u40 Z1955 40),(R u40 Z1955 40)⟩,⟨(R u63 Z2807 63),(R Z6919 u16 16),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u8 Z303 8),(R Z4348 u22 22),(R u8 Z303 8),(R u8 Z303 8)⟩,⟨(R u90 Z1358 90),(R (R Z5459 u22 22) u112 112),(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨Z2203,(R Z6258 u16 16),Z2203,Z2203⟩,⟨Z2984,Z7086,Z2984,Z2984⟩⟩,⟨⟨Z592,(R Z4656 u112 112),Z592,Z592⟩,⟨(R Z1517 u77 77),(R Z5564 u87 87),(R Z1517 u77 77),(R Z1517 u77 77)⟩,⟨(R u49 Z2496 49),Z6694,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3205,(R (R Z7331 u16 16) u64 64),Z3205,Z3205⟩⟩,⟨⟨Z982,Z5008,Z982,Z982⟩,⟨Z1670,(R Z5727 u112 112),Z1670,Z1670⟩,⟨Z2652,Z6807,Z2652,Z2652⟩,⟨Z3555,Z7489,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3864,Z7787,(R u65 Z118 65)⟩,⟨Z1210,(R Z5383 u84 84),Z1210,Z1210⟩,⟨Z1994,(R Z5854 u112 112),Z1994,Z1994⟩,⟨(R u40 Z2850 40),Z6966,(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨(R u40 (R u8 Z372 8) 40),(R Z4396 u87 87),(R u40 (R u8 Z372 8) 40),(R u40 (R u8 Z372 8) 40)⟩,⟨Z1395,(R Z5482 u22 22),Z1395,Z1395⟩,⟨(R u107 Z2239 107),Z6402,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u107 Z3033 107),Z7134,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z617,Z4724,Z617,Z617⟩,⟨(R u78 Z1555 78),Z5657,(R u78 Z1555 78),(R u78 Z1555 78)⟩,⟨(R u113 Z2518 113),Z6731,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3312 u127 127),(R (R Z7352 u16 16) u64 64),(R Z3312 u127 127),(R Z3312 u127 127)⟩⟩,⟨⟨Z1000,(R Z5031 u112 112),Z1000,Z1000⟩,⟨Z1754,Z5753,Z1754,Z1754⟩,⟨(R u49 Z2688 49),Z6829,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3613,(R Z7538 u64 64),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3716,Z7635,(R u1 Z18 1)⟩,⟨(R Z1091 u87 87),(R (R Z5319 u22 22) u84 84),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u107 Z1827 107),(R Z5781 u112 112),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R Z2759 u22 22),(R Z6855 u64 64),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R Z191 u84 84),Z4096,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u90 Z1283 90),(R (R Z5410 u84 84) u112 112),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u40 Z2057 40),Z6054,(R u40 Z2057 40),(R u40 Z2057 40)⟩,⟨(R Z2892 u104 104),Z7011,(R Z2892 u104 104),(R Z2892 u104 104)⟩⟩,⟨⟨(R u90 Z495 90),Z4553,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1432,(R Z5530 u87 87),Z1432,Z1432⟩,⟨(R Z2294 u112 112),Z6494,(R Z2294 u112 112),(R Z2294 u112 112)⟩,⟨Z3096,(R Z7295 u16 16),Z3096,Z3096⟩⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),(R Z4962 u22 22),(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨(R u63 Z1587 63),Z5683,(R u63 Z1587 63),(R u63 Z1587 63)⟩,⟨(R u113 Z2555 113),(R Z6767 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3397,(R Z7389 u16 16),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3774,Z7670,(R u1 Z37 1)⟩,⟨Z1140,(R (R Z5338 u84 84) u87 87),Z1140,Z1140⟩,⟨(R Z1886 u104 104),Z5804,(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨Z2781,Z6889,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4296 u84 84) u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1344 90),(R Z5446 u22 22),(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6162,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2963,(R Z7063 u16 16),Z2963,Z2963⟩⟩,⟨⟨(R u107 (R u79 Z556 79) 107),(R Z4604 u112 112),(R u107 (R u79 Z556 79) 107),(R u107 (R u79 Z556 79) 107)⟩,⟨Z1467,(R Z5551 u87 87),Z1467,Z1467⟩,⟨(R u45 Z2335 45),Z6582,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 Z3150 109),(R Z7315 u16 16),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z906 u22 22),Z4994,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1653,Z5713,Z1653,Z1653⟩,⟨(R u113 Z2614 113),(R Z6792 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3498,Z7429,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3830,(R Z7747 u64 64),(R u65 Z69 65)⟩,⟨Z1160,(R Z5369 u84 84),Z1160,Z1160⟩,⟨Z1962,(R Z5829 u112 112),Z1962,Z1962⟩,⟨(R Z2834 u127 127),(R Z6924 u16 16),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4352 u22 22) u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1362,(R Z5464 u22 22),Z1362,Z1362⟩,⟨(R u43 Z2214 43),(R (R Z6290 u16 16) u64 64),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2989,Z7108,Z2989,Z2989⟩⟩,⟨⟨Z602,(R Z4676 u112 112),Z602,Z602⟩,⟨(R (R Z1541 u22 22) u26 26),(R Z5573 u87 87),(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨(R u113 Z2506 113),(R Z6715 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3209,(R Z7335 u16 16),Z3209,Z3209⟩⟩,⟨⟨(R Z986 u84 84),Z5013,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1675,(R Z5733 u112 112),Z1675,Z1675⟩,⟨Z2665,Z6811,Z2665,Z2665⟩,⟨Z3561,Z7507,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3874,Z7792,(R u65 Z128 65)⟩,⟨(R u8 Z1220 8),(R Z5388 u84 84),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R Z2022 u47 47),(R Z5863 u112 112),(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨(R u40 Z2859 40),Z6977,(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4408 u87 87),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1404,(R Z5491 u22 22),Z1404,Z1404⟩,⟨(R u43 Z2243 43),Z6418,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z3047 u127 127),(R Z7151 u64 64),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R u78 Z710 78),(R Z4941 u84 84),(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R u78 Z1559 78),Z5661,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u49 Z2523 49),Z6735,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3316 u112 112),(R Z7358 u16 16),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨Z1004,(R Z5037 u112 112),Z1004,Z1004⟩,⟨Z1769,Z5757,Z1769,Z1769⟩,⟨(R u113 Z2708 113),Z6835,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3617,Z7569,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3738,Z7645,(R u65 Z22 65)⟩,⟨Z1124,(R (R Z5324 u22 22) u84 84),Z1124,Z1124⟩,⟨(R u40 Z1850 40),Z5790,(R u40 Z1850 40),(R u40 Z1850 40)⟩,⟨Z2764,Z6860,Z2764,Z2764⟩⟩,⟨⟨(R u1 Z195 1),Z4112,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1292,(R (R Z5419 u22 22) u87 87),Z1292,Z1292⟩,⟨(R u40 (R u8 Z2062 8) 40),Z6074,(R u40 (R u8 Z2062 8) 40),(R u40 (R u8 Z2062 8) 40)⟩,⟨Z2916,Z7028,Z2916,Z2916⟩⟩,⟨⟨(R u90 Z501 90),Z4558,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R Z1437 u26 26),(R Z5535 u87 87),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u109 Z2314 109),Z6518,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3100,(R Z7300 u16 16),Z3100,Z3100⟩⟩,⟨⟨(R u78 Z815 78),(R Z4968 u87 87),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R u79 Z1610 79),Z5694,(R u79 Z1610 79),(R u79 Z1610 79)⟩,⟨Z2574,(R Z6771 u16 16),Z2574,Z2574⟩,⟨Z3418,(R (R Z7394 u16 16) u64 64),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3799,Z7682,(R u1 Z41 1)⟩,⟨Z1145,(R Z5355 u84 84),Z1145,Z1145⟩,⟨(R u109 Z1918 109),(R Z5809 u112 112),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2785,Z6893,Z2785,Z2785⟩⟩,⟨⟨(R u78 Z281 78),(R Z4324 u22 22),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u90 Z1348 90),(R Z5450 u22 22),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2172,Z6198,Z2172,Z2172⟩,⟨(R Z2972 u26 26),Z7069,(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨Z579,Z4624,Z579,Z579⟩,⟨Z1488,(R Z5555 u87 87),Z1488,Z1488⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6598 u64 64),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3167,(R (R Z7319 u16 16) u64 64),Z3167,Z3167⟩⟩,⟨⟨(R Z932 u84 84),Z4998,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1659,Z5718,Z1659,Z1659⟩,⟨Z2628,Z6796,Z2628,Z2628⟩,⟨Z3517,Z7448,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z88,Z3847,(R Z7765 u64 64),Z88⟩,⟨Z1164,(R Z5374 u84 84),Z1164,Z1164⟩,⟨Z1986,Z5835,Z1986,Z1986⟩,⟨(R (R Z2838 u87 87) u127 127),(R Z6930 u16 16),(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨(R u8 Z356 8),(R Z4360 u22 22),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1385,(R (R Z5468 u22 22) u112 112),Z1385,Z1385⟩,⟨(R u107 Z2226 107),Z6350,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2993,Z7113,Z2993,Z2993⟩⟩,⟨⟨Z609,(R Z4694 u112 112),Z609,Z609⟩,⟨Z1547,(R (R Z5578 u87 87) u112 112),Z1547,Z1547⟩,⟨(R u113 Z2510 113),Z6720,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R (R u63 (R Z3235 u47 47) 63) u64 64),(R Z7340 u16 16),(R (R u63 (R Z3235 u47 47) 63) u64 64),(R (R u63 (R Z3235 u47 47) 63) u64 64)⟩⟩,⟨⟨Z992,Z5021,Z992,Z992⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5739,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2675,Z6819,Z2675,Z2675⟩,⟨Z3583,Z7517,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3881,Z7798,(R u8 Z146 8)⟩,⟨(R (R (R Z1248 u72 72) u84 84) u87 87),(R Z5393 u84 84),(R (R (R Z1248 u72 72) u84 84) u87 87),(R (R (R Z1248 u72 72) u84 84) u87 87)⟩,⟨(R (R Z2043 u104 104) u111 111),Z5974,(R (R Z2043 u104 104) u111 111),(R (R Z2043 u104 104) u111 111)⟩,⟨Z2871,Z6982,Z2871,Z2871⟩⟩,⟨⟨(R Z455 u77 77),Z4484,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1410,(R Z5497 u22 22),Z1410,Z1410⟩,⟨(R u43 Z2247 43),Z6438,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3075 u64 64),(R Z7174 u16 16),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u78 (R Z718 u77 77) 78),(R Z4946 u84 84),(R u78 (R Z718 u77 77) 78),(R u78 (R Z718 u77 77) 78)⟩,⟨(R u90 Z1563 90),Z5668,(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R u49 Z2527 49),Z6739,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3324,(R Z7363 u16 16),Z3324,Z3324⟩⟩,⟨⟨Z1008,Z5045,Z1008,Z1008⟩,⟨Z1775,Z5762,Z1775,Z1775⟩,⟨(R u113 Z2718 113),Z6841,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3632,(R Z7577 u64 64),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3760,(R Z7651 u64 64),(R u65 Z26 65)⟩,⟨Z1131,(R (R Z5330 u84 84) u87 87),Z1131,Z1131⟩,⟨Z1867,Z5794,Z1867,Z1867⟩,⟨Z2772,(R Z6877 u64 64),Z2772,Z2772⟩⟩,⟨⟨(R u1 Z206 1),(R Z4266 u84 84),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u90 Z1335 90),(R (R Z5425 u22 22) u87 87),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u40 Z2066 40),Z6110,(R u40 Z2066 40),(R u40 Z2066 40)⟩,⟨(R u113 Z2934 113),(R Z7036 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z512,(R Z4572 u112 112),Z512,Z512⟩,⟨(R u90 Z1443 90),(R Z5539 u87 87),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u109 Z2323 109),Z6542,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3104,(R (R Z7306 u16 16) u64 64),Z3104,Z3104⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4973 u87 87),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1627,(R Z5700 u112 112),Z1627,Z1627⟩,⟨(R u49 Z2579 49),(R Z6777 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3437,Z7401,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3813,(R Z7696 u64 64),(R u1 Z45 1)⟩,⟨Z1150,(R Z5359 u84 84),Z1150,Z1150⟩,⟨(R u109 Z1931 109),Z5817,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u63 Z2796 63),Z6899,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u78 Z291 78),(R Z4332 u22 22),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u90 Z1353 90),(R Z5455 u22 22),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2178,(R Z6238 u16 16),Z2178,Z2178⟩,⟨Z2978,Z7074,Z2978,Z2978⟩⟩,⟨⟨(R Z588 u16 16),(R Z4632 u112 112),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1510,(R Z5560 u87 87),Z1510,Z1510⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),Z6646,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨(R Z3181 u64 64),(R Z7323 u16 16),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z957,Z5004,Z957,Z957⟩,⟨Z1664,Z5722,Z1664,Z1664⟩,⟨Z2648,Z6802,Z2648,Z2648⟩,⟨Z3524,Z7457,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3859,(R Z7775 u64 64),(R u1 Z104 1)⟩,⟨Z1201,(R Z5378 u84 84),Z1201,Z1201⟩,⟨(R Z1990 u104 104),(R Z5844 u112 112),(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨(R u40 Z2843 40),Z6950,(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨(R u40 (R u8 Z363 8) 40),(R Z4378 u87 87),(R u40 (R u8 Z363 8) 40),(R u40 (R u8 Z363 8) 40)⟩,⟨Z1391,(R Z5475 u22 22),Z1391,Z1391⟩,⟨(R u107 Z2232 107),Z6366,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u63 (R u43 Z3011 43) 63),Z7125,(R u63 (R u43 Z3011 43) 63),(R u63 (R u43 Z3011 43) 63)⟩⟩,⟨⟨Z613,(R Z4704 u112 112),Z613,Z613⟩,⟨(R u90 (R u78 Z1551 78) 90),(R Z5584 u87 87),(R u90 (R u78 Z1551 78) 90),(R u90 (R u78 Z1551 78) 90)⟩,⟨(R u113 Z2514 113),Z6726,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3303,(R Z7344 u16 16),Z3303,Z3303⟩⟩,⟨⟨Z996,Z5026,Z996,Z996⟩,⟨Z1731,(R Z5744 u112 112),Z1731,Z1731⟩,⟨(R Z2679 u84 84),Z6824,(R Z2679 u84 84),(R Z2679 u84 84)⟩,⟨Z3599,Z7531,Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3886,(R Z7845 u64 64),(R u8 Z160 8)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u87 87),(R Z5399 u84 84),(R (R (R Z1252 u72 72) u84 84) u87 87),(R (R (R Z1252 u72 72) u84 84) u87 87)⟩,⟨(R Z2048 u111 111),Z5989,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2879,Z6996,Z2879,Z2879⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4514,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1418,(R Z5503 u22 22),Z1418,Z1418⟩,⟨(R u43 Z2251 43),Z6454,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3083,(R Z7184 u16 16),Z3083,Z3083⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R Z4950 u84 84),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨Z1573,Z5673,Z1573,Z1573⟩,⟨(R u49 Z2531 49),Z6746,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3328,(R (R Z7369 u16 16) u64 64),Z3328,Z3328⟩⟩,⟨⟨(R Z1064 u22 22),Z5051,(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1781,Z5766,Z1781,Z1781⟩,⟨(R u113 Z2726 113),Z6846,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3639,(R Z7596 u64 64),Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3707,(R Z7611 u64 64),(R u1 Z8 1)⟩,⟨Z1077,(R (R Z5316 u22 22) u84 84),Z1077,Z1077⟩,⟨(R u107 Z1815 107),Z5775,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2756 u22 22),Z6852,(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z4076,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R Z1278 u26 26),(R Z5406 u84 84),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u40 Z2054 40),Z6022,(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨(R Z2889 u104 104),Z7005,(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨(R u90 Z488 90),(R Z4534 u112 112),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1423,(R (R Z5527 u87 87) u112 112),Z1423,Z1423⟩,⟨(R u107 Z2276 107),Z6482,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3091,(R Z7264 u64 64),Z3091,Z3091⟩⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u111 111),(R Z4957 u22 22),(R (R u79 (R Z772 u77 77) 79) u111 111),(R (R u79 (R Z772 u77 77) 79) u111 111)⟩,⟨(R u63 Z1581 63),Z5680,(R u63 Z1581 63),(R u63 Z1581 63)⟩,⟨(R u113 Z2552 113),(R Z6764 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3378,(R (R Z7376 u16 16) u64 64),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3769,Z7664,(R u65 Z32 65)⟩,⟨Z1136,(R (R (R Z5335 u84 84) u87 87) u112 112),Z1136,Z1136⟩,⟨Z1883,Z5800,Z1883,Z1883⟩,⟨Z2778,(R Z6885 u16 16),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z227 65),(R Z4288 u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1341 90),(R Z5443 u22 22),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6134,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2952,(R Z7057 u16 16),Z2952,Z2952⟩⟩,⟨⟨(R u107 Z548 107),Z4597,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u90 Z1455 90),(R (R Z5546 u87 87) u112 112),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u45 Z2331 45),(R Z6566 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 Z3137 109),(R Z7311 u16 16),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z883,Z4991,Z883,Z883⟩,⟨(R (R Z1649 u16 16) u64 64),Z5710,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2604 113),Z6783,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3493,(R Z7422 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3821,Z7737,(R u65 Z66 65)⟩,⟨Z1155,(R Z5365 u84 84),Z1155,Z1155⟩,⟨(R u40 Z1956 40),Z5825,(R u40 Z1956 40),(R u40 Z1956 40)⟩,⟨Z2810,(R Z6920 u16 16),Z2810,Z2810⟩⟩,⟨⟨(R u8 Z304 8),(R (R Z4349 u22 22) u112 112),(R u8 Z304 8),(R u8 Z304 8)⟩,⟨(R u90 Z1359 90),(R Z5460 u22 22),(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨Z2204,(R Z6274 u16 16),Z2204,Z2204⟩,⟨(R u90 Z2985 90),Z7091,(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨Z593,Z4660,Z593,Z593⟩,⟨Z1519,(R Z5566 u87 87),Z1519,Z1519⟩,⟨(R u49 Z2499 49),(R Z6698 u64 64),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3206,(R Z7332 u16 16),Z3206,Z3206⟩⟩,⟨⟨(R (R Z983 u84 84) u87 87),Z5009,(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1671,Z5728,Z1671,Z1671⟩,⟨Z2659,Z6808,Z2659,Z2659⟩,⟨Z3557,Z7502,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3866,Z7788,(R u65 Z125 65)⟩,⟨(R u8 Z1211 8),(R (R Z5385 u84 84) u112 112),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R Z1995 u104 104),(R Z5855 u112 112),(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨(R u40 Z2852 40),(R Z6970 u64 64),(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),(R (R Z4402 u87 87) u112 112),(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1397,(R (R Z5483 u22 22) u112 112),Z1397,Z1397⟩,⟨(R u107 Z2240 107),Z6406,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3035 107),(R Z7136 u64 64),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u45 Z638 45),(R (R Z4937 u22 22) u84 84),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨(R u90 Z1556 90),(R Z5658 u112 112),(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u113 Z2519 113),(R Z6732 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R (R Z3313 u112 112) u127 127),(R Z7353 u16 16),(R (R Z3313 u112 112) u127 127),(R (R Z3313 u112 112) u127 127)⟩⟩,⟨⟨Z1001,Z5032,Z1001,Z1001⟩,⟨Z1755,Z5754,Z1755,Z1755⟩,⟨(R u49 Z2694 49),Z6830,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3614,(R Z7560 u64 64),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3719,(R Z7642 u64 64),(R u65 Z19 65)⟩,⟨Z1093,(R (R Z5321 u22 22) u84 84),Z1093,Z1093⟩,⟨(R u107 Z1828 107),Z5783,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R Z2760 u22 22),Z6856,(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z4100,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨(R u90 Z1284 90),(R Z5412 u84 84),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u40 (R u8 Z2058 8) 40),Z6058,(R u40 (R u8 Z2058 8) 40),(R u40 (R u8 Z2058 8) 40)⟩,⟨Z2893,(R Z7015 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u78 Z496 78),Z4554,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1433,(R Z5532 u87 87),Z1433,Z1433⟩,⟨(R u45 Z2300 45),Z6498,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3097,(R Z7297 u16 16),Z3097,Z3097⟩⟩,⟨⟨(R u79 (R u78 Z804 78) 79),(R Z4963 u22 22),(R u79 (R u78 Z804 78) 79),(R u79 (R u78 Z804 78) 79)⟩,⟨(R u63 Z1590 63),Z5684,(R u63 Z1590 63),(R u63 Z1590 63)⟩,⟨(R u113 Z2556 113),(R Z6768 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3399,(R Z7390 u16 16),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3793,Z7678,(R u1 Z38 1)⟩,⟨Z1142,(R Z5352 u84 84),Z1142,Z1142⟩,⟨Z1887,Z5805,Z1887,Z1887⟩,⟨Z2782,Z6890,Z2782,Z2782⟩⟩,⟨⟨(R Z244 u77 77),(R Z4298 u84 84),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u90 Z1345 90),(R Z5447 u22 22),(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6182,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2968 u26 26),(R Z7065 u16 16),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u107 (R u79 Z557 79) 107),Z4608,(R u107 (R u79 Z557 79) 107),(R u107 (R u79 Z557 79) 107)⟩,⟨Z1468,(R Z5552 u87 87),Z1468,Z1468⟩,⟨(R u45 Z2337 45),Z6586,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 Z3151 109),(R Z7316 u16 16),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z4995,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1656,Z5714,Z1656,Z1656⟩,⟨(R u113 Z2616 113),Z6793,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3500,Z7431,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3833,Z7750,(R u65 Z70 65)⟩,⟨Z1161,(R Z5370 u84 84),Z1161,Z1161⟩,⟨Z1975,(R Z5830 u112 112),Z1975,Z1975⟩,⟨(R (R Z2835 u87 87) u127 127),(R Z6927 u16 16),(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4357 u22 22),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1365,(R Z5465 u22 22),Z1365,Z1365⟩,⟨(R u43 Z2222 43),Z6298,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u90 Z2990 90),Z7109,(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨Z603,Z4678,Z603,Z603⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),(R Z5574 u87 87),(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨(R u113 Z2507 113),Z6717,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3210,(R Z7336 u16 16),Z3210,Z3210⟩⟩,⟨⟨(R Z988 u87 87),(R Z5016 u112 112),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1677,Z5734,Z1677,Z1677⟩,⟨Z2666,Z6814,Z2666,Z2666⟩,⟨Z3572,Z7508,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3875,(R Z7793 u64 64),(R u65 Z130 65)⟩,⟨(R u8 Z1221 8),(R Z5390 u84 84),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2035,(R Z5864 u112 112),Z2035,Z2035⟩,⟨Z2867,Z6978,Z2867,Z2867⟩⟩,⟨⟨(R u1 Z423 1),(R Z4412 u87 87),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1407,(R Z5492 u22 22),Z1407,Z1407⟩,⟨(R u43 Z2244 43),Z6422,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3052,Z7163,Z3052,Z3052⟩⟩,⟨⟨(R u78 Z711 78),(R Z4942 u84 84),(R u78 Z711 78),(R u78 Z711 78)⟩,⟨Z1560,Z5663,Z1560,Z1560⟩,⟨(R u49 Z2524 49),Z6736,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3318,(R Z7359 u16 16),Z3318,Z3318⟩⟩,⟨⟨Z1005,(R Z5042 u112 112),Z1005,Z1005⟩,⟨Z1770,Z5758,Z1770,Z1770⟩,⟨(R u113 Z2712 113),(R Z6838 u64 64),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3618,Z7570,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,Z7647,(R u65 Z23 65)⟩,⟨Z1125,(R (R Z5325 u22 22) u84 84),Z1125,Z1125⟩,⟨Z1853,(R Z5791 u112 112),Z1853,Z1853⟩,⟨Z2769,Z6861,Z2769,Z2769⟩⟩,⟨⟨(R u1 Z199 1),(R (R Z4254 u22 22) u84 84),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1299,(R (R Z5420 u22 22) u87 87),Z1299,Z1299⟩,⟨(R u40 Z2063 40),Z6086,(R u40 Z2063 40),(R u40 Z2063 40)⟩,⟨(R u113 Z2921 113),Z7029,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z4560,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R Z1439 u26 26),(R Z5536 u87 87),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u109 Z2315 109),Z6526,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3101,(R Z7302 u16 16),Z3101,Z3101⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4970 u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1620 u87 87) u127 127),Z5696,(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨Z2575,(R Z6774 u16 16),Z2575,Z2575⟩,⟨Z3432,(R (R Z7396 u16 16) u64 64),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3800,(R Z7684 u64 64),(R u1 Z42 1)⟩,⟨Z1146,(R Z5356 u84 84),Z1146,Z1146⟩,⟨(R u109 Z1924 109),Z5811,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2786,Z6896,Z2786,Z2786⟩⟩,⟨⟨(R u78 Z282 78),(R Z4329 u22 22),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u90 Z1349 90),(R Z5451 u22 22),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2175,Z6218,Z2175,Z2175⟩,⟨Z2973,Z7070,Z2973,Z2973⟩⟩,⟨⟨Z585,Z4626,Z585,Z585⟩,⟨Z1493,(R Z5556 u87 87),Z1493,Z1493⟩,⟨(R u109 Z2363 109),Z6614,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3176,(R Z7320 u16 16),Z3176,Z3176⟩⟩,⟨⟨Z936,Z4999,Z936,Z936⟩,⟨Z1660,Z5719,Z1660,Z1660⟩,⟨Z2643,Z6797,Z2643,Z2643⟩,⟨Z3519,(R Z7452 u64 64),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3848,(R Z7767 u64 64),(R u1 Z89 1)⟩,⟨Z1165,(R Z5375 u84 84),Z1165,Z1165⟩,⟨Z1987,(R Z5838 u112 112),Z1987,Z1987⟩,⟨(R (R Z2839 u87 87) u127 127),(R (R Z6931 u16 16) u64 64),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R u40 (R u8 Z357 8) 40),(R Z4362 u22 22),(R u40 (R u8 Z357 8) 40),(R u40 (R u8 Z357 8) 40)⟩,⟨Z1387,(R Z5469 u22 22),Z1387,Z1387⟩,⟨(R u107 Z2228 107),Z6354,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2999,Z7114,Z2999,Z2999⟩⟩,⟨⟨Z610,(R Z4696 u112 112),Z610,Z610⟩,⟨(R u78 Z1548 78),(R (R Z5579 u87 87) u112 112),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u113 Z2511 113),Z6721,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R (R u63 (R Z3236 u47 47) 63) u64 64),(R Z7341 u16 16),(R (R u63 (R Z3236 u47 47) 63) u64 64),(R (R u63 (R Z3236 u47 47) 63) u64 64)⟩⟩,⟨⟨Z993,Z5022,Z993,Z993⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5740,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2676 u84 84),Z6820,(R Z2676 u84 84),(R Z2676 u84 84)⟩,⟨Z3585,Z7522,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u8 Z147 8),Z3882,(R Z7829 u64 64),(R u8 Z147 8)⟩,⟨(R (R Z1249 u84 84) u87 87),(R Z5394 u84 84),(R (R Z1249 u84 84) u87 87),(R (R Z1249 u84 84) u87 87)⟩,⟨(R (R Z2044 u104 104) u111 111),Z5978,(R (R Z2044 u104 104) u111 111),(R (R Z2044 u104 104) u111 111)⟩,⟨Z2873,Z6987,Z2873,Z2873⟩⟩,⟨⟨Z459,Z4488,Z459,Z459⟩,⟨Z1411,(R (R Z5499 u22 22) u112 112),Z1411,Z1411⟩,⟨(R u43 Z2248 43),Z6442,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z3077 u64 64),(R Z7176 u16 16),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u78 (R Z719 u77 77) 78),(R (R Z4947 u84 84) u112 112),(R u78 (R Z719 u77 77) 78),(R u78 (R Z719 u77 77) 78)⟩,⟨(R u90 (R u78 Z1564 78) 90),Z5669,(R u90 (R u78 Z1564 78) 90),(R u90 (R u78 Z1564 78) 90)⟩,⟨(R u49 Z2528 49),Z6740,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3325,(R Z7365 u16 16),Z3325,Z3325⟩⟩,⟨⟨Z1009,(R Z5047 u112 112),Z1009,Z1009⟩,⟨Z1778,(R Z5763 u112 112),Z1778,Z1778⟩,⟨(R u113 Z2719 113),Z6843,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3633,Z7583,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3762,Z7653,(R u65 Z27 65)⟩,⟨Z1132,(R (R Z5331 u84 84) u87 87),Z1132,Z1132⟩,⟨Z1873,Z5796,Z1873,Z1873⟩,⟨Z2773,(R Z6880 u64 64),Z2773,Z2773⟩⟩,⟨⟨(R u1 Z211 1),(R Z4267 u84 84),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u90 Z1336 90),(R (R (R Z5426 u22 22) u87 87) u112 112),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u40 (R u8 Z2067 8) 40),Z6118,(R u40 (R u8 Z2067 8) 40),(R u40 (R u8 Z2067 8) 40)⟩,⟨(R u113 Z2937 113),(R Z7053 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u43 Z522 43),Z4576,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1446,(R Z5540 u87 87),Z1446,Z1446⟩,⟨(R u109 Z2325 109),Z6550,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3105,(R Z7307 u16 16),Z3105,Z3105⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4974 u87 87) u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1630,Z5702,Z1630,Z1630⟩,⟨(R u49 Z2588 49),(R (R Z6778 u16 16) u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3439,Z7402,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3814,Z7701,(R u65 Z62 65)⟩,⟨Z1151,(R Z5360 u84 84),Z1151,Z1151⟩,⟨Z1939,(R Z5818 u112 112),Z1939,Z1939⟩,⟨(R u63 Z2801 63),(R Z6900 u64 64),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R u78 Z293 78),(R Z4336 u22 22),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u90 Z1354 90),(R Z5456 u22 22),(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨Z2198,(R Z6242 u16 16),Z2198,Z2198⟩,⟨(R u90 Z2979 90),Z7078,(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨Z589,Z4640,Z589,Z589⟩,⟨(R Z1513 u77 77),(R (R Z5561 u87 87) u112 112),(R Z1513 u77 77),(R Z1513 u77 77)⟩,⟨(R u49 Z2490 49),Z6674,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3182 u64 64),(R Z7324 u16 16),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z958,Z5005,Z958,Z958⟩,⟨Z1665,Z5723,Z1665,Z1665⟩,⟨Z2649,Z6804,Z2649,Z2649⟩,⟨Z3525,Z7458,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3860,Z7777,(R u65 Z115 65)⟩,⟨Z1206,(R Z5379 u84 84),Z1206,Z1206⟩,⟨(R Z1991 u104 104),(R Z5845 u112 112),(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨Z2844,Z6954,Z2844,Z2844⟩⟩,⟨⟨(R u8 Z365 8),(R Z4379 u87 87),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1392,(R (R Z5476 u22 22) u112 112),Z1392,Z1392⟩,⟨(R u107 Z2233 107),Z6374,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u63 (R u43 Z3016 43) 63),(R Z7127 u64 64),(R u63 (R u43 Z3016 43) 63),(R u63 (R u43 Z3016 43) 63)⟩⟩,⟨⟨Z614,Z4710,Z614,Z614⟩,⟨(R u90 Z1552 90),Z5653,(R u90 Z1552 90),(R u90 Z1552 90)⟩,⟨(R u113 Z2515 113),Z6727,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3305,(R Z7345 u16 16),Z3305,Z3305⟩⟩,⟨⟨Z997,Z5027,Z997,Z997⟩,⟨Z1742,(R Z5745 u112 112),Z1742,Z1742⟩,⟨(R Z2680 u84 84),Z6825,(R Z2680 u84 84),(R Z2680 u84 84)⟩,⟨Z3601,Z7534,Z3601,Z3601⟩⟩⟩,⟨⟨⟨Z161,(R Z3954 u112 112),(R Z7847 u64 64),Z161⟩,⟨(R (R Z1253 u72 72) u84 84),(R Z5400 u84 84),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u40 Z2050 40),Z5990,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z2881,Z6997,Z2881,Z2881⟩⟩,⟨⟨(R Z483 u26 26),Z4516,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1419,(R Z5506 u22 22),Z1419,Z1419⟩,⟨(R u43 Z2252 43),Z6458,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3085,(R (R Z7187 u16 16) u64 64),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4952 u22 22) u87 87),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1574,(R Z5675 u112 112),Z1574,Z1574⟩,⟨(R u49 Z2532 49),(R Z6747 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3339,(R Z7372 u16 16),Z3339,Z3339⟩⟩,⟨⟨(R Z1065 u22 22),Z5052,(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1782,(R Z5769 u112 112),Z1782,Z1782⟩,⟨Z2731,(R Z6847 u64 64),Z2731,Z2731⟩,⟨Z3641,Z7600,Z3641,Z3641⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34029 ok34029)
