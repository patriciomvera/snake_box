import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s29541 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3342709) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12819161231) (lf 1117015860944044072) (lf 12819161231) (lf 12819161231)) (node (lf 100948774286038799349235726) (lf 90169080578056) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 131957302051044) (lf 828752495416639524) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 11476770955) (lf 918841536971112478) (lf 11476770955) (lf 11476770955)) (node (lf 9076653869361651925142) (lf 9371954901322555981888) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 680007) (lf 1062937482385784844) (lf 680007) (lf 680007)) (node (lf 16846332147) (lf 7674674290458467172394) (lf 16846332147) (lf 16846332147))) (node (node (lf 2080595979) (lf 13825065000) (lf 2080595979) (lf 2080595979)) (node (lf 12819325087) (lf 1062965520469164052) (lf 12819325087) (lf 12819325087)) (node (lf 761941) (lf 134149814779916) (lf 761941) (lf 761941)) (node (lf 1711434935858593852) (lf 882806686598266936) (lf 1711434935858593852) (lf 1711434935858593852))) (node (node (lf 1035927981061849222) (lf 918821190502776862) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535120437257) (lf 116012436029500) (lf 44535120437257) (lf 44535120437257)) (node (lf 15369543845) (lf 792727003643379754) (lf 15369543845) (lf 15369543845)) (lf 3547567))) (node (node (node (lf 872488965) (lf 3359103) (lf 872488965) (lf 872488965)) (node (lf 7583703081) (lf 7822347328837284118582) (lf 7583703081) (lf 7583703081)) (node (lf 5436465225) (lf 6789194527430081380360) (lf 5436465225) (lf 5436465225)) (node (lf 16175194347) (lf 8707800041680603316260) (lf 16175194347) (lf 16175194347))) (node (node (lf 9961593097067773902854) (lf 918841538850160698) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 34638710399027) (lf 8855446074954330406990) (lf 34638710399027) (lf 34638710399027)) (node (lf 1826967) (lf 8707610877302113878028) (lf 1826967) (lf 1826967)) (node (lf 1117027414004498644) (lf 8560226092389193351210) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 14832377997) (lf 105565599039546) (lf 14832377997) (lf 14832377997)) (node (lf 1441187619047669808) (lf 1004396186398179364) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1843297) (lf 7674638246268285353998) (lf 1843297) (lf 1843297)) (node (lf 3252619) (lf 1044939574134423612) (lf 3252619) (lf 3252619))) (node (node (lf 57727112224777) (lf 7822257243650597011486) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560262142083443769540) (lf 1098994321514725456) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1908841) (lf 1062947379332612146) (lf 1908841) (lf 1908841)) (lf 3408207))) (node (node (node (lf 13221666949) (lf 12483584058) (lf 13221666949) (lf 13221666949)) (node (lf 12416606373) (lf 9371846811632964010042) (lf 12416606373) (lf 12416606373)) (node (lf 132505178595533) (lf 1062924286098374664) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129856946281) (lf 7674638259462424887334) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5436219405) (lf 1117002671837872200) (lf 5436219405) (lf 5436219405)) (node (lf 1126004372998013082) (lf 14966390792) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16711950553) (lf 9002803818478277361676) (lf 16711950553) (lf 16711950553)) (node (lf 66528306077753) (lf 9002839867066505691184) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 88521357582479) (lf 139650862661696) (lf 88521357582479) (lf 88521357582479)) (node (lf 1613893) (lf 14161330214) (lf 1613893) (lf 1613893)) (node (lf 1990885) (lf 9003056021156922195982) (lf 1990885) (lf 1990885)) (node (lf 3490079) (lf 15972810812) (lf 3490079) (lf 3490079))) (node (node (lf 2885984269) (lf 9150666011339979096094) (lf 2885984269) (lf 2885984269)) (node (lf 8634004080183119200394) (lf 6051162634893771505672) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132506789388489) (lf 13154648132) (lf 132506789388489) (lf 132506789388489)) (lf 3375457))) (node (node (node (lf 1122313) (lf 15033983072) (lf 1122313) (lf 1122313)) (node (lf 1499191) (lf 7527172407557188288576) (lf 1499191) (lf 1499191)) (node (lf 1728707) (lf 6272532573176966791180) (lf 1728707) (lf 1728707)) (node (lf 132507192074449) (lf 114360350015526) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1220755) (lf 100066161770526) (lf 1220755) (lf 1220755)) (node (lf 69823216705567) (lf 14966423564) (lf 69823216705567) (lf 69823216705567)) (node (lf 2056413) (lf 1098955282677465100) (lf 2056413) (lf 2056413)) (node (lf 2056315) (lf 8781587024572645507120) (lf 2056315) (lf 2056315))) (node (node (lf 417827) (lf 131955220676686) (lf 417827) (lf 417827)) (node (lf 1630279) (lf 950373882396278832) (lf 1630279) (lf 1630279)) (node (lf 7852597349) (lf 107762072190996) (lf 7852597349) (lf 7852597349)) (node (lf 3227955) (lf 130857453863016) (lf 3227955) (lf 3227955))) (node (node (lf 11879669927) (lf 1116998268757737512) (lf 11879669927) (lf 11879669927)) (node (lf 130306155323589) (lf 666607515668217864) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726091) (lf 8707610890496253411364) (lf 15906726091) (lf 15906726091)) (lf 3162479)))) (node (node (node (node (lf 1335429) (lf 3424633) (lf 1335429) (lf 1335429)) (node (lf 1071961176731369638) (lf 7084387493895012302902) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 131405666967695) (lf 747672308961034248) (lf 131405666967695) (lf 131405666967695)) (node (lf 131957302001868) (lf 101166076067876) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 13624500363) (lf 1116999920575774750) (lf 13624500363) (lf 13624500363)) (node (lf 1515577) (lf 9150503904843137646664) (lf 1515577) (lf 1515577)) (node (lf 974871) (lf 6493992581253686394892) (lf 974871) (lf 974871)) (node (lf 2007157) (lf 855777391849996330) (lf 2007157) (lf 2007157))) (node (node (lf 1269899) (lf 16643981352) (lf 1269899) (lf 1269899)) (node (lf 17114325175) (lf 122606956314666) (lf 17114325175) (lf 17114325175)) (node (lf 1843421) (lf 10738581518) (lf 1843421) (lf 1843421)) (node (lf 14093884496544902398014) (lf 1071957873766400056) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 57727112241189) (lf 1116979577059868702) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135164195684672269221896) (lf 129757338239036) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7047274567) (lf 1062942981286101034) (lf 7047274567) (lf 7047274567)) (lf 3260741))) (node (node (node (lf 4630618117) (lf 3473791) (lf 4630618117) (lf 4630618117)) (node (lf 1466419) (lf 8265096208204882935862) (lf 1466419) (lf 1466419)) (node (lf 53331750395977) (lf 8560081958509419560968) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203907735759) (lf 8781713118765142343716) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10671480967) (lf 900827140743299136) (lf 10671480967) (lf 10671480967)) (node (lf 94905178124558541550665754) (lf 9150666047623862812768) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9076798002143725928598) (lf 765688906493804556) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8523800631) (lf 127554758180906) (lf 8523800631) (lf 8523800631))) (node (node (lf 120957017735316) (lf 116560715481146) (lf 120957017735316) (lf 120957017735316)) (node (lf 106115691323553) (lf 122606552842276) (lf 106115691323553) (lf 106115691323553)) (node (lf 1585320401457348688) (lf 8707691943194918322190) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3326211) (lf 936856480001851452) (lf 3326211) (lf 3326211))) (node (node (lf 57728185999369) (lf 9371810767442782191646) (lf 57728185999369) (lf 57728185999369)) (node (lf 8560262142083443769480) (lf 1099005866588143720) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 66528037642313) (lf 1044936279357980728) (lf 66528037642313) (lf 66528037642313)) (lf 3375445))) (node (node (node (lf 2617319431) (lf 13087801408) (lf 2617319431) (lf 2617319431)) (node (lf 16443138213) (lf 8265069188806141919290) (lf 16443138213) (lf 16443138213)) (node (lf 123709085556937) (lf 7674701293364533772296) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856913457) (lf 96768163708966) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1225023082331226124) (lf 1117004870861127756) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 4362575931) (lf 1004392886252634124) (lf 4362575931) (lf 4362575931)) (node (lf 1007709) (lf 828739301277106188) (lf 1007709) (lf 1007709)) (node (lf 13872496543862660726840) (lf 1044931877553012784) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 8191210140627843104918) (lf 123158724870216) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 97926681115941660810297348) (lf 122606955495466) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990887) (lf 1062937482922655764) (lf 1990887) (lf 1990887)) (node (lf 3326245) (lf 114362363281476) (lf 3326245) (lf 3326245))) (node (node (lf 7315218445) (lf 1144014369366392872) (lf 7315218445) (lf 7315218445)) (node (lf 59928820162629) (lf 7010393326728413020168) (lf 59928820162629) (lf 59928820162629)) (node (lf 1117024664621465828) (lf 15570567272) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3490145))) (node (node (node (lf 9195012228) (lf 16107724912) (lf 9195012228) (lf 9195012228)) (node (lf 34638307680295) (lf 8855337980866691924032) (lf 34638307680295) (lf 34638307680295)) (node (lf 64327135043605) (lf 7010402336126691033100) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507057856689) (lf 134151559610406) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1237015) (lf 112160789856286) (lf 1237015) (lf 1237015)) (node (lf 12953575611) (lf 1004396184921784334) (lf 12953575611) (lf 12953575611)) (node (lf 1728715) (lf 104463000387596) (lf 1728715) (lf 1728715)) (node (lf 1007675) (lf 9003056039848619868208) (lf 1007675) (lf 1007675))) (node (node (lf 1466531) (lf 131955623329876) (lf 1466531) (lf 1466531)) (node (lf 98531217785703672605851654) (lf 1062965522348212272) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693605) (lf 792723705108496420) (lf 7315693605) (lf 7315693605)) (node (lf 3359031) (lf 134156391448686) (lf 3359031) (lf 3359031))) (node (node (lf 12819243175) (lf 1008916274136809512) (lf 12819243175) (lf 12819243175)) (node (lf 121509793800333) (lf 792721504474628104) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943787) (lf 765702100633337892) (lf 16040943787) (lf 16040943787)) (lf 3309935)))) (node (node (node (node (lf 1335431) (lf 3219847) (lf 1335431) (lf 1335431)) (node (lf 1450033) (lf 9371783759039157452854) (lf 1450033) (lf 1450033)) (node (lf 8781650092566125265038) (lf 6494019600652427411464) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 69826572574799) (lf 1044925280483246116) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 5167489029) (lf 131954482479144) (lf 5167489029) (lf 5167489029)) (node (lf 66524816023593) (lf 8855446071655795523656) (lf 66524816023593) (lf 66524816023593)) (node (lf 1777863) (lf 7674584201973245181964) (lf 1777863) (lf 1777863)) (node (lf 8121131093) (lf 1062942977796046890) (lf 8121131093) (lf 8121131093))) (node (node (lf 12550660251) (lf 109963377180726) (lf 12550660251) (lf 12550660251)) (node (lf 1581121) (lf 14161281084) (lf 1581121) (lf 1581121)) (node (lf 794719) (lf 90169483231246) (lf 794719) (lf 794719)) (node (lf 140204578824383) (lf 114361557975096) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 31338833174537) (lf 7379517371482252951582) (lf 31338833174537) (lf 31338833174537)) (node (lf 114912455614601) (lf 778300) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577798375) (lf 828759099197292592) (lf 16577798375) (lf 16577798375)) (lf 3424585))) (node (node (node (lf 9463472261) (lf 13087522846) (lf 9463472261) (lf 9463472261)) (node (lf 12550856883) (lf 9150593966940080570422) (lf 12550856883) (lf 12550856883)) (node (lf 6510223437) (lf 828737102253850632) (lf 6510223437) (lf 6510223437)) (node (lf 17114718443) (lf 6494019617145101828134) (lf 17114718443) (lf 17114718443))) (node (node (lf 1006739465) (lf 1080971125838446656) (lf 1006739465) (lf 1006739465)) (node (lf 138001528610995) (lf 1004393985495842824) (lf 138001528610995) (lf 138001528610995)) (node (lf 8120901717) (lf 8707628891700623392780) (lf 8120901717) (lf 8120901717)) (node (lf 16712130743) (lf 134151828045866) (lf 16712130743) (lf 16712130743))) (node (node (lf 1302559) (lf 139650460008506) (lf 1302559) (lf 1302559)) (node (lf 106115624272032) (lf 1062972118612672548) (lf 106115624272032) (lf 106115624272032)) (node (lf 8302034753247350751392) (lf 1044913185855340558) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3408145) (lf 1062963868517138492) (lf 3408145) (lf 3408145))) (node (node (lf 12550758539) (lf 8855337962174994251806) (lf 12550758539) (lf 12550758539)) (node (lf 7181295691) (lf 1099008065611399276) (lf 7181295691) (lf 7181295691)) (node (lf 108807751488355205487820872) (lf 114359947362364) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3490133))) (node (node (node (lf 11208302727) (lf 13691543628) (lf 11208302727) (lf 11208302727)) (node (lf 16443187349) (lf 8855392020763685584954) (lf 16443187349) (lf 16443187349)) (node (lf 1008921229322191048) (lf 114358336749576) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 62129722499121) (lf 8707691956389057855526) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10134659219) (lf 1117009268907638868) (lf 10134659219) (lf 10134659219)) (node (lf 35738356244535) (lf 1004399483322499084) (lf 35738356244535) (lf 35738356244535)) (node (lf 679963) (lf 8707691942095406694412) (lf 679963) (lf 679963)) (node (lf 136905641238713) (lf 11811651632) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12953329823) (lf 113263388508236) (lf 12953329823) (lf 12953329823)) (node (lf 117111478853765) (lf 1062972119015325738) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925315) (lf 765693304540315668) (lf 1925315) (lf 1925315)) (node (lf 3260711) (lf 8781695128555888640080) (lf 3260711) (lf 3260711))) (node (node (lf 4094042125) (lf 954865381221548072) (lf 4094042125) (lf 4094042125)) (node (lf 100344827939109294114947140) (lf 76974940848136) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1117024664621449416) (lf 15973220462) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3195235))) (node (node (node (lf 13422895238) (lf 16644595832) (lf 13422895238) (lf 13422895238)) (node (lf 93696104730988573316399126) (lf 8265060184905422045248) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9003002018649834406084) (lf 666609714691473420) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1085498367919587504) (lf 7674638261661448142890) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10671546515) (lf 131951999451166) (lf 10671546515) (lf 10671546515)) (node (lf 106115691372703) (lf 1062965520066510862) (lf 106115691372703) (lf 106115691372703)) (node (lf 1663131) (lf 8560226075896518934540) (lf 1663131) (lf 1663131)) (node (lf 17114816699) (lf 129754184122416) (lf 17114816699) (lf 17114816699))) (node (node (lf 15369281669) (lf 136354475212896) (lf 15369281669) (lf 15369281669)) (node (lf 15503843527) (lf 14161412144) (lf 15503843527) (lf 15503843527)) (node (lf 16443580645) (lf 936838893184614436) (lf 16443580645) (lf 16443580645)) (lf 3359035)) (node (node (lf 16040583345) (lf 1117004865827602472) (lf 16040583345) (lf 16040583345)) (node (lf 8117504253868195217548) (lf 10738532360) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941613) (lf 8707628904894762926116) (lf 1941613) (lf 1941613)) (lf 3441009)))) (node (node (node (node (lf 1597579) (lf 3441021) (lf 1597579) (lf 1597579)) (node (lf 532529) (lf 7527172402059630149686) (lf 532529) (lf 532529)) (node (lf 53331750412365) (lf 7674611221371986198536) (lf 53331750412365) (lf 53331750412365)) (node (lf 13503521126143666995278) (lf 8707718976887310499876) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 112159649513604) (lf 1008913531129298998) (lf 112159649513604) (lf 112159649513604)) (node (lf 136902151184567) (lf 8855365009061525962828) (lf 136902151184567) (lf 136902151184567)) (node (lf 2023635) (lf 90169349013516) (lf 2023635) (lf 2023635)) (node (lf 16443662549) (lf 104465013653546) (lf 16443662549) (lf 16443662549))) (node (node (lf 10805797005) (lf 123157516910646) (lf 10805797005) (lf 10805797005)) (node (lf 35738222010417) (lf 1310803) (lf 35738222010417) (lf 35738222010417)) (node (lf 1843423) (lf 7674611224670521081870) (lf 1843423) (lf 1843423)) (node (lf 1148553160883421374) (lf 130854232637496) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 26940786647049) (lf 8855256897381701435422) (lf 26940786647049) (lf 26940786647049)) (node (lf 128106595131529) (lf 14966833214) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911015) (lf 1044931881311469616) (lf 16040911015) (lf 16040911015)) (lf 3457357))) (node (node (node (lf 10000375941) (lf 12215148598) (lf 10000375941) (lf 10000375941)) (node (lf 16308986035) (lf 7600923351756606799930) (lf 16308986035) (lf 16308986035)) (node (lf 7583965257) (lf 855758700152324104) (lf 7583965257) (lf 7583965257)) (node (lf 16040911055) (lf 93469628776486) (lf 16040911055) (lf 16040911055))) (node (node (lf 5435940873) (lf 918844288233209928) (lf 5435940873) (lf 5435940873)) (node (lf 138001260109995) (lf 1044957718224109576) (lf 138001260109995) (lf 138001260109995)) (node (lf 15101272277) (lf 7674638245168773726220) (lf 15101272277) (lf 15101272277)) (node (lf 17114783927) (lf 828759092486406192) (lf 17114783927) (lf 17114783927))) (node (node (lf 10551960982613777399830) (lf 116561118134336) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 581699) (lf 116009617293350) (lf 581699) (lf 581699)) (node (lf 876645) (lf 104463134605326) (lf 876645) (lf 876645)) (node (lf 3359007) (lf 15570108476) (lf 3359007) (lf 3359007))) (node (node (lf 4094042155) (lf 9371873817837565493278) (lf 4094042155) (lf 4094042155)) (node (lf 13758980235) (lf 16376291444) (lf 13758980235) (lf 13758980235)) (node (lf 136905372803303) (lf 1310780) (lf 136905372803303) (lf 136905372803303)) (lf 3359067))) (node (node (node (lf 13355835527) (lf 13825065027) (lf 13355835527) (lf 13355835527)) (node (lf 134152768077972) (lf 9371954898024021098554) (lf 134152768077972) (lf 134152768077972)) (node (lf 1080987069898653896) (lf 130851011411976) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 13577312604388730732592) (lf 1098969576328626214) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1220629) (lf 1144037463741677664) (lf 1220629) (lf 1220629)) (node (lf 69823350956087) (lf 122604942229516) (lf 69823350956087) (lf 69823350956087)) (node (lf 104576584825608356753915930) (lf 936825693676208140) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1121531563521802424) (lf 8560172052492199690288) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 123158188531870) (lf 136353133035596) (lf 123158188531870) (lf 123158188531870)) (node (lf 7822338331541218279556) (lf 116010288382000) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1597603) (lf 855765297222090772) (lf 1597603) (lf 1597603)) (node (lf 3244331) (lf 130855843250256) (lf 3244331) (lf 3244331))) (node (node (lf 7315365925) (lf 927847081589604392) (lf 7315365925) (lf 7315365925)) (node (lf 100344827939109294114897932) (lf 639585917903945736) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449960523) (lf 6789149506826970382372) (lf 7449960523) (lf 7449960523)) (lf 3178857))) (node (node (node (lf 2885787659) (lf 17047249022) (lf 2885787659) (lf 2885787659)) (node (lf 135802505339063) (lf 8855365002464456196160) (lf 135802505339063) (lf 135802505339063)) (node (lf 9003002017000365523092) (lf 828750301762093068) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1085497268139327664) (lf 96768432144426) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 12282159239) (lf 12482723880) (lf 12282159239) (lf 12282159239)) (node (lf 140200686117023) (lf 14966439950) (lf 140200686117023) (lf 140200686117023)) (node (lf 6510321749) (lf 127552744914956) (lf 6510321749) (lf 6510321749)) (node (lf 7852630077) (lf 11945869362) (lf 7852630077) (lf 7852630077))) (node (node (lf 10847144912192639614982) (lf 139654620758136) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1646665) (lf 116010825252920) (lf 1646665) (lf 1646665)) (node (lf 15906676933) (lf 792724804620124198) (lf 15906676933) (lf 15906676933)) (lf 3408193)) (node (node (lf 16040419495) (lf 1117005965339246632) (lf 16040419495) (lf 16040419495)) (node (lf 8707854109071898083468) (lf 6789140484234552836104) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 893005) (lf 7674638258362913259556) (lf 893005) (lf 893005)) (lf 3391859))))) (node (node (node (node (node (lf 1106053) (lf 3252619) (lf 1106053) (lf 1106053)) (node (lf 16040583335) (lf 1144037459110920232) (lf 16040583335) (lf 16040583335)) (node (lf 100949364644900102929465358) (lf 6272640657369000624136) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1080994218402152652) (lf 7674674287159932289060) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 13624254603) (lf 954870333990141982) (lf 13624254603) (lf 13624254603)) (node (lf 9076626847213796245654) (lf 7600977402648716738632) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 679959) (lf 10738565132) (lf 679959) (lf 679959)) (node (lf 16443662515) (lf 8560118005998136262698) (lf 16443662515) (lf 16443662515))) (node (node (lf 3959676955) (lf 14227767336) (lf 3959676955) (lf 3959676955)) (node (lf 17114325179) (lf 116009483894820) (lf 17114325179) (lf 17114325179)) (node (lf 761933) (lf 792721504877281294) (lf 761933) (lf 761933)) (node (lf 1711431637323710524) (lf 936849882932019256) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 26940786663461) (lf 927828389891735582) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729259970569) (lf 127557509644348) (lf 57729259970569) (lf 57729259970569)) (node (lf 9003074085041038983332) (lf 93469226270762) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3178821))) (node (node (node (lf 2483101701) (lf 3383707) (lf 2483101701) (lf 2483101701)) (node (lf 7583834161) (lf 8265069186607118663734) (lf 7583834161) (lf 7583834161)) (node (lf 62128917192783) (lf 792708305234821128) (lf 62128917192783) (lf 62128917192783)) (node (lf 140203907735783) (lf 114360215797796) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10671480971) (lf 1080971125435793466) (lf 10671480971) (lf 10671480971)) (node (lf 34638710399019) (lf 9371954909019137376334) (lf 34638710399019) (lf 34638710399019)) (node (lf 2023623) (lf 91268860657676) (lf 2023623) (lf 2023623)) (node (lf 2023543) (lf 8707800044979138199594) (lf 2023543) (lf 2023543))) (node (node (lf 14832279693) (lf 109963645616186) (lf 14832279693) (lf 14832279693)) (node (lf 1441187618913452080) (lf 950356289404665892) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 12986944728738600517712) (lf 96766553096206) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3285391) (lf 1062953972912341052) (lf 3285391) (lf 3285391))) (node (node (lf 31339370061833) (lf 8264979101420431556638) (lf 31339370061833) (lf 31339370061833)) (node (lf 7969930299079227113608) (lf 14966980688) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66528037642343) (lf 11946688562) (lf 66528037642343) (lf 66528037642343)) (lf 3440975))) (node (node (node (lf 13221798021) (lf 12482797626) (lf 13221798021) (lf 13221798021)) (node (lf 12416606357) (lf 8265060181606887161914) (lf 12416606357) (lf 12416606357)) (node (lf 123709085573321) (lf 1071931485487333384) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856946257) (lf 8560081975002093977638) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 5436219401) (lf 954875284275494988) (lf 5436219401) (lf 5436219401)) (node (lf 1126002723126591642) (lf 1004380791624548364) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16711885001) (lf 96766418878476) (lf 16711885001) (lf 16711885001)) (node (lf 13872496543863466164312) (lf 855780690384879664) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 105014166282391) (lf 112163608428616) (lf 105014166282391) (lf 105014166282391)) (node (lf 46734412161093) (lf 14966636582) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876163) (lf 129751902421006) (lf 1876163) (lf 1876163)) (node (lf 3522847) (lf 16375513148) (lf 3522847) (lf 3522847))) (node (node (lf 7315218469) (lf 927841584031383592) (lf 7315218469) (lf 7315218469)) (node (lf 1679437) (lf 6493884492663606050824) (lf 1679437) (lf 1679437)) (node (lf 136904835899593) (lf 1062963872007028816) (lf 136904835899593) (lf 136904835899593)) (lf 3408225))) (node (node (node (lf 4899020807) (lf 16107044899) (lf 4899020807) (lf 4899020807)) (node (lf 34638441930803) (lf 7600959383852160712768) (lf 34638441930803) (lf 34638441930803)) (node (lf 1990867) (lf 6493893502061884063756) (lf 1990867) (lf 1990867)) (node (lf 132507192074417) (lf 8707908129171172032550) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1220741) (lf 102265185058846) (lf 1220741) (lf 1220741)) (node (lf 69823216672799) (lf 122606285078542) (lf 69823216672799) (lf 69823216672799)) (node (lf 1810587) (lf 9395732492) (lf 1810587) (lf 1810587)) (node (lf 1040507) (lf 114361021104176) (lf 1040507) (lf 1040507))) (node (node (lf 1351843) (lf 136353267253326) (lf 1351843) (lf 1351843)) (node (lf 5302198343) (lf 1004417077924724784) (lf 5302198343) (lf 5302198343)) (node (lf 7047258181) (lf 129752305074196) (lf 7047258181) (lf 7047258181)) (node (lf 3277107) (lf 134155988795496) (lf 3277107) (lf 3277107))) (node (node (lf 12819243179) (lf 1144019866924613672) (lf 12819243179) (lf 12819243179)) (node (lf 114912724033677) (lf 81372987424776) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726059) (lf 91270471270436) (lf 15906726059) (lf 15906726059)) (lf 3211631)))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 1597573) (lf 1597573)) (node (lf 1071953479747289230) (lf 7600896327959819272246) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 8781650092566125297862) (lf 8560036922513145774088) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1957999) (lf 855774093315112996) (lf 1957999) (lf 1957999))) (node (node (lf 7453250302387237781643) (lf 1144021518340046878) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 35737953558569) (lf 8855365006862502707272) (lf 35737953558569) (lf 35737953558569)) (node (lf 103367511432038938879508502) (lf 6789140486433576091660) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8121131123) (lf 882798990016872490) (lf 8121131123) (lf 8121131123))) (node (node (lf 1532059) (lf 17046683688) (lf 1532059) (lf 1532059)) (node (lf 140200551833759) (lf 116010289201200) (lf 140200551833759) (lf 140200551833759)) (node (lf 14832804045) (lf 6272631653468280750094) (lf 14832804045) (lf 14832804045)) (node (lf 14093884496544365527102) (lf 12348522552) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 31339370061863) (lf 1144001175226744862) (lf 31339370061863) (lf 31339370061863)) (node (lf 99135754527527676485877768) (lf 134154579509308) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7047274535) (lf 1098971778305130538) (lf 7047274535) (lf 7047274535)) (lf 3293509))) (node (node (node (lf 2483200005) (lf 3506559) (lf 2483200005) (lf 2483200005)) (node (lf 11289668611578869858322) (lf 9150539923744552026166) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 62127843418185) (lf 8707655911099364409352) (lf 62127843418185) (lf 62127843418185)) (node (lf 17114734831) (lf 129753378816036) (lf 17114734831) (lf 17114734831))) (node (node (lf 13892706439) (lf 918841539252813888) (lf 13892706439) (lf 13892706439)) (node (lf 94905178115550791936065562) (lf 9372063005305799114848) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1777753) (lf 7010528436916257636364) (lf 1777753) (lf 1777753)) (node (lf 16712130803) (lf 9003074050948594499626) (lf 16712130803) (lf 16712130803))) (node (node (lf 120957017735308) (lf 123157785346106) (lf 120957017735308) (lf 120957017735308)) (node (lf 106115288670369) (lf 1044951123033391140) (lf 106115288670369) (lf 106115288670369)) (node (lf 1585320401457315920) (lf 101164599672846) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3350935) (lf 1044942872669356092) (lf 3350935) (lf 3350935))) (node (node (lf 1400875) (lf 7527172388865490616350) (lf 1400875) (lf 1400875)) (node (lf 8560262142083443753096) (lf 15570985064) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 66528037642281) (lf 1062950677867495480) (lf 66528037642281) (lf 66528037642281)) (lf 3391829))) (node (node (node (lf 2617368583) (lf 13422362659) (lf 2617368583) (lf 2617368583)) (node (lf 16443138197) (lf 8855364999165921312826) (lf 16443138197) (lf 16443138197)) (node (lf 132505178579145) (lf 8707718961494147710984) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856716849) (lf 828753594928267302) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1225023082331226120) (lf 1144026468625399884) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 499771) (lf 950350790235832332) (lf 499771) (lf 499771)) (node (lf 761883) (lf 7231952416195958210572) (lf 761883) (lf 761883)) (node (lf 13872496542763149099064) (lf 1062946276330930224) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 8191210140627843104910) (lf 131954818023496) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 97926681115943859833552900) (lf 1004417077522071594) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892547) (lf 10738630676) (lf 1892547) (lf 1892547)) (node (lf 3162407) (lf 8781713136357328388164) (lf 3162407) (lf 3162407))) (node (node (lf 4094042149) (lf 864793387331960872) (lf 4094042149) (lf 4094042149)) (node (lf 44535388872717) (lf 7674476113383164837896) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080992019110461640) (lf 1071986464424575084) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3514795))) (node (node (node (lf 109960357789828) (lf 16643981347) (lf 109960357789828) (lf 109960357789828)) (node (lf 34638307581975) (lf 9150485886046581620800) (lf 34638307581975) (lf 34638307581975)) (node (lf 102762974726248130400632900) (lf 7674485122781442850828) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507057660081) (lf 6789194546121779052586) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 2080563219) (lf 113260301500446) (lf 2080563219) (lf 2080563219)) (node (lf 106115691405471) (lf 1004403881503293454) (lf 106115691405471) (lf 106115691405471)) (node (lf 2056403) (lf 7674728317161321299980) (lf 2056403) (lf 2056403)) (node (lf 8523833403) (lf 127555160834096) (lf 8523833403) (lf 8523833403))) (node (node (lf 1351717) (lf 136353669906516) (lf 1351717) (lf 1351717)) (node (lf 13893181639) (lf 1062972119417978928) (lf 13893181639) (lf 13893181639)) (node (lf 7852564549) (lf 828752502127525924) (lf 7852564549) (lf 7852564549)) (lf 3424567)) (node (node (lf 11879637135) (lf 1144024264971190312) (lf 11879637135) (lf 11879637135)) (node (lf 130305886822541) (lf 828750301493657608) (lf 130305886822541) (lf 130305886822541)) (node (lf 16846250155) (lf 7010528450110397169700) (lf 16846250155) (lf 16846250155)) (lf 3342703)))) (node (node (node (node (lf 1597575) (lf 3375485) (lf 1597575) (lf 1597575)) (node (lf 4362477609) (lf 7600923349557583544374) (lf 4362477609) (lf 4362477609)) (node (lf 8781650092016033906830) (lf 6789167505832317108232) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 69826438291535) (lf 1062939679261163556) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 630797) (lf 136352529055784) (lf 630797) (lf 630797)) (node (lf 1405158271937331240) (lf 9150593976835685220424) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 2023641) (lf 8560027917512914272268) (lf 2023641) (lf 2023641)) (node (lf 7852564565) (lf 1098971775351881770) (lf 7852564565) (lf 7852564565))) (node (node (lf 12550627475) (lf 112162400469046) (lf 12550627475) (lf 12550627475)) (node (lf 35738356260921) (lf 14966587452) (lf 35738356260921) (lf 35738356260921)) (node (lf 778319) (lf 747675607495917582) (lf 778319) (lf 778319)) (node (lf 1148555360443678942) (lf 127555697705016) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 57728185999399) (lf 7600878300367170224158) (lf 57728185999399) (lf 57728185999399)) (node (lf 128106595147913) (lf 1826876) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257863) (lf 96767761154096) (lf 15638257863) (lf 15638257863)) (lf 3490121))) (node (node (node (lf 10000343173) (lf 1335336) (lf 10000343173) (lf 10000343173)) (node (lf 12282388627) (lf 9371954895824997842998) (lf 12282388627) (lf 12282388627)) (node (lf 7583965261) (lf 8560117987306438590472) (lf 7583965261) (lf 7583965261)) (node (lf 16040943823) (lf 765703200144965670) (lf 16040943823) (lf 16040943823))) (node (node (lf 3288457229) (lf 1116999922857476160) (lf 3288457229) (lf 3288457229)) (node (lf 105015911211163) (lf 1004396184519131144) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510288969) (lf 93467883945996) (lf 6510288969) (lf 6510288969)) (node (lf 17114783987) (lf 801737494722134064) (lf 17114783987) (lf 17114783987))) (node (node (lf 34636696870935) (lf 109964048269376) (lf 34636696870935) (lf 34636696870935)) (node (lf 106115624206496) (lf 14161313828) (lf 106115624206496) (lf 106115624206496)) (node (lf 1013431976714764448) (lf 1062927584633257998) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3522833) (lf 1098992666072973372) (lf 3522833) (lf 3522833))) (node (node (lf 15772115115) (lf 9150485867354883948574) (lf 15772115115) (lf 15772115115)) (node (lf 5302214667) (lf 15839420524) (lf 5302214667) (lf 5302214667)) (node (lf 108807751488355205487820840) (lf 127554087092284) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3359063))) (node (node (node (lf 13355786375) (lf 13691805772) (lf 13355786375) (lf 13355786375)) (node (lf 16443023509) (lf 9150539925943575281722) (lf 16443023509) (lf 16443023509)) (node (lf 1080978823360118984) (lf 8707908112678497615880) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 62129454063665) (lf 101166210285606) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12013707411) (lf 1144030866671910996) (lf 12013707411) (lf 12013707411)) (node (lf 35738356244511) (lf 950357387305697292) (lf 35738356244511) (lf 35738356244511)) (node (lf 1007691) (lf 101164465455116) (lf 1007691) (lf 1007691)) (node (lf 136904835801273) (lf 8707718983484380266544) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 15100813471) (lf 116561923440716) (lf 15100813471) (lf 15100813471)) (node (lf 125908377247941) (lf 1071979318270083114) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925283) (lf 792714902304587796) (lf 1925283) (lf 1925283)) (node (lf 3309863) (lf 127557308317776) (lf 3309863) (lf 3309863))) (node (node (lf 7315365937) (lf 1144016568389681192) (lf 7315365937) (lf 7315365937)) (node (lf 100344237589254090412032012) (lf 720654014831771656) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1925227) (lf 16375873652) (lf 1925227) (lf 1925227)) (lf 3228003))) (node (node (node (lf 13422895236) (lf 17046683683) (lf 13422895236) (lf 13422895236)) (node (lf 101717107957927) (lf 9150503900445091135552) (lf 101717107957927) (lf 101717107957927)) (node (lf 8117540287063797563540) (lf 738678309214519308) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8892402629997261095088) (lf 8560081977201117233194) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12282159251) (lf 136350046027806) (lf 12282159251) (lf 12282159251)) (node (lf 140200686117047) (lf 1062972117136277518) (lf 140200686117047) (lf 140200686117047)) (node (lf 2056347) (lf 8707800028486463782924) (lf 2056347) (lf 2056347)) (node (lf 16846315707) (lf 130853695766576) (lf 16846315707) (lf 16846315707))) (node (node (lf 125355399856260) (lf 139653010145376) (lf 125355399856260) (lf 125355399856260)) (node (lf 13893165191) (lf 14966718512) (lf 13893165191) (lf 13893165191)) (node (lf 15638241477) (lf 1044925284241702948) (lf 15638241477) (lf 15638241477)) (lf 3244351)) (node (node (lf 16040468623) (lf 1144026463994478632) (lf 16040468623) (lf 16040468623)) (node (lf 8707800064226900869260) (lf 6125057697579801018376) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584194637) (lf 93469494558756) (lf 7584194637) (lf 7584194637)) (lf 3457393)))) (node (node (node (node (lf 1335443) (lf 3473789) (lf 1335443) (lf 1335443)) (node (lf 7583834161) (lf 8855337975369133785142) (lf 7583834161) (lf 7583834161)) (node (lf 5436465229) (lf 8560054936911655288840) (lf 5436465229) (lf 5436465229)) (node (lf 13503584176538450182222) (lf 104464611000356) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1171471) (lf 1080971125167358006) (lf 1171471) (lf 1171471)) (node (lf 16711688377) (lf 8855446073854818779212) (lf 16711688377) (lf 16711688377)) (node (lf 1728663) (lf 6272640659568023879692) (lf 1728663) (lf 1728663)) (node (lf 16712114405) (lf 7674728333653995716650) (lf 16712114405) (lf 16712114405))) (node (node (lf 10403094669) (lf 131953610063926) (lf 10403094669) (lf 10403094669)) (node (lf 11806208975238779568176) (lf 1826976) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1827023) (lf 8560054940210190172174) (lf 1827023) (lf 1827023)) (node (lf 9408965512754617893054) (lf 134152767569976) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 57727649128485) (lf 9371765731446508404766) (lf 57727649128485) (lf 57727649128485)) (node (lf 119311039013001) (lf 1062965523690389572) (lf 119311039013001) (lf 119311039013001)) (node (lf 16577781927) (lf 1062946279820984368) (lf 16577781927) (lf 16577781927)) (lf 3490125))) (node (node (node (lf 11074117765) (lf 12214362166) (lf 11074117765) (lf 11074117765)) (node (lf 102816619585683) (lf 8265006138411358617658) (lf 102816619585683) (lf 102816619585683)) (node (lf 7584096337) (lf 882780298319200264) (lf 7584096337) (lf 7584096337)) (node (lf 17114718415) (lf 6567833615037838524454) (lf 17114718415) (lf 17114718415))) (node (node (lf 5436219407) (lf 954873085252239432) (lf 5436219407) (lf 5436219407)) (node (lf 855786745484361882) (lf 1062965519663857672) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14564368585) (lf 8560081960708442816524) (lf 14564368585) (lf 14564368585)) (node (lf 16577781943) (lf 7674674293757002055728) (lf 16577781943) (lf 16577781943))) (node (node (lf 10551960982613777399822) (lf 123158187999296) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1614019) (lf 122606687060006) (lf 1614019) (lf 1614019)) (node (lf 106994141370981130044981282) (lf 8707800029585975410702) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408159) (lf 1071986461069115452) (lf 3408159) (lf 3408159))) (node (node (lf 3288686605) (lf 9371900839435329765406) (lf 3288686605) (lf 3288686605)) (node (lf 15772278987) (lf 16376389748) (lf 15772278987) (lf 15772278987)) (node (lf 132506789404873) (lf 1044939577892864062) (lf 132506789404873) (lf 132506789404873)) (lf 3391835))) (node (node (node (lf 11208417415) (lf 13826023502) (lf 11208417415) (lf 11208417415)) (node (lf 1098979476094877844) (lf 9150666026733141884986) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 696403) (lf 134149546344456) (lf 696403) (lf 696403)) (node (lf 132507192107241) (lf 11140562982) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 151734014066692) (lf 1117024662070427760) (lf 151734014066692) (lf 151734014066692)) (node (lf 69823350956063) (lf 1062965519932293132) (lf 69823350956063) (lf 69823350956063)) (node (lf 1827037) (lf 1044912086343712780) (lf 1827037) (lf 1827037)) (node (lf 9187586568371679461560) (lf 107763951239216) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 303139) (lf 139651667968076) (lf 303139) (lf 303139)) (node (lf 8412634141899923931268) (lf 122607358148656) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8929278100447367282850) (lf 882786895388966932) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260715) (lf 8781713156148537688168) (lf 3260715) (lf 3260715))) (node (node (lf 7315169293) (lf 954868679756480552) (lf 7315169293) (lf 7315169293)) (node (lf 114912724082829) (lf 7010402333927667777544) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449960491) (lf 747687702123823140) (lf 7449960491) (lf 7449960491)) (lf 3211625))) (node (node (node (lf 2885804043) (lf 878304192522305566) (lf 2885804043) (lf 2885804043)) (node (lf 135802102669479) (lf 9150512907644345892928) (lf 135802102669479) (lf 135802102669479)) (node (lf 729159) (lf 87970325954572) (lf 729159) (lf 729159)) (node (lf 1990771) (lf 8707664936990316838954) (lf 1990771) (lf 1990771))) (node (node (lf 819742003734659206) (lf 12885426216) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12819325111) (lf 950356288330924052) (lf 12819325111) (lf 12819325111)) (node (lf 6510321741) (lf 8781713105571002810380) (lf 6510321741) (lf 6510321741)) (node (lf 1711434936395595868) (lf 8707718984583891894322) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 12282290311) (lf 837756396002148382) (lf 12282290311) (lf 12282290311)) (node (lf 44535120453701) (lf 1062965522885083192) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906676901) (lf 828753601639153702) (lf 15906676901) (lf 15906676901)) (lf 3440961)) (node (node (lf 12819193999) (lf 1144027563506122792) (lf 12819193999) (lf 12819193999)) (node (lf 1695823) (lf 738665109706276872) (lf 1695823) (lf 1695823)) (node (lf 132507057873101) (lf 8560081973902582349860) (lf 132507057873101) (lf 132507057873101)) (lf 3424627))))) (node (node (node (node (node (lf 1138821) (lf 3375481) (lf 1138821) (lf 1138821)) (node (lf 16040583311) (lf 1117024657037197352) (lf 16040583311) (lf 16040583311)) (node (lf 100949364644900102929432590) (lf 6494001586253917896712) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 131957302051020) (lf 8560118002699601379364) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 11476787339) (lf 1008913529518686238) (lf 11476787339) (lf 11476787339)) (node (lf 9076653869361651826838) (lf 8265060189303468556360) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 974919) (lf 6125057699778824273932) (lf 974919) (lf 974919)) (node (lf 16846315699) (lf 8707691958588081111082) (lf 16846315699) (lf 16846315699))) (node (node (lf 1302683) (lf 15033172008) (lf 1302683) (lf 1302683)) (node (lf 140200551866527) (lf 122606553661476) (lf 140200551866527) (lf 140200551866527)) (node (lf 15101305045) (lf 936836692953399310) (lf 15101305045) (lf 15101305045)) (node (lf 2089087) (lf 1044936275599523896) (lf 2089087) (lf 2089087))) (node (node (lf 31338833174565) (lf 1008893184392364062) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729796874249) (lf 127558314950716) (lf 57729796874249) (lf 57729796874249)) (node (lf 1892455) (lf 936842191719497770) (lf 1892455) (lf 1892455)) (lf 3195205))) (node (node (node (lf 4630585349) (lf 3408255) (lf 4630585349) (lf 4630585349)) (node (lf 16174817457) (lf 8855364996966898057270) (lf 16174817457) (lf 16174817457)) (node (lf 6510223439) (lf 7231916385199915925512) (lf 6510223439) (lf 6510223439)) (node (lf 132507192058063) (lf 8707908128071660404772) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 113810124955787) (lf 1116999922454822970) (lf 113810124955787) (lf 113810124955787)) (node (lf 33539064487979) (lf 9372062995410194464846) (lf 33539064487979) (lf 33539064487979)) (node (lf 1630359) (lf 6494019602851450667020) (lf 1630359) (lf 1630359)) (node (lf 8523817079) (lf 114360618450986) (lf 8523817079) (lf 8523817079))) (node (node (lf 87971266199692) (lf 112162668904506) (lf 87971266199692) (lf 87971266199692)) (node (lf 106115691389105) (lf 1004399484933111844) (lf 106115691389105) (lf 106115691389105)) (node (lf 12986944728738600517712) (lf 97866064740366) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3293443) (lf 1098982770468175932) (lf 3293443) (lf 3293443))) (node (node (lf 57728186064937) (lf 9371783745845017919518) (lf 57728186064937) (lf 57728186064937)) (node (lf 8560226109437932765320) (lf 1062977069569114216) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66528037642341) (lf 101165807665208) (lf 66528037642341) (lf 66528037642341)) (lf 3457359))) (node (node (node (lf 1105927) (lf 13087752250) (lf 1105927) (lf 1105927)) (node (lf 16443187379) (lf 8855355991966666555450) (lf 16443187379) (lf 16443187379)) (node (lf 132505178595529) (lf 1098953083654209544) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856946225) (lf 8707655927592038826022) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1225023080049508360) (lf 1008918479804039244) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 9224227823600260169882) (lf 122606285062156) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1117015867454554312) (lf 801717703512834060) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 13872496543863466164280) (lf 882802288551755824) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 105014166282383) (lf 113263120072776) (lf 105014166282383) (lf 105014166282383)) (node (lf 55531042086981) (lf 1004399485335765034) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876131) (lf 134149948997646) (lf 1876131) (lf 1876131)) (node (lf 3178789) (lf 114361960628286) (lf 3178789) (lf 3178789))) (node (node (lf 4093992973) (lf 1008906378532012072) (lf 4093992973) (lf 4093992973)) (node (lf 59928820162635) (lf 6789032397843495747592) (lf 59928820162635) (lf 59928820162635)) (node (lf 136905372803273) (lf 13959954512) (lf 136905372803273) (lf 136905372803273)) (lf 3440993))) (node (node (node (lf 4899020805) (lf 16107462768) (lf 4899020805) (lf 4899020805)) (node (lf 31339772796967) (lf 7822320312737077985344) (lf 31339772796967) (lf 31339772796967)) (node (lf 1728659) (lf 6789041407241773760524) (lf 1728659) (lf 1728659)) (node (lf 132507191877809) (lf 9003074048749571244070) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14295408773) (lf 105563719991326) (lf 14295408773) (lf 14295408773)) (node (lf 11732696719620923932726) (lf 1004392886386851854) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 2056415) (lf 7674701295563557027852) (lf 2056415) (lf 2056415)) (node (lf 1007731) (lf 8707908134668730171440) (lf 1007731) (lf 1007731))) (node (node (lf 1368227) (lf 139651802185806) (lf 1368227) (lf 1368227)) (node (lf 6912860231) (lf 1044951123838697520) (lf 6912860231) (lf 6912860231)) (node (lf 7047258149) (lf 747687708834709540) (lf 7047258149) (lf 7047258149)) (node (lf 3309875) (lf 130857722298476) (lf 3309875) (lf 3309875))) (node (node (lf 11879669903) (lf 918844280247222312) (lf 11879669903) (lf 11879669903)) (node (lf 121510062301325) (lf 738678308946083848) (lf 121510062301325) (lf 121510062301325)) (node (lf 16846282987) (lf 6494019616045590200356) (lf 16846282987) (lf 16846282987)) (lf 3244399)))) (node (node (node (node (lf 1138823) (lf 3506553) (lf 1138823) (lf 1138823)) (node (lf 1071961176731336846) (lf 8264979114614571089974) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 8191291231262545068174) (lf 8707610875103090622472) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129856929871) (lf 882795691481989156) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1155085) (lf 107214597963816) (lf 1155085) (lf 1155085)) (node (lf 66524816023607) (lf 9371873840927309676616) (lf 66524816023607) (lf 66524816023607)) (node (lf 1777875) (lf 738667308729532428) (lf 1777875) (lf 1777875)) (node (lf 7852679253) (lf 936842186350624810) (lf 7852679253) (lf 7852679253))) (node (node (lf 10671579283) (lf 102266795671606) (lf 10671579283) (lf 10671579283)) (node (lf 17114325151) (lf 122607358967856) (lf 17114325151) (lf 17114325151)) (node (lf 1810645) (lf 738668408241160206) (lf 1810645) (lf 1810645)) (node (lf 14093884494345342271550) (lf 107764488110136) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 26940786663433) (lf 6863008537417445982238) (lf 26940786663433) (lf 26940786663433)) (node (lf 128106595147973) (lf 679996) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449927719) (lf 11409817642) (lf 7449927719) (lf 7449927719)) (lf 3342661))) (node (node (node (lf 4630683653) (lf 3539327) (lf 4630683653) (lf 4630683653)) (node (lf 11289920815357227327522) (lf 9371900852629469298742) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 5436448841) (lf 8781442887394336833544) (lf 5436448841) (lf 5436448841)) (node (lf 16175194319) (lf 130852890460196) (lf 16175194319) (lf 16175194319))) (node (node (lf 13892837519) (lf 954870336271843392) (lf 13892837519) (lf 13892837519)) (node (lf 105015911276715) (lf 9372063014101892137072) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510288981) (lf 7674611223571009454092) (lf 6510288981) (lf 6510288981)) (node (lf 17114800375) (lf 129753781469226) (lf 17114800375) (lf 17114800375))) (node (node (lf 120956615032972) (lf 131953878499386) (lf 120956615032972) (lf 120956615032972)) (node (lf 869299194036617376) (lf 1044957720103157796) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 123709622460577) (lf 882783596854083598) (lf 123709622460577) (lf 123709622460577)) (node (lf 3293455) (lf 13153894460) (lf 3293455) (lf 3293455))) (node (node (lf 3959775243) (lf 7600959365160463040542) (lf 3959775243) (lf 3959775243)) (node (lf 1663051) (lf 15571083368) (lf 1663051) (lf 1663051)) (node (lf 62129453998121) (lf 12349341752) (lf 62129453998121) (lf 62129453998121)) (lf 3424597))) (node (node (node (lf 9597689991) (lf 13422362691) (lf 9597689991) (lf 9597689991)) (node (lf 12416491669) (lf 9150512904345811009594) (lf 12416491669) (lf 12416491669)) (node (lf 132506252353741) (lf 107761266884616) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129722695761) (lf 7674674288259443916838) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1204243) (lf 1008922877850550356) (lf 1204243) (lf 1204243)) (node (lf 532541) (lf 1004396184787566604) (lf 532541) (lf 532541)) (node (lf 680011) (lf 7674674273965792755724) (lf 680011) (lf 680011)) (node (lf 136905775456441) (lf 1071953475719888944) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 8191210140627843072142) (lf 136352864600136) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 117111747322053) (lf 1044957720505810986) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892515) (lf 738671706776043540) (lf 1892515) (lf 1892515)) (node (lf 3211559) (lf 129755526299716) (lf 3211559) (lf 3211559))) (node (node (lf 3288637453) (lf 900822184887795752) (lf 3288637453) (lf 3288637453)) (node (lf 59928820162573) (lf 8707493781512778776584) (lf 59928820162573) (lf 59928820162573)) (node (lf 1117020816129425608) (lf 1099008062188847212) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3539297))) (node (node (node (lf 109960357789828) (lf 16644333688) (lf 109960357789828) (lf 109960357789828)) (node (lf 65425170161703) (lf 9371846814931498893376) (lf 65425170161703) (lf 65425170161703)) (node (lf 102762974726248130400632852) (lf 8707502790911056789516) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132506789224625) (lf 792726996932493354) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 2080563207) (lf 116558836432926) (lf 2080563207) (lf 2080563207)) (node (lf 140200686117051) (lf 116008006680590) (lf 140200686117051) (lf 140200686117051)) (node (lf 1728667) (lf 8707745985290935238668) (lf 1728667) (lf 1728667)) (node (lf 17114816755) (lf 8781713125362212110384) (lf 17114816755) (lf 17114816755))) (node (node (lf 2751766533) (lf 139652204838996) (lf 2751766533) (lf 2751766533)) (node (lf 15503794375) (lf 1098994319367241776) (lf 15503794375) (lf 15503794375)) (node (lf 6778560549) (lf 90170691387428) (lf 6778560549) (lf 6778560549)) (lf 3506487)) (node (node (lf 16040468647) (lf 1008918473160097832) (lf 16040468647) (lf 16040468647)) (node (lf 130306960629901) (lf 855771899257929736) (lf 130306960629901) (lf 130306960629901)) (node (lf 15772246187) (lf 7674611236765148987428) (lf 15772246187) (lf 15772246187)) (lf 3375473)))) (node (node (node (node (lf 1204363) (lf 3391869) (lf 1204363) (lf 1204363)) (node (lf 401449) (lf 8265006136212335362102) (lf 401449) (lf 401449)) (node (lf 1712209) (lf 765686707470549000) (lf 1712209) (lf 1712209)) (node (lf 110621361578709332567834702) (lf 1071946878650122276) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 13758472331) (lf 918841538581725238) (lf 13758472331) (lf 13758472331)) (node (lf 12953526455) (lf 9372062992111659581512) (lf 12953526455) (lf 12953526455)) (node (lf 1777815) (lf 8707601870102859120652) (lf 1777815) (lf 1777815)) (node (lf 13724918087124272316500) (lf 11408998442) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 12550627467) (lf 113261912113206) (lf 12550627467) (lf 12550627467)) (node (lf 35738356260913) (lf 129756533358700) (lf 35738356260913) (lf 35738356260913)) (node (lf 1040479) (lf 8707610878401625505806) (lf 1040479) (lf 1040479)) (node (lf 1148555360443547838) (lf 9003074058645175894072) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 57727112241161) (lf 7822239229252087496734) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107132035269) (lf 1062965523287736382) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257831) (lf 855780696961564720) (lf 15638257831) (lf 15638257831)) (lf 3375437))) (node (node (node (lf 11074084997) (lf 1597480) (lf 11074084997) (lf 11074084997)) (node (lf 16308953267) (lf 9372026953419035902006) (lf 16308953267) (lf 16308953267)) (node (lf 62128917192777) (lf 8707691939896383438856) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203773452495) (lf 8560054953404329705510) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 5435940877) (lf 1144021520621748288) (lf 5435940877) (lf 5435940877)) (node (lf 138001528610987) (lf 116007604027400) (lf 138001528610987) (lf 138001528610987)) (node (lf 8120967257) (lf 6789194529629104635916) (lf 8120967257) (lf 8120967257)) (node (lf 16577880247) (lf 8707664940288851722288) (lf 16577880247) (lf 16577880247))) (node (node (lf 34636696838159) (lf 112163071557696) (lf 34636696838159) (lf 34636696838159)) (node (lf 106115221553312) (lf 14966620196) (lf 106115221553312) (lf 106115221553312)) (node (lf 1013431976714698912) (lf 9529950222) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3178773) (lf 13959299132) (lf 3178773) (lf 3178773))) (node (node (lf 1053944578863022218) (lf 9371846796239801221150) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 13893214411) (lf 15839518828) (lf 13893214411) (lf 13893214411)) (node (lf 108807456308923179341512744) (lf 129753110380604) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3408215))) (node (node (node (lf 10134610055) (lf 13825064995) (lf 10134610055) (lf 10134610055)) (node (lf 101167016476820) (lf 8855446063959214129210) (lf 101167016476820) (lf 101167016476820)) (node (lf 1080987069898670284) (lf 127552476479496) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 13577312605488510795824) (lf 855775192826740774) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12013723795) (lf 1080987068958376032) (lf 12013723795) (lf 12013723795)) (node (lf 69823350956091) (lf 950360685840629772) (lf 69823350956091) (lf 69823350956091)) (node (lf 614427) (lf 855760899175579660) (lf 614427) (lf 614427)) (node (lf 1121531563521933528) (lf 104465416306736) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 123708011454623) (lf 123158993305676) (lf 123708011454623) (lf 123708011454623)) (node (lf 117111747289221) (lf 14161362986) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990851) (lf 8560081965106489327636) (lf 1990851) (lf 1990851)) (node (lf 3326247) (lf 8781713142954398154832) (lf 3326247) (lf 3326247))) (node (node (lf 7315267597) (lf 900825483422728232) (lf 7315267597) (lf 7315267597)) (node (lf 100344827885064449117683724) (lf 6272532570977943535624) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449976939) (lf 6272640672762163413028) (lf 7449976939) (lf 7449976939)) (lf 3309923))) (node (node (node (lf 1138699) (lf 17046986878) (lf 1138699) (lf 1138699)) (node (lf 105015777091751) (lf 9371864829330008408128) (lf 105015777091751) (lf 105015777091751)) (node (lf 9003002018649834406036) (lf 765699906978791436) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1085498367919390896) (lf 8707655929791062081578) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10671546503) (lf 139648580960286) (lf 10671546503) (lf 10671546503)) (node (lf 12953575583) (lf 1071979316391034894) (lf 12953575583) (lf 12953575583)) (node (lf 9224371956932425629850) (lf 114358605185036) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16846250171) (lf 134152230699056) (lf 16846250171) (lf 16846250171))) (node (node (lf 1368103) (lf 136355548954736) (lf 1368103) (lf 1368103)) (node (lf 15503777927) (lf 116010422599730) (lf 15503777927) (lf 15503777927)) (node (lf 15638241445) (lf 1062939682751217700) (lf 15638241445) (lf 15638241445)) (lf 3350935)) (node (node (lf 12819194023) (lf 1008919572671741992) (lf 12819194023) (lf 12819194023)) (node (lf 8707854109071898132620) (lf 6272631650169745866760) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 925805) (lf 792723698397610020) (lf 925805) (lf 925805)) (lf 3482023)))) (node (node (node (node (lf 1597587) (lf 3506557) (lf 1597587) (lf 1597587)) (node (lf 925745) (lf 9150485880549023481910) (lf 925745) (lf 925745)) (node (lf 53331750412361) (lf 8707628889501600137224) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203907735787) (lf 107763145932836) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 2080497671) (lf 1116999922186387510) (lf 2080497671) (lf 2080497671)) (node (lf 136352328261814) (lf 9371954907919625748556) (lf 136352328261814) (lf 136352328261814)) (node (lf 1827015) (lf 6789149493632830849036) (lf 1827015) (lf 1827015)) (node (lf 16712114389) (lf 8560172049193664806954) (lf 16712114389) (lf 16712114389))) (node (node (lf 10805747853) (lf 136351656640566) (lf 10805747853) (lf 10805747853)) (node (lf 1441187619047702584) (lf 1004393987374891044) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 2089183) (lf 8707628892800135020558) (lf 2089183) (lf 2089183)) (node (lf 3162371) (lf 882809985133166652) (lf 3162371) (lf 3162371))) (node (node (lf 31338833158153) (lf 7084387480700872769566) (lf 31338833158153) (lf 31338833158153)) (node (lf 128107132035209) (lf 14161576004) (lf 128107132035209) (lf 128107132035209)) (node (lf 15503777959) (lf 1098975076840013872) (lf 15503777959) (lf 15503777959)) (lf 3539277))) (node (node (node (lf 13221601413) (lf 13087719478) (lf 13221601413) (lf 13221601413)) (node (lf 133603213631667) (lf 9371810782835944980538) (lf 133603213631667) (lf 133603213631667)) (node (lf 114912858317001) (lf 936823494652952584) (lf 114912858317001) (lf 114912858317001)) (node (lf 9372026984762366017742) (lf 6789194543922755797030) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 3288440841) (lf 1008916280780783688) (lf 3288440841) (lf 3288440841)) (node (lf 1126004372998078634) (lf 9127485448) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16711885013) (lf 8707655913298387664908) (lf 16711885013) (lf 16711885013)) (node (lf 9372063017957968363702) (lf 8560118009296671146032) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10551960982613777367054) (lf 131954281152576) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1630403) (lf 1044957720237375526) (lf 1630403) (lf 1630403)) (node (lf 1892581) (lf 114358739402766) (lf 1892581) (lf 1892581)) (node (lf 3440927) (lf 1099008059235991612) (lf 3440927) (lf 3440927))) (node (node (lf 7315267627) (lf 8855446048566051340318) (lf 7315267627) (lf 7315267627)) (node (lf 13893197963) (lf 5239505895649074839560) (lf 13893197963) (lf 13893197963)) (node (lf 136904835915977) (lf 1062953976402378814) (lf 136904835915977) (lf 136904835915977)) (lf 3440987))) (node (node (node (lf 13356032135) (lf 14228676692) (lf 13356032135) (lf 13356032135)) (node (lf 134152365310100) (lf 9372026955618059157562) (lf 134152365310100) (lf 134152365310100)) (node (lf 942163) (lf 720654015100207116) (lf 942163) (lf 942163)) (node (lf 132507192107217) (lf 8560226090190170095654) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 151738241949714) (lf 1144046259834699888) (lf 151738241949714) (lf 151738241949714)) (node (lf 34638576148511) (lf 1098994316951322636) (lf 34638576148511) (lf 34638576148511)) (node (lf 1810643) (lf 1062926485121630220) (lf 1810643) (lf 1810643)) (node (lf 1121531562716496056) (lf 8560226095687728234544) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 319523) (lf 116562057658446) (lf 319523) (lf 319523)) (node (lf 8412670170696942895236) (lf 950367285326413872) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876069) (lf 936830091722719252) (lf 1876069) (lf 1876069)) (node (lf 3391789) (lf 9003074085033454960744) (lf 3391789) (lf 3391789))) (node (node (lf 7315365901) (lf 1008911876090232872) (lf 7315365901) (lf 7315365901)) (node (lf 112713566560397) (lf 8707502788712033533960) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040960235) (lf 7674593222366639472676) (lf 16040960235) (lf 16040960235)) (lf 3309929))) (node (node (node (lf 9597722763) (lf 878307491057238046) (lf 9597722763) (lf 9597722763)) (node (lf 7010591510958326464662) (lf 9371873836529263165504) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 974937) (lf 855771899526365196) (lf 974937) (lf 974937)) (node (lf 7852679219) (lf 97867943788586) (lf 7852679219) (lf 7852679219))) (node (node (lf 1269787) (lf 13422362664) (lf 1269787) (lf 1269787)) (node (lf 105015911309471) (lf 1004399483859370004) (lf 105015911309471) (lf 105015911309471)) (node (lf 794717) (lf 9003074034455920082956) (lf 794717) (lf 794717)) (node (lf 1711434936395595836) (lf 104465550524466) (lf 1711434936395595836) (lf 1711434936395595836))) (node (node (lf 15503646887) (lf 864777994169024542) (lf 15503646887) (lf 15503646887)) (node (lf 57729259987013) (lf 14966784056) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547845) (lf 1044926383753330726) (lf 16443547845) (lf 16443547845)) (lf 3506497)) (node (node (lf 16040583339) (lf 1080980466318344232) (lf 16040583339) (lf 16040583339)) (node (lf 61028331806735) (lf 8560027915313891016712) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507057823949) (lf 8707655926492527198244) (lf 132507057823949) (lf 132507057823949)) (lf 3506547))))) (node (node (node (node (node (lf 1204357) (lf 3408249) (lf 1204357) (lf 1204357)) (node (lf 855780697633505422) (lf 1144050653250650152) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 114912858300559) (lf 6789149491433807593480) (lf 114912858300559) (lf 114912858300559)) (node (lf 130307833233612) (lf 8707691955289546227748) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 11476885643) (lf 1080971123556745246) (lf 11476885643) (lf 11476885643)) (node (lf 9076653868811560468630) (lf 8855355999663247949896) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 581655) (lf 6272631652368769122316) (lf 581655) (lf 581655)) (node (lf 9224480056519836713138) (lf 101166478721066) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1269907) (lf 16107044904) (lf 1269907) (lf 1269907)) (node (lf 12819292319) (lf 122606687879206) (lf 12819292319) (lf 12819292319)) (node (lf 15101305037) (lf 1062937482520002574) (lf 15101305037) (lf 15101305037)) (node (lf 14093884496544902529118) (lf 1062950674377441336) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 22542605918217) (lf 1080950779504033822) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135754527527676485877828) (lf 129756532932668) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449944167) (lf 1044928582776586282) (lf 7449944167) (lf 7449944167)) (lf 3227973))) (node (node (node (lf 2483134469) (lf 3441023) (lf 2483134469) (lf 2483134469)) (node (lf 16107700401) (lf 9371873831031705026614) (lf 16107700401) (lf 16107700401)) (node (lf 7583965263) (lf 7674638242969750470664) (lf 7583965263) (lf 7583965263)) (node (lf 16175194343) (lf 127554355527716) (lf 16175194343) (lf 16175194343))) (node (node (lf 13892706443) (lf 1144021520219095098) (lf 13892706443) (lf 13892706443)) (node (lf 34638576115755) (lf 9372026969911710318676) (lf 34638576115755) (lf 34638576115755)) (node (lf 2023575) (lf 6789167508031340363788) (lf 2023575) (lf 2023575)) (node (lf 8121147447) (lf 8707908131370195288106) (lf 8121147447) (lf 8121147447))) (node (node (lf 990879889287708812) (lf 113262180548666) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 106115691389089) (lf 116009483075620) (lf 106115691389089) (lf 106115691389089)) (node (lf 1585320401457348696) (lf 828740400788733966) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3318163) (lf 12751192124) (lf 3318163) (lf 3318163))) (node (node (lf 57727649128457) (lf 7527136360068471586846) (lf 57727649128457) (lf 57727649128457)) (node (lf 8560262138234951729288) (lf 1062977070374420584) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 66527500738633) (lf 855785095008075832) (lf 66527500738633) (lf 66527500738633)) (lf 3539279))) (node (node (node (lf 1006706695) (lf 12886237248) (lf 1006706695) (lf 1006706695)) (node (lf 12013838485) (lf 9371864826031473524794) (lf 12013838485) (lf 12013838485)) (node (lf 132506252353743) (lf 9127297032) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856913489) (lf 9002803832771928522790) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10035389090457404407816) (lf 1080976073842098252) (lf 10035389090457404407816) (lf 10035389090457404407816)) (node (lf 4362575931) (lf 950349690724188172) (lf 4362575931) (lf 4362575931)) (node (lf 761931) (lf 97865930522636) (lf 761931) (lf 761931)) (node (lf 13872496543863466033208) (lf 936845484885508144) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 8191075032088930599054) (lf 116561655005256) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 97926681079912863791333380) (lf 1004403883382341674) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925351) (lf 792721505279934484) (lf 1925351) (lf 1925351)) (node (lf 3195173) (lf 129755123646526) (lf 3195173) (lf 3195173))) (node (node (lf 7315365931) (lf 1116992771199516712) (lf 7315365931) (lf 7315365931)) (node (lf 59928551710789) (lf 630578718649188360) (lf 59928551710789) (lf 59928551710789)) (node (lf 9150666052579048063176) (lf 1062977066146562152) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3473761))) (node (node (node (lf 4899282953) (lf 16107044931) (lf 4899282953) (lf 4899282953)) (node (lf 34638441930791) (lf 8265042170506912530496) (lf 34638441930791) (lf 34638441930791)) (node (lf 1744981) (lf 639588116927201292) (lf 1744981) (lf 1744981)) (node (lf 132507057856721) (lf 129753513033766) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1745045) (lf 109961766567966) (lf 1745045) (lf 1745045)) (node (lf 106115691405495) (lf 1004393985898496014) (lf 106115691405495) (lf 106115691405495)) (node (lf 1826971) (lf 8707718963693170966540) (lf 1826971) (lf 1826971)) (node (lf 1007723) (lf 8781695110963702595632) (lf 1007723) (lf 1007723))) (node (node (lf 1400995) (lf 123159530176596) (lf 1400995) (lf 1400995)) (node (lf 5302181895) (lf 1044957720908464176) (lf 5302181895) (lf 5302181895)) (node (lf 7315693637) (lf 765702107344224292) (lf 7315693637) (lf 7315693637)) (node (lf 3326259) (lf 134156257230956) (lf 3326259) (lf 3326259))) (node (node (lf 16040468651) (lf 954873077803057192) (lf 16040468651) (lf 16040468651)) (node (lf 130306155323533) (lf 765699906710355976) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040943819) (lf 6789167521225479897124) (lf 16040943819) (lf 16040943819)) (lf 3285391)))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (node (lf 1071961176328683662) (lf 8855274924974350483510) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 8781650092566125297806) (lf 91268592222216) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129856897103) (lf 936838887815741476) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 5167489035) (lf 109964249595944) (lf 5167489035) (lf 5167489035)) (node (lf 66524279136297) (lf 8265096218100487585864) (lf 66524279136297) (lf 66524279136297)) (node (lf 1827033) (lf 7010501415318493364236) (lf 1827033) (lf 1827033)) (node (lf 8121131109) (lf 1044928579018129450) (lf 8121131109) (lf 8121131109))) (node (node (lf 10671579275) (lf 105565330604086) (lf 10671579275) (lf 10671579275)) (node (lf 9371810785588751548574) (lf 122607895838776) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1810637) (lf 8707601871202370748430) (lf 1810637) (lf 1810637)) (node (lf 140204578889967) (lf 8707800052675719594040) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 57727649128487) (lf 7084369466302363254814) (lf 57727649128487) (lf 57727649128487)) (node (lf 128107132035271) (lf 1728572) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040927463) (lf 801737501433020464) (lf 16040927463) (lf 16040927463)) (lf 3293511))) (node (node (node (lf 4630814725) (lf 10940039198) (lf 4630814725) (lf 4630814725)) (node (lf 11289920815357025861650) (lf 8855446061760190873654) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 62128917192781) (lf 96766150443016) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203773485263) (lf 134151425392676) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 927828394254614662) (lf 1008913531800387648) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 105015911276699) (lf 1004392885984198664) (lf 105015911276699) (lf 105015911276699)) (node (lf 5973385289) (lf 8560054939110678544396) (lf 5973385289) (lf 5973385289)) (node (lf 16712130791) (lf 130853293113386) (lf 16712130791) (lf 16712130791))) (node (node (lf 120957017686156) (lf 136351925076026) (lf 120957017686156) (lf 120957017686156)) (node (lf 106115624272048) (lf 1062965521542905892) (lf 106115624272048) (lf 106115624272048)) (node (lf 1013431976714764496) (lf 936826793187835918) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3375377) (lf 1044949469739221052) (lf 3375377) (lf 3375377))) (node (node (lf 10994736881380117200906) (lf 7822320294045380313118) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 5302231115) (lf 1071986467847127148) (lf 5302231115) (lf 5302231115)) (node (lf 66527500509225) (lf 104464342564924) (lf 66527500509225) (lf 66527500509225)) (lf 3473749))) (node (node (node (lf 10134560903) (lf 13423370312) (lf 10134560903) (lf 10134560903)) (node (lf 16443187365) (lf 9371873833230728282170) (lf 16443187365) (lf 16443187365)) (node (lf 132506252353737) (lf 8560226073697495678984) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129722695729) (lf 8560118003799113007142) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 3422724115) (lf 1080980471888609364) (lf 3422724115) (lf 3422724115)) (node (lf 1564735) (lf 950356287794053132) (lf 1564735) (lf 1564735)) (node (lf 1007699) (lf 8560117989505461846028) (lf 1007699) (lf 1007699)) (node (lf 136905641238745) (lf 1098975073886765104) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 8191210140077751713934) (lf 139651399532616) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 125907840344261) (lf 1062965521945559082) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990891) (lf 90169885884436) (lf 1990891) (lf 1990891)) (node (lf 3227943) (lf 8707908152260916215888) (lf 3227943) (lf 3227943))) (node (node (lf 7315267621) (lf 927843783054671912) (lf 7315267621) (lf 7315267621)) (node (lf 59928551661581) (lf 9002641686692668473352) (lf 59928551661581) (lf 59928551661581)) (node (lf 1117024664621465800) (lf 15839002732) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3162467))) (node (node (node (lf 109960357789828) (lf 16643981379) (lf 109960357789828) (lf 109960357789828)) (node (lf 93696104730989123407855638) (lf 7600977398250670227520) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704470204565) (lf 78074720927756) (lf 134704470204565) (lf 134704470204565)) (node (lf 1085498367919587536) (lf 7010555475006696325162) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 3691241495) (lf 123155906297886) (lf 3691241495) (lf 3691241495)) (node (lf 12953575607) (lf 122605076447246) (lf 12953575607) (lf 12953575607)) (node (lf 2056395) (lf 107761535320076) (lf 2056395) (lf 2056395)) (node (lf 17114816747) (lf 9003074054247129382960) (lf 17114816747) (lf 17114816747))) (node (node (lf 10773348921001831055364) (lf 131956428636256) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13490512007) (lf 1099000916437008432) (lf 13490512007) (lf 13490512007)) (node (lf 15906709733) (lf 855774099891798052) (lf 15906709733) (lf 15906709733)) (lf 3211577)) (node (node (lf 12819243151) (lf 1080976068271767592) (lf 12819243151) (lf 12819243151)) (node (lf 8707854109071898132676) (lf 1044923083607834632) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9224444023324234301610) (lf 8560054952304818077732) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3408241)))) (node (node (node (node (lf 1335435) (lf 3416479) (lf 1335435) (lf 1335435)) (node (lf 7583703081) (lf 9371810780636921724982) (lf 7583703081) (lf 7583703081)) (node (lf 44535523156041) (lf 7231889363602151653384) (lf 44535523156041) (lf 44535523156041)) (node (lf 13503584177088541573222) (lf 11006345252) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 13758472325) (lf 954870335600754742) (lf 13758472325) (lf 13758472325)) (node (lf 16711622839) (lf 8265069198701746569292) (lf 16711622839) (lf 16711622839)) (node (lf 1728711) (lf 8781388846397831544844) (lf 1728711) (lf 1728711)) (node (lf 16712114419) (lf 8707718980185845383210) (lf 16712114419) (lf 16712114419))) (node (node (lf 10805797013) (lf 116560447045686) (lf 10805797013) (lf 10805797013)) (node (lf 35738356228145) (lf 129757338665068) (lf 35738356228145) (lf 35738356228145)) (node (lf 778271) (lf 765690006005432334) (lf 778271) (lf 778271)) (node (lf 1148555359906676926) (lf 129754720993336) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 31339370061861) (lf 8264961087021922041886) (lf 31339370061861) (lf 31339370061861)) (node (lf 114912455598217) (lf 14161526846) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577847527) (lf 882802294725836848) (lf 16577847527) (lf 16577847527)) (lf 3391821))) (node (node (node (lf 13221568645) (lf 12214255651) (lf 13221568645) (lf 13221568645)) (node (lf 12550824083) (lf 7527136375461634375738) (lf 12550824083) (lf 12550824083)) (node (lf 6510223433) (lf 101164197019656) (lf 6510223433) (lf 6510223433)) (node (lf 17114718439) (lf 8707628905994274553894) (lf 17114718439) (lf 17114718439))) (node (node (lf 3288457225) (lf 918844280247222307) (lf 3288457225) (lf 3288457225)) (node (lf 102816351084699) (lf 122604673794056) (lf 102816351084699) (lf 102816351084699)) (node (lf 8120901705) (lf 792710504258076684) (lf 8120901705) (lf 8120901705)) (node (lf 17114783975) (lf 97868346441776) (lf 17114783975) (lf 17114783975))) (node (node (lf 10551960965571011592206) (lf 113262583201856) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 565315) (lf 1004396186532397094) (lf 565315) (lf 565315)) (node (lf 1013431976446263456) (lf 7674701296663068655630) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3293461) (lf 1062977062656868412) (lf 3293461) (lf 3293461))) (node (node (lf 3288686629) (lf 8265069173412979130398) (lf 3288686629) (lf 3288686629)) (node (lf 15772262603) (lf 15973736558) (lf 15772262603) (lf 15772262603)) (node (lf 108807751456828358694338600) (lf 134151156957244) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3424599))) (node (node (node (lf 11208351879) (lf 13825761358) (lf 11208351879) (lf 11208351879)) (node (lf 134152768077988) (lf 9150593969139103825978) (lf 134152768077988) (lf 134152768077988)) (node (lf 1080987069898670280) (lf 129751499767816) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 13577312605488242360368) (lf 1044926379994873894) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 7748434236364146507923) (lf 1117015865977405536) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35738356211743) (lf 116007872462860) (lf 35738356211743) (lf 35738356211743)) (node (lf 1007643) (lf 882782497342455820) (lf 1007643) (lf 1007643)) (node (lf 1121531563521933496) (lf 7674728336952530599984) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 15101075617) (lf 131955086458956) (lf 15101075617) (lf 15101075617)) (node (lf 8412670172896167502018) (lf 14966669354) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990819) (lf 101165002326036) (lf 1990819) (lf 1990819)) (node (lf 3195179) (lf 129756331606096) (lf 3195179) (lf 3195179))) (node (node (lf 4093943821) (lf 918839882200645672) (lf 4093943821) (lf 4093943821)) (node (lf 100344827939109294114947084) (lf 6493893499862860808200) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315742763) (lf 6494001601647080685604) (lf 7315742763) (lf 7315742763)) (lf 3342691))) (node (node (node (lf 1006739467) (lf 17046683715) (lf 1006739467) (lf 1006739467)) (node (lf 105015777091735) (lf 8265069192104676802624) (lf 105015777091735) (lf 105015777091735)) (node (lf 9002984002601856041108) (lf 792721504743063564) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1085498367650955440) (lf 9002803834970951778346) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 12282224791) (lf 12214255656) (lf 12282224791) (lf 12282224791)) (node (lf 17114341567) (lf 14161133582) (lf 17114341567) (lf 17114341567)) (node (lf 1810525) (lf 8707908114877520871436) (lf 1810525) (lf 1810525)) (node (lf 1144052310303654074) (lf 1062947375842558002) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 10847144904496058220550) (lf 139654083887216) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8486430125394151096454) (lf 1062965522482430002) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443613413) (lf 11007164452) (lf 16443613413) (lf 16443613413)) (lf 3375425)) (node (node (lf 11476983951) (lf 1080977167783411752) (lf 11476983951) (lf 11476983951)) (node (lf 8707854107422429315212) (lf 6493992579054663139336) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584194637) (lf 7010555471708161441828) (lf 7584194637) (lf 7584194637)) (lf 3506545)))) (node (node (node (node (lf 7158066364012550996100) (lf 3539325) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4362477609) (lf 8265060179407863906358) (lf 4362477609) (lf 4362477609)) (node (lf 62127843434569) (lf 93467615510536) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507192090831) (lf 8560226089090658467876) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 5301854223) (lf 900827140340645946) (lf 5301854223) (lf 5301854223)) (node (lf 1531963) (lf 8265096221399022469198) (lf 1531963) (lf 1531963)) (node (lf 2023647) (lf 747674507984289804) (lf 2023647) (lf 2023647)) (node (lf 16443547861) (lf 107763548586026) (lf 16443547861) (lf 16443547861))) (node (node (lf 14832378005) (lf 139650191573046) (lf 14832378005) (lf 14832378005)) (node (lf 1441187619047702576) (lf 950352990869733412) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1826975) (lf 93468018163726) (lf 1826975) (lf 1826975)) (node (lf 3195139) (lf 936853181466918972) (lf 3195139) (lf 3195139))) (node (node (lf 57728185999397) (lf 7379535385880762466334) (lf 57728185999397) (lf 57728185999397)) (node (lf 128107668906121) (lf 1062965524495695952) (lf 128107668906121) (lf 128107668906121)) (node (lf 9076870068535266164902) (lf 11812470832) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359055))) (node (node (node (lf 11074183301) (lf 12482723875) (lf 11074183301) (lf 11074183301)) (node (lf 8929061901273685835922) (lf 8855337977568157040698) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 123709085573325) (lf 1044909887320457224) (lf 123709085573325) (lf 123709085573325)) (node (lf 1974385) (lf 792724797909237798) (lf 1974385) (lf 1974385))) (node (node (lf 5435924489) (lf 1080973874818842696) (lf 5435924489) (lf 5435924489)) (node (lf 1126004372998078618) (lf 14161084424) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101272265) (lf 8781442889593360089100) (lf 15101272265) (lf 15101272265)) (node (lf 2039929) (lf 8707691961886615994416) (lf 2039929) (lf 2039929))) (node (node (lf 86441664369572064459407374) (lf 136352327729216) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1663171) (lf 1062965521677123622) (lf 1663171) (lf 1663171)) (node (lf 1925349) (lf 8707908115977032499214) (lf 1925349) (lf 1925349)) (node (lf 3473695) (lf 15838576700) (lf 3473695) (lf 3473695))) (node (node (lf 4093992997) (lf 9371954882630858309662) (lf 4093992997) (lf 4093992997)) (node (lf 15772246155) (lf 720652915320127496) (lf 15772246155) (lf 15772246155)) (node (lf 136905372803301) (lf 12751994942) (lf 136905372803301) (lf 136905372803301)) (lf 3318163))) (node (node (node (lf 7305658333200028598407) (lf 15033720928) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 134152767963284) (lf 9372062984415078187066) (lf 134152767963284) (lf 134152767963284)) (node (lf 1745107) (lf 6051171644292049518604) (lf 1745107) (lf 1745107)) (node (lf 132507192107185) (lf 8707800042780114944038) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1243039678052057092) (lf 10603528222) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 69823216705591) (lf 14161117196) (lf 69823216705591) (lf 69823216705591)) (node (lf 1810635) (lf 1071933684510588940) (lf 1810635) (lf 1810635)) (node (lf 1121530463204868280) (lf 8707800048277673082928) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 352291) (lf 123159127523406) (lf 352291) (lf 352291)) (node (lf 8412670172895966150788) (lf 1004410480854859824) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315726437) (lf 9932603412) (lf 7315726437) (lf 7315726437)) (node (lf 3195187) (lf 129757942218856) (lf 3195187) (lf 3195187))) (node (node (lf 11068532859376584917004) (lf 1080969471201902632) (lf 11068532859376584917004) (lf 11068532859376584917004)) (node (lf 130305886871693) (lf 78074452492296) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846266603) (lf 8560036937906308562980) (lf 16846266603) (lf 16846266603)) (lf 3342697))) (node (node (node (lf 10403029131) (lf 900827138461597726) (lf 10403029131) (lf 10403029131)) (node (lf 9076653869361651925158) (lf 8265096213702441074752) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 729111) (lf 1044923083876270092) (lf 729111) (lf 729111)) (node (lf 111830139851395719213236274) (lf 828755793951522858) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 2080595987) (lf 13690830888) (lf 2080595987) (lf 2080595987)) (node (lf 140200551866551) (lf 116008409333780) (lf 140200551866551) (lf 140200551866551)) (node (lf 6241820749) (lf 129751768203276) (lf 6241820749) (lf 6241820749)) (node (lf 1711434936395464764) (lf 129754318340146) (lf 1711434936395464764) (lf 1711434936395464764))) (node (node (lf 15503515783) (lf 900806791724859422) (lf 15503515783) (lf 15503515783)) (node (lf 57729796874309) (lf 116011630624828) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547813) (lf 11141382182) (lf 16443547813) (lf 16443547813)) (lf 3522881)) (node (node (lf 16040419471) (lf 1144030862041055272) (lf 16040419471) (lf 16040419471)) (node (lf 100949364644900102929465414) (lf 8707601867903835865096) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1080994218402152652) (lf 96768029491236) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3277173))))))
set_option maxRecDepth 524288 in
private def p29541 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fce3fa87f2a143125425386d8a13f36fc18a8db89eff390c0d48f7e9fdf145c7f750918d8e20568488814a13b404c3bc509b85c23dee28a8f7aa107420c36350198a2a406284cc51f01ee04440a742ff8a3a0bfa84bc3b509e9425612f827304b9424e04b812ca0ef144427e86e320ed424640b8806a11f08c413fc2bb03c209f613e84a704fd419683286c29ef73dec09c508d89c2138c15f508b88b61a44236501d8a3e40727f2c2c906390bfe17f8fe4a113042c09450878d4a0b5480c4fed82723fb41904feb9fd60c7a842c6410df5420e7cb88069ff7144425a84fd1ff53ede22f8fb6a103116c1a1846aa0ff00c404c476990461da283ec2f71b7d41ee81388048f67208c3d9848aa0831acc35b855a8e730b5c39c90409f6b117c7da507989ae408280bc519089e12fc29747398e720b2480b477f8f021dfa3d2c7f50f493de628b82e31ef141de38490290a4d3dce28f83051ee541d625b90738b521b22834c51902a641a280fcf9d203d41c604680c8a0df0b9c19642f1820a0bc2291c4b3086a148a836c46309e9407e17d82bf058208f480f506b8b2a172a834c0f7060e3db2833c0a3003d4196242838aa0c71ac436c50618dc6408282fc507089a14ba7bcc6e31ef23daa82ec49f094e0bac7b947438f021d0a3b5c80b0ed5416e2f98f66a0b31abc355855aa0af14248214f799ef240827f7cfef0271415640b88150e013fae7f58820a0a7147c1808f72a0a318a4205504f8a3a0be40a484f30e29413628e82f91ed940c68188738a0971bbc376855aa093118c3768686a05b15bc2e547418e8240b418f50478a3a1bc4182871aa08b117c2858474a087117c23a4471869a11c2820c0ef202140fe2b786009b4f369c18c8d949ff3117c23847c98f961f22039c51d061a18ac38c407180e2000c039472b8b7e3fe231bc58f0ade1caa318c6310c6e156a81ec6970d36156a81dc62b0e2540e611882baa06f1ba416486fea06b08c415f50338c3a188c2ad50058a2a4012818c8230f810bc628f82f101ee0522802c5270f82208c39c8821200940be17d82bea05b1f2c3be50078986171436e47aba00e1eaa807c5190982403a815c6e31ede4084814c7c1204f208c41050258d6203dc11882970501408e28a86a905b21c22810c5150d520b8c384501f8366156a80ec2fd01ee3dca80dc17d050d403e0ab900ea0331c24410901790461ddc18e501586d60ea2809c8171029404628b82d3020604e2807c5090a6540363d887cb103a1bfa3d6c80b0f59402e28a86e31fd21c24804c815200f205c412500582721224384500386061c52800c6f10d5a3ffe28e82ed0e293ff62c787129ff71bfc2938f939f2620527fcc6ad0a3a16e42ad86ef0c3a1c4a7fbc23105013fd63e587409fe701840654ff18f921f2c4064fef863a3fb639c8feb90461dda7f4c6e30dfd182628c86089fcf12ec28684728b3b142c1a684728b3716742cd84a89fcb1bc435c871480bb05942ce805c9fc715bc2e44fe182ce3f820b7c15b02dd3f8604081b49fbf021c27a4fdd8bbe3f6a296c491092614b23c5c7bf0f151d163a587449fb70f7c1f684f49fb30f7427a473781021cda7ebc33708d20d22400c4bb09511cae32d85ca80bb01740c046df8e56200236bc6d709261b7a08ac5dd0c01044e08a8113003d3f5617482ba8e3b1c740004fd382260afa116c15d04ca08b238fc71f00013f462bd86009f9f17ac27a4fcd9f92181a7e5c5df0c0d0d7e19d83eb06bd1ffe19b856b08d20d2a02cc05909511f9e19d835e8f130174254474f8f121f9c3ff474b901e1d2a390c7210e9d1f5e29d872b0fad3f262ef85e109e91d5e40887568ec7033c11547238e461d8a7e3c10b057d3f162bf8fc382c600ec0b94fc18676010c2c0835a9f7f153c3004fbd8676010c2c0835c8e6f178c0da47278e4e1cda7ddc5e30c011d7e408875e87f3125414243f387f2137c1f94fb99f3604b27dbc4bb1f6b143423a478790061e1a7d9c163008616040b94fb18bda02240da47d38e421f4c29d46098a0a12e429846058c0a14fc3044f6982be012c0bb4a8b90461ce2541cf6915062a1c20d8a8a950710cc2138a829f5f0a4414688f69f5b0a3c4874fab9e6a0c4c7a24f69887210b42108a98938327047b14f199ec21b0478c4a058092162c0bb49fd940a1a444fe49c19ece19047b449b18212262604484f4930f1a0c2b886a092ff2024405877a8a5b1464296871309de102a2e8c5d112fe26cc2d589b08ba317444c485a9130d17462d685af1381173e2e8853d0b9d3ea60c7818317f93e9e28c84c10a653e9628c843f076a10327d1c105028d3e8628d8f889f3f0b0c7cec6f50de6156a1d5cf75029e043e087801e874b0eac24883a48bcf0cec1f1858101ce0d7a2f2c5e70bca13d27cdc1070212007a7ccc7c31f2f205c3d54f95821e022a7c9c8170f853e461d783d29f1f0ef42094f8d8a360dac1da843d08193e2e28c84431f130dac2084f878de21c5a7c2c5190892141c2974f83876a0fba7c0c1ff05813dfe6028c21032630a27bec51702061bac09d8f7b8e123de63a087cb10550af62f684f485770af427982ba9eef161c2ed86189eeb03c4086814e9ee704440a44f7185ae3daa7b7c511095a13e42934f6d820a05227b5c0ef0271020e27d843107a501fe03f808309e9) (ReplayFast.packedGroup 6 0x46360a7918b814602a400f518988820ed488151878a1e3e6c094518586c644fa7c1c4411f05460e03385af20c9460635686dca2ff40c4292517d8d5a1c4a11ec23d0d0d445604b9114a2f70ed420951798b021f9a4c3c255130e097a8bbc7a50f8d45d62438400a2e70b7408190e4a2e3126427a516f8c2245b62028403090e45ae26a8136a2d30dac22a5167a04e1e7c37186110e0e1214202430b8bba180a0a4c30b02911f5604f87d4a2cb420c23651638e4a168c3dc51618c161c1a8afc03d06b545763c086faa2b701f404c5159821202628abc509025545562538148a2a7113c28484bf0a614546082914f81ee0c1c0a4514d87ae452e26986faa2930944094514789de0fda8a2c09b029d450e08190dca2830134035513f813e1faa89ec30d22771bc438a51398f4a1cfa89bc3e7013144d624486c6a2670e9c898c4a30db944be01b803107e544b61db855a846b1ad411a8686a25706c4160512980fe026283cca8b204e3dae83c8f6a8ff712e43fd461f8776187c205512781020aea892c6e322471a943835121857213d288fc111029d4476019806aa223152435050ed81e643b2883c09522211e8e39e87a30fd5408617191072041446e2f88654a2331bac88bc6a50a29445604a801ea2270d0c880511187720fc2887c6a520ed44361b18400a21700dc1ac51098aee18023fcc3b709e903e607c87f8a20f20ac7fa813ca20b130429751038c5a103a880c4f90d223dbc7cccf9908d543fe8148526a1fb3e5c3e18526a1f71e643d750f981ce1a8287bc0f1003d43d635290f38dc61452878c5f30ca943be24a8fa2a1db08cc06b50eb8afa0d6a874c3b50815437637582dd1ef542de26a8400a14713e434885251f3211b2828c0f101ad3eb623c8fc104bd3ea639287b8904715cc1ad48118fa2204441183410d1211e27bec5e9036928167f88510904716a4365481795161f0428848118f221f442d48387090a1b22407c23104f9202e2f883f49013014c25447fd8aee15e436a84a307411fee282852e8ff303cc00f47f58f3e1e523f5c51321b90eae28f83aa8fc3040c85b47df851a428a2f3c03b0bcd1f561708f7c8f971114828476385223eb2384c18d1f5105860b087628a570654502413b8a2e04ea288c5110a5508be0b0822e84570584115417782ba05da0bcc15d02f106be0af81ae868f0cdc1a34349866e0d221a5c33706951006289840088db116c236446b88b611aa294c5110a51145628a8708827f145c09f41378a2e04da09ec51702791c2e28a870a8e0f145438344058a2610121ffc51307fd100e28984028f271f2c3c947b790221eda38fc8110e3d1e1640887848e8f20443a347998fea1e6233fc80b0cfd122e405848a8fa3202c40447bb902e1eea3c7c8170f1d1e5e40b87968ebb205c3ae47b590461ed23b8c8230ee11dd63ba87ea8f7f1dd43ef478d8eea1e321b4c7bf06d11cb63df872c8a77203c29d471d901e1c723e7c80f0fc119fe3fd867e8f7b1ff433f47bb8ff219fa29dc7cf0a751ee63ea853a8f6f1f4429d44d98f7a13623dac7b909b11e3e3dd84d889171edc24547298f6a122a1b4c78f06d100063948000a1cf1a9484dc6eb0206426a291c5110a45439607781398a2e04e2292c5110a4911c625d850b08e11c3628a870c9ee3145c7b84ffd8a3a3ff2843c445210d41360a8904c9fcf117c7f347ff805a1ffa7d1c51f1f453e1e28e8f869f1f146c7c7435786760d5a1aec33b06b91a1e231868681af119406b417382c605ca0c0c165030114d628c85348a67146429945318a3214c2297c5190a5d11e622f847888e7117c239447788be11da1e0c33f07810d6619d835886b70cec1ad440d8a36103229bc5190a6d0dde19e8376836b059c0da440f8a36103a205c51b0815104628d84108827146c209471b8a3a1c6a389c51d0e251c5e28e8716847f05a411f414d8a3e05327b6c51f1ed9051e28f81468293147c0a4414b8a3e052a38ac51d0e291c6628e8718a19712fc865509985fa4262178c15105e1412635990488e6f059c39b4fb182ce3ec27c2c4bf1f093dd628f8f74a1c71bbc37686230e5640f436b50e181ee0c1c0a7c51f029d11d625e850d08be039c23a50df885e17cc7ab50dd826e135420044758d3a11d286dc3b507e943662e286d4a1af41ec36350d188be434286ac03100d1434e2b886a10a921722868c50d0d12039c23a4ffd8d6e3ff2867c51b06d612a2866c1951bb52db62348b6ca197146428384490a61432640e879b8f961e6a3c0c7811039417e28c905ea18f15d42e550c58d5a400e28e86f12005149e2888526a1870a3c35386c6a183141c21f83ee92ff25fc18d50bf8b5e1b2285ec777063d1e464058790a10f18b47c4503b8a2a1bac84348219046145441087089007147481d476190061d8285dc5c50cdd42e6375851505be1aa43845005a00a11fc23e8f7aa16f12d437582e1200942d614786a70d9142ce06481a301893e2628f80ad1f113fb628b8feca163058c12b50af8dba164c25450ad8d5a1b62854c25721520962392c0010f7e1c927b5c51705c63daa855c1a9180142a601f8172a0a30dac82847b188723b723c0c7cb0f611cce3c087328f3f208c3cf47698ed21dda238c45f08e1167622f859ca14f16bc25b806706c610841c550a58efe0c8a851c2d90639)) (q (ReplayFast.packedGroup 6 0x205c09d52b986c6107420046258c4a0dc420543538a160ed422085fd06a60fba052c0a51f294ade1b0860b08254ad61cc8573006e0d7287dc4af21f54ace2b785770da94ac6259841d0a494abe2598510a2ef108c30892af0e0e11f4242852522ee0ffa957c82910561e943e483ff08f61492956ccb71bea076c765422d8cfa08b2955c0370ae60e641ad52a98b5616a44f44bfda55238146ef819117f94aa69548185033a302a954cc33030e393a93cc7f30f8d3016602819b031e069c5f94c05a4f206840c48c04a54f4a9c9548ed0a4f349e45fb52a99bfe075c66152a7a54e385c0e68ce2a54f072c0e88c98a54b06fc6dc52a3a54637cc65981d71d294a8e94281c5037e3262942d2851c2d4a869508e0f03823362950c1c5037e324294fce8d195a075c6f6529d84be4a6e069823ea4ff4a6c93f8ca90386323293fc1c924fd4a6e66e8e1303823a4294cd299038a075c6f85299996206fc64a52979e723aa40df8e26a52b196c7f14caba52a32ac74b81c519cd32ae0e381dd19554a567918e8903923352949c8d70b5222f2948c3e708a9224e2d0801300160cec448889300d20e9c2d4888e9bef39bc6fb81bf1d854a3e94792911c32074c70552918396073c791528f9bee3b4c0ec8ec2a51b00d4945c57b02e53a661528e98a5131ccc3e65031895a40c2943c43f0a5d4a1667181c11d294a0e63a81bf18e54a067078cd9039a3b1a93fc1db1bd145fe05980c122fe04da93ec16302ce37ca93dc2a71b19484e90986c8a4f306546eb52778a0a12e429952258e0a48449125275886210ec4ab4fcf82a23f3a939c4b50a4d49c62498072a4df1c5c38c86b7209549b624a82f51ed949ae27d8524a4d313ec2178524a4cf02dc684520d8a1a3fe28f8c0ef0d4e12d4171920d20e747c42934a05821604b239fc4b5086a2814839473d8a1a4222266c73f0f4a1cf428b809f06c6122c2668400a0cf042c095412f89a60ffa072d243025e3db4082814b01ca03d4833526589c2138c160507b8dc61b1c83d8706a4c718ac38c871709261adc2708473208615f4825526188ae167422a43ab9eea49840a783ab09e20dcc2065261894a03d4206925f877a007a92ec411081e1294278814e8b3b12ec2ce525b85f20cca92cc039007a11ca7e7c105025505360da8fb11f9d043e921814d029603d4087412f8a1a3db49218105092a03d40a5812708e601f401e801e824b0494271812ea4af1ba437f52558df6024c8ce4fff8de23ffa929c16f0b6a49463df8748a49f04142878128a49b1bac410524b8e7645ca924c4ef07dd491e088814aa48b125425283a6a1fb07fc0a7505189f243f2086c10d20a1490e0788f6ca483041409444098812115291fc4ef0e2d43de07a90f6a47b12c425b8946a2ab0ba4199504fa2aa14cc2498495209d455627184e105f2455417c8714a47700c48a050838d22420a681c5071a0548e62f986e90e0148de056814aa107420c235523585ee1c6287dc4ff068643ea919c2f7066548c62fc8700a45348a452c522ba45648cc9188e6d03ae3292919c1b7039a072c6545231837e070465b522ba45637d464481c51bc948ae9158c8703a237a2917c1b7039e072c748522d837e070c765522b837606e4646522985ba26fa910c4b52441489e02087e6a44b1aa448e5223a0521492910c4b112cd16462c985910951487e27c846ca43b48744b584b5096e252290ec4ad095e252290dc79707ad48660df81cb1cf1485e3548821904214925ddcbb50df22eea86bc6e321ae1452516c6a50d4e28b290ac6c724273fc429252118d4a1a9c48f51658d2245928d5c3432355483e2238534a41b132c2648f7aa417027c69a4d03889a14d23ebc7d70e91317625f853297a731745e980bd1a05482608591bca40f0d440728fe6a40b08c4846482190421f02818d03123a9480e34886c6a403130c2e283a0a1c71ab438a90e30e31418e002806a8f1b0a6483140018f1a00023b7c7850edd47fe042801ea3fb02b4209453b8a761e0a8fdc5e31fa11db635882990eda08c436d825904ae00fc2ba8172a3f3111c3168676a3ef1ae48f451f58c561c5a8f9c4df0a5d47c683c87c0a3df014486a51ed867e13d28f5c57f0d4147a63158718a3cf0bb48f2c62b1f0d478e03380caa3c30a641128634a3bf0a648ed51dd85360cba8edc22523b30ba419751d78d361b5a8eac4f90a49474e314840aa3a31a9436151cfa2fe45ca8e6c2f70c761c628e5c6dd0e2a1c6434d91c98b1e412a8e1c1b102f6007a8ddd1bb003d3fde14a91c28edb125424982e71fed1dae3b6876b1fea209c7b551c782060b843759004a38b0bdc38a51c385ce09fe118827f065d47063dc878b068d46fe00291baa37b1bc415f51bb8a1e02547dc51b98dc61a9437d86c30c821c1a8dbc08d025945ae04f916b080546d60d982c0a367027c09b51b18a1e13d27eec3b70a1e0fc41f781191fb918d6177832e8c5f18d4317855aa35f0ddc254514381de450a8d6c09f221943ee23590fb07b146ae27f8f9121f611aa8d4c79b1055469e37487b4a2eb45d409b4fa586e602ac7d251a58afa0d5a8d1c6f10e3546868af812ca33f0dac205519d89a60f5a8a5d14b07a1466e3e48528a3331aac34351978b06465601e8358a32715f41ae5191813e04ea87ed0fd08d9463e1ae857907e9) (ReplayFast.packedGroup 6 0x5ac93f81d925310ace15984f4959310b487d4ac593460cca561c2e123212b0619f833d23a52ade005801300d12ace6028c291bf6061c7214aaf86760cf49004a55897a11ca527d03102710c2e18585ff0bbe1c4a236c50122ba11b2524c43321e128e612482ba945f1414239446f88de0d72507c4c10d5a472c8564703843a283a37ec6fd09921c0a507c5f50ca9282e25a90a2937f0d741f749bd8aee097a4dbc9b7137a2d240e58b20937b06e498e49b796b62c940df8b4493470ba439b499d89422dca4ccc243057d265e001800d0131264e98d8993039607645b54993964a074c59844db8942136c4c9435f807a15e41af49938a32147c0ac8b1c92f7189c310855a8f770ff450944db8f76136c0b947bb8af615fc5dd44db807600fc96844a189424bbc25081e325ce2c2458981c509b512862508b9889b72c240e381bf156d1286982851d09b6146c2508a7d0a3e26a44bd92e7133912864bd899909b60b3c98284e709ca147c3dd84a125d2263c15f89930a3e14640ac89b69327090c99144a189b60b3c24f85190942147c142828704864c523ddc4db059e4c1417087bb206a24823ddc2e3059e146c27384e525d2284c16081e5013e2be226dc97b059e136c3dd899925aa264c17082e3141626741958a0f1379264e167899925aa089428d851f16ae079c4c947bb89b6265c4bd87bb133307845ab47bb859e4b544cc87bb084a267419589bf044a14740f28b4b168e2cdc13389c90322064c55992ff1699267697a81e516111eee28d851d0f76293a4ccc51d0a3e23d226dc2cf09ce139428e851f206a0b040f08999133a266c4d1832b09b5267627384e5059e0b040f081e5206a26744dfc9a31379266627384e5059e0b040f081e503ce40d4112899905c626744dec51b15f22d0c5be92c9032206140c98ac09333146c28f8993933226f44c949998a3e26f45db8998937b26744d149b7961e099c58349a396fa099c5a1499d86562c6a4cbc22512f60b3c28d84e709ca146428f8997206a0b040f381e503c226744d189bd176e26da4d1c51b0a320b8c5178a230c22027c57a499d8a36147428c851f137e2a8c519809f15ce099c575832b15c5265e167851b0a3a146428f8997137e48a45518a33013e4b540f581e115d1265e11282cf0a36146428f899d134626f44db82df0c22265c96a81ed03c22d4a4cec225059e146c28c82e105c629545248a0d0c22027c96a81ed03d62bd24bdc2cf0a36139c272851d0a3206ac160897b17260a8c51c899d14b22924171809f141a2abc561499d89ce139416781ab058225ec1128b93054614740e381c5158a267452e4ac59726139c27282cf03560b044bd8225054628e40e281c7141e2b0c28d809f1496267621d899c941f0b8c11282cf03e607ac96a8a0b176e283a55bcb05158a4c4458b4aaf83d64b5251cc51f11c5267628d851917462ed49488ae092f7139c27282cf03560b0424f84a125d225ec4ce8285050e090451c820f155e2adc59492c103822b62557c1bf038e07145988ac926024b045574a3983564c5c59d8b29165a062496e8b84933b4c1427384e5059e06ac16081eb158626741518b92933b146c28f899d013e28e2561caef037e071c0e28ae515e64c445614b3d848e0afa59ac16902ce0b0a138c6a904e12cb65968b4903862e22596c1bf03b22d4258ecb0d1626072c582452b82ba14aa55bcab71652061c59d47458e8a05ba26dc4e709ca136c094824315734c1c15f4ab1966a2ed40ec8b92955f2ac458e8b2d032a2aba558cb3d1562062455c4b3d830e068459e53238a32147c98ac15926294c86028806896e72dcc59a81cb17252eb60ac812895832cd4560930b17594c7e0b381b50aa2007a98ec1b716514c6e5c48b5b039e2ca298cc11d04bd4c5e0df8b34a62b139c26d8128a62715fc0b9531180764a2a987c081036a00ec29f8172a60b4c1458d530d8aea3f0a117c67d045d4c2e2ba9309806a05ca983c1e3058549462d9925102dd4c1618892e6a607151c30153018cd2089a97fc51b0a320e7422b52fd875e1b8c8bb417f8a9605fc00f52fb8b2a060297cc051009a082a97ac09f15c54ba628e851f25d24bd497292f7947a26a297ad2e90a3a147c4c78a1714130b8450452f38b2a4bc60288180a5df0ca458d52d5893e128496a4f7787fa3dda81ac4e709ca40d25ddcbbb1725450e3549142a5db1d145134bb78c222eda975c4fd238d4ba628f92e9131b0b6c16c82d513194ba628e851f25d22844169899aa5d3147428f82d105ae2692973c5190a3e05624bdc51d0a3e25ec28e851f25ce25f417089e2a5cf147428f82d305aa262a972c2e305be2672971c04925b528f616e8a3ca583146c28f92c0a5c3192496fc5870b69289e02592da9373014400f47bb8a36147428f87bb13720b7c4c947bb8a36147417082dd144d1ca63dd87289417146c28e8a4f05c6282a4bdc9cb12f60b6c4e952dd8b1e146c28e85dd0cb618f296dc58d02ed4b6603e80aea5af012c2c58176a5ab0a5414252d3849a04b2968c4e709b604b2967d1c711f14b0603e92c0a59b14a428884c708f61002965c6dd0db216e481e51d5895a4752964c09f13854b1e0bb92c58b6a4b0e3df8754a5830134057427181de0b8c3b58270a57f066c0d08c20a57b130c03752bb8af6181a40bc09f084a))) (q (q (ReplayFast.packedGroup 6 0x14943e187970f82409c28683c302161cf4096808d07a6457c97f8478a1db449c04c43d387861a7c7d6847906560d042bc857307a619c42699160a087410c25a84fb086214943e1901314422432821c50d08be0f0c085891f0a3a0bb43788f87131213d430e862907812886374933a9377041c87649af9322410c7db49a185ee47a24cac1e70581264651092d1132226bc4ca84b509f610a429287c320260f0c99a89a123ee4cf44dd499194424b4498e899123ee23d24c8c4b509f64ca44c852d1a5a24ce49a384fb266d4d1e1e19335122d4ce648b91f712d9493627d890d249a2442510d33914414d16804933aa6871a449a0c6e905963fea900d2011d4d44661709118a67f0bcc1985339a5a20f0c99a91f709f612d429387c320264ce44dd89a1267b1bac99dc2cb24614ce627d896d266f471c4945335852a0b9c999c10b0462423415d8255025a4c9e0409326a3ef0bcc8fb53319e6a3a940e38f56a5df1a44977531d8d224c72997c22506654b2617b8330944310c427d84b50a4e1f0c3cb92c914424cb62fc809307ad28861d683af1442444e2229112a64b0bb4197408381064c9449e532b84be4c9e01d8098a64b4c944b7932d26564c9a51ac6a514694cb69958151020a04a42868968a65712d427d894b26531a447cc5325a64a25ba977c6e325dd4c969689325264f039c4b45325a5a24b943448fb712d140c60828f6d029601f48185169874e45a41d253238136104a98ec6e3096a13ec29387c320264bba98dc6e31041020e041893ca62f124c89d52d5a0263e5c28184b10d2211ac96a915c9f3310a41a18f990a49020e478808312dd4c5631d93078e3613bc982c40f08260dac22c53038de2042c22f851d0a1a13d42f683c10132496431d84932345262628e86f113120b0296ec5f91ecd2c862fc86fc864317e45904083810612d428185270f863e5c19080d901ce422c4b44321a5ba3fdc19052dd878649d428184b50a4e1f0c14a82ff125a4b744b4850d0c5e4bfe3449254a5bb140c25a852708b619fc34892dca5df17e437d52e78c5e410e34492e48c5f18bc82152e58a0612d42939293a5261f0a96ec7c320261f0428b850302061ba43da92d5878e1bea949c43124a9020e218808301b2039c50589688107140c25a85270f861e5c3e08a8b25aa219443492931236020c8b9892c8c5f12ec7d640838a3a143422f83c302161bc41769209025a0b0427a8239011a02041d685ed0782020c1a0847908e61a7c249862f23454b564b492d188624b2628184b50a4e4b063e192bf8d22495680987970a0617e492a52a19f8211e294fc43124d54a560b18254a52725bc4bb91f11235493621489a585c24932190c96f12ee24b427d87e08437086c190499b85ae0b4c508498d931a266c4d252918d121a448198916a50f427437e525f85b61b8c87a8825105220b480987f30efe1bec32c86c106412cc628182c91662486e84e831ea02b12fc2219014a33b0ebc04f8137227210024e8c6890d2240cc4e847698ed209ba264c4c923393fb61908fed0ef2132c26a921aa47303243978a8b204e04ec26b9116a45b0bec4074b3b8a1212e459d522982060b4c16387409df7205437d4ef79bfa301473a4d1d9a66343c0df8d1c9cf739ec74b8efb054a3c8a73dcef71d220a8473d4ef7854e0a8c77b52019d0a1b0475551cb867a11842544fe39fc615bc98151bd9dd6199c77851a783c6078414251918a7e151c2e64f1b82d205941414d539d8a3b3c2348d529ab3356478e84691e49355e78d8d5708d23c324cdc2d3133545de0838169047e15547cd515d88b613fc3c746c58d8a11f436551138c5a467a883c103234d11b6258846ca203097c12a8683047d43c60538f8ea1470b5416490a2a0171a9416d900aa183143408590ad81ce04a2851c6a509fe1a4480550918a060d0c841507b83620262827c6892067142481950358a061a441a190370f031e0423550338972039c821503181ea034400f50238b5616a447e499b85a20b544cd502186822c12802c6a520f53d7628192389ea312cc8894ea381de40823fec56f0ff905fe0b2817e9c870b649724ddf806601a26d3c19f257d33b62f192ba980b06dc91647bda44225aa33fc4ad2201117622e87bc86d3117433f433986720da2237c57d08dd2eee3719022976f163c94a43bd8a0e4a1a052c3bd01492e66287910697131304856414981ee05223e5c51d0f9528be25c8a2e970b05548274b7d8dd60b5488b4b57847241225a9c6e305b640123a0c74102751ade208840f06e6497a291c523086a1f1c3f986588d671adc359904b20661c5a400c45f10012d4654585170dd2404408184830f692d3635290911fd11fd63fa83d09697097c12a86830d412d1e19d8b438a1a2cee0738472966f1bac8bb4b31859248e2596cda706260c546c84b299e0e33241e78f00964b3a8c76f81b91e612c8628186fb09a60f5c0468124963717e42fa88c6962f042c17691bc9627171c5598f5c961f17cc3488f669613209480986fa960f0cec19f90c0960b12e42828ff895f31a447b14af5868617e46764af38dee13d2577c4af096e2342236c69108d92bae7a78edd0c8a3d42574c00b0a8605ca573c8710b52213a559d29311a91c266028ab30e12377c0cc8c0a95cb4a8494f4ae385c21454244813895c3) (ReplayFast.packedGroup 6 0x217e188813107a614240ab83c314a2042c095904305861b8442f4a518a0617e452e846d154e29441708b0890bf217c4b4532b84a228d6188813107a6055c8e746818d021bda4cac09f08010c861e18321132a28d42f9860502ae373a950c04d00d12c263718b08a38b17cc6e64bb592da0d0c4a74a35932a055c2849089176a4a84144812901fa13cc14a8a350a66124c8e24a3586424aa451a52a1a542265428481570252042409283c326554aa63488968a54326540ab850921122ed419083c30d7e1a2455e812901fa13cc950829525524ce24e4c6a70d4a272299dc53f0a9e1a8299cc2890a12055c51a8533092648cc1928714946b4cd428b8a5d146a1b1c40392d512d14cd62588968946b1a9c51a52a1932a055c5da81251f8a4a82954c5f31b9d4a8628481570d7e04a40839089169609542a0823f05de49360ab8330a00b14fc0da4995932a0c4409883c50be62ed419083c30c0a46a47b34995a6720c4409883c50be62ed4910832107861afc3448abd132a0a24193832b048a3cfc8698f471de249349048f5f0b5619248028a02932b1afc5da83c306422af43449339062204c41e285f30a064a841948f472552042c99a93471f0e1bc44ca52a98d7e0f0c55e9344a5430cbc8ec933aa3531a444b351598062410a55ecabd24c52ed65da84b902ae14341e18125025249648ac4f918a0625844bb8f91235243d252ec6e90dc629725dac50d06420c4409883c3078a17cc5da86051e7e4aa4844832b1de24a849a4c1cb1c554aa61888131078a17cc1e18321176a181479f86bf1b9e0c9c7a3924d1f6e4aa42e78f5ea49b09149268efea543143412792a0976b0c4409883c50be6143422f8321078618bc34f93390c0a2ed49a2810b1fee47641948f47268e4bfc37892092276179427a8169067e41029a3c97305c624629a2c5f313fe3cfa99ec6b90e314cee167933b05e624ac37486fb10262a2c8b98918a6774cec40986fb0dd21b8c52c533ba04e43d44b9533987860c4409883c50be60c843028dce96132c2487a531d891e13d2926c2a11255437628e8fb1010213d437781b4a0c324641478904969b15dc2bc8478957b15042a785fe93ff0b2c49548058a06145c402869112da25744a390610dc60ebc0338825157a1e3a402c0ef0d4e48f428186c7100a201c5458f97027e027c5474321862204c431f83d302ae454c93b91cf169a48f4038832093a348f4481909111f90c860ab8509025213cc2998493238a055c09283c30a1204a408480990076000c93b82950512041c07e8535082a42248a986bf06421a2412e823f0a8215242e6818113a2089438449d18d2203bc35389d121ba27fa190c6a70d8e201c3cb901306412d3618881310c7e0f4c0ab8509211204a427991cf062204c431f83d30a12055c8a99277052a0a242998493247a140c8e2891f121a0b2c9488b4ca39f089419a51078a2e441a547c95d2102251226cc4b1096e2a3a1e9c3d3078a23bc06c84311416039c47643c587a6020c1e291cf09b1492e20c926aa39f03648e780e723ce47c4925896ca39f036425a80e7239e492e2188a0aa39f13ec8e744d9878a0f4c04180d90a0613648f3897320c220947cb80e712bf4884845896689b3145c49581030dd2039c4b392d524950f161e9895f078a03642188a0b01ce245a1e2c08307a6257c1e2829509b1470e77d86c689b3136417380e701c2038c11882bb04fa059c98e90fb90ba470a821c0810131136617f80d90862282c073896c878b036407391f7208612d427d8517126225b408186e908b6282c845846d078a1eb426c495f87a6020c48c90fb01b2257c495810b05ce039c1188967057e1b8442f495f8a2e040c17086eb222e2094073924c90bf17e423643d387a623bc4af83d30106217c8f3897305c60ba41128905042a3b52950cfb725414a4e8469088a4c715dc35051439d2a39e40e58df290bf24ac8a1897305ee040c374885f10c2145c8b9873b24c6493696a8966a24f0c9c6dc495f87a6257c47749af8a1a13d24afc3d31232020c1e19335052a24ac893897305e61ae44d787190cbe19940f386292662106c4af51278dd2140c170934521e943ee8fb8972a17f1a4487d4f518a063d427d6ce87038e3c5a510c50314411cf6055801e87a70f4c04191270e7a12d447384fb0852149435388e70f8a1f4485f87c307864954344869111da14347d650bf851242fa7a8d00914411cf67a880ef096a13ec1e184310a4a1f04545879f204e4934085929320c21a24348894f12da46142868fad08f21cf44b2812d0656457c31685790ae619c299bc50d08f13d4625a84fb086214948f387c1151645cc42288411ea24ca617b9262a24f0f4c0419127096a13ec21885250f86495434486911f6e23b297fc2ed1f0d4b9e5108928a49b2a2c83992d0a24f12d427d9127249a1a243488fb7239f24a421891cea49b449c92652d1a2e624c2926c4b509f6149c25a87c10f8a2a2c3e890c322e623e2893c4b509f64b9434486911f6e41cc8f3896ca17f42fc46f4f5192523d44491504389f64c743f0892893230db42cf46b38d6647a21e9c08313220f4c47083c30a1a0a5497349af85e60cba1e9c083132226bc1e984b509f610c429287c30786143414a92ff1f590fe624983f887a712d482186a5249a1a9425a84fb0862)) (q (ReplayFast.packedGroup 6 0xc6634885030a2e1a9416d86e31612402c3c78825104e3e5c96a87d1140611ac07f81010d8e00b406d83cf07920c6439a9239013a1c72365c2d3059241bc8518779129e0c7c296822312950e2691e86fd0f5a0e243c086ca8f5b10b4281869112ba0ebc8d687a10f531e5c9964781a47a140c1c487ad0f1e1ea48f28929124e0d0c3c047ad904a20a47cb87a5235a2a3a3d4c96d12ca2ed43c0d1ad235211aa1c4c503071240da37ec42d247a140c37e87810d961a444948969044617cc2d4925f0cb225b43f882ff0fa241d448b46cb8a061b2c4b4892d068611ac3d490270f1e25dc17f891b0d4e0a34848478f85b643d23c0d23d0dfa10b4284852d088e1e3c348892912da0b6c87a882d0efe1e0437c8f1f0fbe0bec94847818a1214b43c0478f885a17e491e8503161225b45da846b0f5e1eb43cc881922951bf6281829f206a0e2497343c78e620f0c37e83c7128a217c240c09f075e140c28b810305a61ba409d84810e76120c3c743c78bf20f1a3c9c7d122690f1e1e38503085a0f0c59d92550682249c1d787f523590f1e25b85031f160e269b082c905a6040c21685031026207440f8a8b16a21e4c3bf901102760f1c18f8487016e0e2237ec5030e6214241e186fd2042252c296894f05b643d44129013206649543449037124540861e182230fde217e92a89228fdf0b4c59846fd8e62408482786cb844610b42f985a90cb21fc43e887f70f261fbc80987970fda2a2c25b85030dfa1bec42f86cb09ae13240588313027540869b183c32042413c284852d26c92c2616d8b08a6cb140c1e182cd2016495449853638bf24d8637482c905a6140c380881f26bf1dfc85fc219063d41d6353828d20e9408692a892ca02b182c8d14f8ba09e40da3c0c5030f020b6c37190f5104a404c16687008f0348f42818bb512da0b3434887810df91cc69b090bf127a10cc049821d20424d7c39887ef0b421c0c3058f8b126e3fce04f80c89f173e2c80a809b1fe54d8685f893d126616a49afc5f30866087481087ef0cb142fe85f935d8a12405a9a9c41b080142fe9ae8921126610b404985f926a642fc49c5353878649528d6c42d075e46b292ac10b26a540863cb80930bf2495495f83d50d12408449c535d8a12405c499842d012617e4510881d0f360f541a08343167624e29adc60526b30b3479f535784324d5a8f2c30323c94d5e16685f9250e0c8a590c2cd164145363cb901322994d5625f852ea2cb44a409650ed84620bec876480789fe17cc34891650d8e470c06c8807025a1e5c04684c8a6a7039c284812d13a312e492c89d0a6a315e42b783a0a69f1ebc3cc85f907a14d3635c83090e354d2e35c830923d14d1626b81368a5b18a4223920f0a5a14ba240c5170901467639880c889030ebc04f841b233a04dc240878f0e754cae284932aa673142425c932b888614ba82ac6b906121c624afc1b71c2d0c6e281831b064224ec16685f912be246480cc28d05ae03bc82a495f84620bfc4b986a505b61b8c584901912be1a241448258a01b1a9c14686c692bf0364073896712be1a4480651a1851a03bc7f7431b864224ec49591a10635458e2d291628637288440f877f06360a44482431b858e0c6c1098904a62f039c94e517989c245e296ec25f0aee2d2a964c6910dfd415628182cd063a41547f752a989e204b294ec69f1f6941563bc84d70bf24152933c7250ea50dd61ba859ea467042427a51a98f4a1eba8d0c93b05a624aa8bcc4f3025943ae2cd818095e715542a8833f15e5423e2a1854b0b8d41be28b81030dd24b52832c067120541860219178a0af1974389502382ae48ca3b5c039208509be3b582e304dd3ffe94e82569e2b14fc2a086f6969b143423c8fb7169a468255ece091d0e06fc785462f8a1a039c31749d18972415c8758a2e9047046c27a43d98bc606d21eac3d5098e0f621e9c3d305c20b7451943d394b20b8c506432186420f4c411499985da4c5c29943d387a63ffc2f981570a1218fc35f902318ba173a411c9d1235226621cac3951045266619089d113322af40ab83d30be63c5255ec50902ae0f4c2f9863f07861afc55e90d3204731748118f5e9e2b3ffc6e64a358c7e1812501c4b1211526664e8832107a617cc06c8a03022e28d437086e912563c5419389989e2b03642f98a350dd224ac37186e1022e18fc1e1906512e641843028f14a0c30bfc830506584960afc19491d894070c841e985f3140637341908fff87a618fc1e186049fab042c37882c09407274419083d30be618fc28183c30d7e2af4869825114060bdc281832107a617cc35f83c313a218fc55e90d304a2280c12580d9241224ac3748a3588da259a501c3311ebe0b3c2d58b0914052746073832090bf12dc2d4842b20c90f4e07383d32552217a402cbf124ce367a1e9c31102620f4c28481570a66124c8a980e7241e140c4028fff10be1a44973895d128e240c40e8793214d217e188813107a6055c42f8dd2900b0c4409883d30a12055c8a980e7146a483c144885f0786374c0718243052a2014085812b20863f52402c691145a01c44b6929113a224a41718103100928d6073885f146a4aa41e1860525b92a9e173908f20dd217e188813107a6055c12892c910bd2976481828f122d217e073824b01c61a2406c932b10bd294624984950501) (ReplayFast.packedGroup 6 0x135c4918485210a1a24348847112510b9604f84fd096a10ec28887c50fa21f0c80987c10f3e121c24480ef0802101426a84d30762183c40b908505ca1a2c34787d30ee50e1e1c38232875b104c2518718870f12d421d85110f822a2c8b981030f8a1e443e883c306220eb41da863b05e6441c48885a9052604dc04d841306c20e2c03388f68527121c244838b070e1b0c364806700ca15ac34882930ede0d2a883d107075b14849b3837908ae12d421d85110f8e1fcc9b585a9096a10ec28887c70fe61f143c887d10f821e7c545850f013e0d8c95c9185080a0e1c1d6848906821b0c1f783f10d1217c408e8479222a19629b3c4b5087614443e08a8b22e6040c3e287d10f86404c3cf9367122a244404f84fd0dd204dc2438489080a4214344869108e2245a842d0850d854d9e08184b5087614443e387f30f822a2c9b38137013e4dae480822126d316ac2fa8658a6cf1ae417b84b5087614443e0879f090e4da49b38944a6d3122425a843b0a221f143e89369120216ac36186890d2211c44ae536985ee1ae424384b5087614443e0879f26cf027c202860b0e314456110864912061a4436142338466109421b89610c760bcc4a54233925a12d428887c1151645cc119891b220f18ec9b042f3876a10f48cf4233896a14449b3892d05e61ae425a85110f8a1e443e190130f821e7c545850f020621a4432896109fa027c09b829501d2120c24382850502441c202817b02fa241c11983ad0c16429c38d894b20960d3c9b4911507ed4da637485f110154d9e3e08a8b125a45cc48d53658a361894836446f89de0fd422584f309de11bc096535b884a13ec29287c115161e7c9ad43c786a60f1a9b1c441076a189428d836b0c3e41b42fe834f1f0541b62ad8f9d20d94d8635c82f30e314d6e1d79357813e45d29a9c09b22054d16287834d0b3a04741f85235a3a6128c3149234a3a70ed422091d2a673039c50252a9a5520fc2995c5bb0749269648f89a5121908ee11d80d6989f313c70f81871cb9148e2d48522a257044c895801ea16b16ac85a501b85f6406a991d04116614b562bc87e6a53b042c59a4a3d8fe228f450b52918386360a92fc47306aa007a92ac0230ad205ba91ec28d123111be1fb804108dd1dd63ba8754a4730c644f6523197e235dc0c38d7ea45303bc16b813ca4371d1c0b7521582d20594143499b85b6266a901c3191285470e0c692e2a36f0c4c18b8d92a3532cb46d7519d82d2059c15d518f837e36328b2c4e10e2945360d8820ea29715e42bb8ff8a26b1e9c3a18136a1eb15e430050ed8b3a094423850ad8a8e1802852c4fd096a04c41e285f3085e14948a687c28f5743d43d58a02a13b13c409550918aa61802405c2cb0e0111b6505846d082a202a11ac55b0d3208d2841c6a50dc6420c40c83c9238541d6026801ea09f12c49015037a31e0fc281ac691206d1e4e3c9831c81bb058406787650e4e037406d802d0cfd408621884c8a0330c0c7c3500b8a1a42b2191c2cd04320c8a408c43510213fbe1668db896a32d445174fed84460c7a190c5010d220c827c8c10315853e2e3c7882d0efe0b6c78fc2cd217d348e166821921492ed6111809f24512d461f1812487831424844407f80fe0f02296c52d0c52111c26f84e10816128c3894b318c62468a584c4b510352a3e06c8a038a02280a4bfc49709e91b164bf86c49413140481b485f90be2a1c2d789ee90bf16ac2d489e490b30c0c904485585921ba490d86fe909b10dc957484b8ab617ec413c3b7036617ba40dc4fd0a4d206625a92148f271e4c7f744c98bf2024c264831a902718ec22948078c5a19c23c9c77b08fe1e4a3fac0ef06c60e223f8c2e314111fbe1d793528fbf13c420547d5a53a41023d7ccc3185e02c46914389813e0ebc1c4479d813e04f23ccc5ab010504fe54580ef02060b74883813f075a4c8a3cac57906ad0c86166900a8637140c166923086330c8418c831a8e6b0ebc04f93528e631a943ea46fd843a1962365c5a10d121b0a1e8c77f0f390e2609e913926a50c66398850307120f4418c869126ba25a421982230be6497c3f7896d12520bfc80c929086330f4439887af0e6a0c649ab828d0d960bfc48a86fd122d1b2e36589290dfa249a39ac389097e4caa18cc31912da259437ec09f0836024c10c92bf23390c6637e885510b22574258831887a3413c1e846fd813e0ebc16d878f105220ac3d28ff526a6121c09e43d18dfa0e24903845f0e62142428c83c30f5e1cd459d80e706820f44365c2d3090225841118b3087a31b2c2818927125a0ebc04f841b0be60f443ca879915161e7c40d93530df6121c9a247ada06e427418e47818bda0f0239ac7af0dfa0e2490385030e62142439a87fb082a2cec07383410f020a343d682db161217cc4968f91021646da3d6c93102161eb409647818a061e04085812d011a1f7c16d8b090be63e423efc08d12ee1eb411185f305ae03bc7f647afa6ba0e223d6c3c321da247a3c0c735124e24c41d7809f0d4a1e3c41388290fa21e94363847b26a51cd628182c90902402c4b246fda6720e22365c10b0de245921e3cf9d09e90e2639883c3078e48f41c489471096213418c894f0d962514240892323ca252c2f9935a8d97212c4268319129e14243658923021614b44a5843305fe2444353828d100d)))) (q (q (q (ReplayFast.packedGroup 6 0x4ce448a859d011a109430983b31222031414980650b4e1c947d487650d1608ac1b446cb896a206c3e0879f1516145c3e986cb0eb91f4e25a881b0f8a1f443e190130f8213f422d867f0d221ecc37d86c30be216841be867308962442365c10b107220f428783c701ce24542ce8425230a2442317c2e7052a039c9994589852a039c30d435581ce167404882950a1e08941aa847904be058c19d827e86ab1a2437d86c30be216843398415088227348c289ce84ff143c8228479092612541aa828502f646ea053c521062204c4047863f078a12d4053895b10361f0454591f7122645cc31592ff1249029e29083110262023c31f83c5096a145c287827f10f221d440d87c10f8a2a2c3cf87d1014e484448f80ef0c5e042c2c4875d078e2594212809f230a1fac4a78361089611c41a684bb0d960e821e3c45f0a360ed42208625078d162625a881b0f8a1f443e18f970f821a442c440a7896a09fc40d87c31f2e13f404787d3014d135e28d909689a7109404f879f1516135c26991748fa70a5430d80d901ce422c4b6461b8462143c502825504b2025c98940a7896a206c3e287910f82409c43a88790a1e24c404893430c36039c2ce894f0fa60ed4220862d220643a405580a70922497a3e9c965214e242a13fc08f23ce09fc0479235096a1f4c073859d10361f04545879f0fae249c4868923084a03bc8c247d7a2e620f441c93288fa709fc04781310a420c4431f83c5096a145c40d87c10f861f145458f970fa21f4c3489341121a03bc3538589a186162436147d3922e45cc49447739f5a3c2a3b7c3b52225196628d83b5088218947c185fd0bf641b213fd1f7011f1964047897723e2246c35284b5052a25dc27e9077238e0b3c13f892c8e7f0ed421e93448e7b027c8b74659811e12d432c810b09fa206c3e087c30f8a409c80987d11fee10ec3b786910eba143499c80e70e7e1cf23b7d21123721b0c2d5890a8ebb245c8f8896c8e7b14843448b4d1f6e116421d873c8e7f1a2423c83eb07c61cf679a86f91ead1bf61f383df08151b9e053873c8cb3023c25a84fd10361f04545862f0876196490889a48cb312d440d87c70fe613f414a82ef065e169410893688c5f47c4968461b925244644b645a5a59e242a2d1cf0b080b3c5c0ec8e08870f143c278811907ed077e0be820c813b0e1c347408f811e1bc4290809d080a12d440d87c50fa2147417f891b03be430c483458989fa12d422d908b0cfe1ecc01685630b120df4267c5b5068e0ce63c287da83bf1a24348823312d10276047810b0de20bb416082ff0672077c04e845f0a1a4ce44c49302813b12d440d87c50fa21f0c8098f970f8213f417687050dfa182c8d186a30d8642142d485a30b4a135c37386e50c36133c48b80ef0139186e27e84b508b6422c33f8337005a027407580ef01b620dc172c7270f71027654585170f66027409b41df85da482411c82ff02161bc459a851d0a1e0b9421d84b510361f1c3f987c50fa21f0c80987c1151613f408586f105da0b040d581df122e03bc35386c30b52251c2fa87030df6182c26b82f3026e027c4ae41df8a1e10ec25a881b0f8e1fcc3e190131f2e1d7427e908b0cfe036419b802d025a02342fa821d0df619640ef86e70dca16ac2d185a502b61f5c0b74339811e0bfc25a881b0f8a1f4408586f105da0b0490486bf0d121a4430d83390a1a18bc0738289065609044088fb70e2e07e403885cf0e1223f230dc6910d120bfc378851d04660ce648b90b51205027604f809d0c360ce43f442e588be08cc27a869f067e0b9237ec4b510361f1c3f9843b0e051a3e212916a87af027c8b643658a1a4ce2172c3b7264508ce287810b08be4ce40738fd908f104e607c8284811f08cc172808f096a49d428887c1151645cc17b8521080a1f0c27e868f0a4212d493a85110f861f0454584fd0272122480986e9080a45cc3e68733020604ec16783650dfa41bc2f986fb0d120f5c48b80e70c5e3edc144873f12210f5e1eb92e68dfb214c42889130c764d3405380ab01221384279801f01c623fc096822120e104e62029173020604e409b82cf0d1f026c1b24405862204c43474365a0261ba41b289130c7641bc2f99307122e1bec24990d086cb1ae498a409181c226ea047c2e507f608cc382852106ca12d421d85110f8e1fcc3e287d10f86404c49284fb108620fc18885210be6101485286fb011e024426b86e70dca1bf48bf86591492168c2d287d30fca186a37ec48901da03ac8b186c2880b12d4344869112521434073862f1f6e0a24408892286cb0c44098836485cb08cc188852102620b94202868f878a255a202c4b5087614443e08a8b22e61f143e887c320261e7c08184fd0dd21a3c37d85f312a2027c09b848709124214202468f896a1a24348868f26b6254c1eb89128d1f24544ae83d7852a18ba172c3110a4204c41728365878a2912172c4b5087614443e190130f2e1f043cf8a8b0e0a0c4427e883f1086249449385f326b60ebc172913f22d6135c08080ff07ae0d9c1b2860d0df60244345868f1f510ec61da843d05e60fd4305911a870f121c2024233896a08cc21d85110f8e1fcc1c383b10c760bcc49185a90bea1bf21d8c705062212d421d85110f8a1f443e190130f821e7c545883f1086249c27e809f05ca04dc8c2913f22d6) (ReplayFast.packedGroup 6 0x1fa43e0884d1ede03fc23a89468fd71fa43e08f6f01fe036c1a9863512511fa607f81310a42056454587e9046a45cc8f0891e8fd3036c098852102b203fc498907923c224323ebc491226118e623a80fe8c6b12f422585c5069a16741d283a100a6377a312c2990c690d4e4268922846b040c8138a8b0dd62b8a07fc6cb046a03fc365863901b608d41a987d715161fa47c6809b0c4a24ba3f4c6cb0a42487440d87c3202613f449791c7026a2ab207fc7c101fd18e611a863886a7027c21288370f822a2c3f48a5f22ce296a11ac0db0d961fac1da8441046a444c27e8521243a149c3e08a8b102224ba11ac6cb01b61fac39f880b026214840ac8353046920469a98625820604ec170897886a7146c22f850f09e62bcc22082950122039c1d9812d012a025c00f83730c3e1a0437b868504b108d61a9845f076a1104312850f09ae045c08c83f107ea0cec2fd8295076608d2405c92f0206202c54587c1109a28747bc8a94901745cc48e47eb81b61b2c3eb8425106e1f04545892f0fd3040c56189788faf29349758aa486cf03bc1b344cb813e109439285110996131c23d813b22722652201c47f08051c6e26585288807027c89a8402813b027c21287250a520b3c3e0871b15161e7c305809c8f7341e431945d985b61b8c2ec881b08fa14542d3882c8bb30b6c2ec4725884a14a424387c08e1741e4381c7771e3d1c062fe86788d3f0c0c8d146938c5645f2347c1d5191918e63658975087625e407f87c115161e7c39e89630e7e253448485cf00e2019c2d68c548c671f04294460f8b7a1b72306ce09065637fa2c4c33f06760fda119cc6b017a3482099c7c9103503ae371870a81b703ac098852102b21b2c17f9001123a03bc437886b05da1bc428e810b0a1e47d409980ff12ea25ac10e87c708761fcc38180db0c16258c38d83b522e104ce08586f105da0b040d9920904722cd4287851d0c5e039c38082330d3e04ca1b3c6a91ef504de2e283a48203466c41540eb826214840ac8ff70b121b2c0758f6f01fe11d441b843b12d103fe41b843b12e903ae098852102b20ba48ce85890216143c36587c11516409c405829b01fe10ec075897681ff1b2c28781310a4205642c4880b08ea0a6c3e387f30f9a1ccc3e287910f82409c3cf8a8b0c72247c4b6887710e625dc07784ad1216088406d8965076a0ec4319894e81b712b43e687330f863e5c3e0879f1516027c34787eb0c1e183406d80cb026e0d9c0468021020203fc502872501b21a4c90f46398a1e3dac48d89170e7a12b448a83b511ee08841d889110c67019c2d680cb0cae0e2c04d92b6876308847c682f3087a0ec404d81f31d76023485940eb886e10ec7b580eb1136286c28d83b50dc6130c179860b0c7218cc383906d207a1a8c2e186da8d271a3434987b88b1316243eb461b8afa0fba2c4c1310a420564173810b04620afc37982bb052a09f4048919d044a05ec0d891dd0c361624071801f0a861a8485447d7826214840ac86cb0fad121e3cf8a8b013e04f409d8487216d1f5e287810b044a0ba48ce87d723ba1fa440888368faf18b440b87d6906f13f4294481789de11048748625067a3e742fe83ef0ae619ca3f4c2e90f8208948ee87e8902310944b1480b8f821fa68138a8b123a3dac4bc47d78a360ed4220897f21d1077e17d81df203d1f560e58e228fa7129414247b581c604b23d9c7cd0efe03723aec495050d1c062498b470fa90a0614482808d9704c4290808f02b119fe3cb90132041022e1dc808a8c5f11848f64613838a39e22ecc7cd0b4f1dfc78f45a58f9a0a446914523896a443a241d1eb04a911b60858231205d11ae2128a6288bb3cf474981bd1d9d116e27e8fe8878b087429143b382d24a521bec7c320260da627e813486ab0ed420742e59f261c02149c4f908d509fe2328463047d08ae3e19013026b1ba42fa880a82672cd459840ed859a17d479f40eb8876109451240dd858e42fa06dc4251fe5029e1668ffa811f023c31f80a701b614841888131078a47c448986a5096a13f440d9077238e1f0c16789251f2e0a54317933312a6036484540db814e023c06e80ed026a08ac075848323e21a9425a851709fa206c3719077238e1f043e187c50f9204cc41f88431252409c7cb90130fa21ed4845867f0d221c1c2ec80da845704d4073859d23e21c142908311026218fc1e284b509fa206c8e387c512461f443c88437052616bc2d241358d4a12d428b90e709fa206c37182250f821f0c3e2902720261f44383860b045624a422d867f0d221ecc37d86c306fa17c42d08135124508ae25a881b0f8a1e443e887c320261f043cf8a8b05de13f4422884101220a5407383550b3a09fc4918689086e460a076c08f014e03b406e4135889619ca076c2e7233a042c2878295012208c42c482bf057609f437084ef0c36036408e80e308da43ea06ed1f10d4a1c142908311026218fc1e284b509fa206c37191c70f8224348138707044a182c36586a50dc612d440d87c1204e1c1c28b84fd090641dc09987b50bb204d407580ed0f8a1f443e190131f2e1f248e391f1106e20ec382822b0eba422c33f869101b7037401686fb0d86117406d855f0b0e0b92115c6a50dc612d440d87c1204e1c1c2ec890d02161f3439987c50f221f4441c8837107620f428783c701ce)) (q (ReplayFast.packedGroup 6 0x162c74d513ba276359c0eb8d82a27707140e08d6ca26b093409251338cd21812898c66b0c09446e6c381c51b652ab65568d89038a36d2556c1dd155920ee41d8d819b02446c0e881bb1b05446e63d81b918e9360641d8d8118ee07146c950718a9e181a41dd117223641c40dc883aa2430de4035511ba22e36046b381cb1b05445e9889115a22a445c6c481b91b69445e0e981bd1b0544566c08d9b038e364a23bcfb308ed443e0ac8feea21b12fc7bc4443897e110c8f9919ea20f130c89950ffa23a01ac0188126a1fb43dc2544feb85b63faa87dc2db046a0b2485e43d5812617e41ea50e7875e4cb286bc6ad1ed61b523e3c28d0f8d12c625890d18d221a9486b50518d224142861c2b7224142fe356913c875b48fc1d650b78842443285ac4b70d2246aa859cf6d03de3e8a7dac0e71f6942b63e8904e8cff19fc3e150a58a4e4d7c3e6509b8ae61b5284bc15724ed055608282eb02a9422e26183a8a0f305a40b2827c8fe7158c3f9507782221bc418282c08727127424884a5092e16441c985caa0e741cc6ee8195189d41ce0b581a1189d3a6e0bb92c30b65306674d83831831210e14885af0d4a210a838cd811b2606fc6b4506f8d960c627f5c6e3059a3fac88b4fdf9f62178c7ef81b4a0cb05a40b382c494073e5c5014149820a0522831c219042a08744ef504598ee02c45f450418ba20c6442f50318312297a817c07f09e940a629e90ac841705940b3820aa04b0f9c302502185fa4092602d021245e301473650219bea384c0de8de89fe73c2c70b81851cb53fc6003823e9fd33d0c3608f389f5b06740c88dda8cc319847b5415582aa14247d64fe585d605441984133826620727dbc2f5265d3eb60948fcf1223038c4884fa9896610a45108f9324d50a063e08a8b02060b4c80880e905013e3622391049f031fe42ad4f7b89823de628481530a653dae39586ed22f9283e1848a0e9c1b1b2c7f74b7d896a43fc5be4da381ee202a6b0c301057d26ee18389ba9ab73cfc70b8d4d83863a52691c5fd0ab5322634d856f0dad321e19b91c0965b46a459691b71b492d4e17481b4966b1ab438c4b31a0ca251a1aec57306b91d3e2348fd70e9e1a52571cd77231e36e2561cdb5037e3622556c1c91b052a9602e818100b612a254ac1d91b35297e976816e94b7299c2108a76949f00348314a4d9b3e34240598c82949700340028068948b49fc94c81dd038e321a51fc02b005e3582512ca25005600bc6ad4a259a9a00b47064a1d800a05ca50dc4f3029d273e2b985cc939b0bd491b49bb81ee02b44d2c105029d09be354826e934336fc93d8da29337061c0cc8e48932b25b48b48458931b311c1c18f2c93130064005809892ff005c004809892db130c260845892bb00bc3c285f7068d0eee1dd8412925319243278f64908712d490940c9a512032241cc8391085249e182811122763e1c25390fc923f3fc43614917922e3bac3238ee2922f192c3248f5292230474818490d8abe162c1c2864d0b6923e62b1852b11370d1c449c7850e9921de2b6921a907735b40db8d828d1f20ec347487582221bc47c0904690e717ac0da486f8a3e041431742a990da40a45be42818f821f343b8877f05520c74114828090db12d42884147820a3f3c8ad814690d71304428c5090a5d210e6b48d6b034a35ca41fc105029520ee41d883f0396073466e483f907632f40eb92ac907707640ed81cf196d1a3e41d868f19120774956468f83a61a3a41dcdfd192a074470948399072066c0cb8da8907336640cf8d909037166c8d748178f3e2a2c9ab47f789f610c429443ff8fda1fdc3cf87c90a521444263847b07fd1c6e33b8675080715bc2e6438b884a0e2c3e0871b0805204628481570a65202e0a98f6c8ffb00842af83cf0fe70e0c1a347eb85b23fac5dd47c785a23f92241c48304b11cfe08182d302751cf635691cc8e4b2a2c3bb80dc87af170c2de904a87171e7c54583d68457087c8f1413584561484098815901fe04d42128437087625141c58960826b036c1158725124e03fc290813102b213f429484fd0f86404c14c813512c11c9607f86ad0e4a1f0441b44038a52144426384028e4b027c545879f090e0b3c38c860b22d9132e24387c1099508ae3658963084a036c49780ff0a4204c40ac87250dde1cf427e82f723d208aa39ec1030d9621c443684930d72410448e80ef05ba293c98b896a8e4b1b2c06d892f01fe1484098815909fa0bdc38a86b90e4a0b7448e422b8a5208ac4ba46b5821645da31cc99b131918ce26187fc852712b4149423d8d6a08f226cc4b509b1133619e889288ff13f45a9447d884213321d8d0f507e10e2e356829b200d0a6635689a081ff03fc23e829925d625dc23a896d06c33dbc27c822a86a70df4288429988fa03fc06d8353126204c4290815901b6143c1b08929125a12b427c8f6f087641cc3e087cd0f8e2434545879f0e661fcc14c873d124e0ec447c436181b61cfc1b0892d124e027c27e91670c650d8621d842514950d4e06d893101b611f423f83530f821e7c545892d0e7a249c31c8929095a1f3439987c50f22409c37183b512461fa447c82210b5a032c1c5809b06c11fa6491863580ce23e21b0c361090a4584209447f887610dc51f447d81fe1fa43e08f6f0fd6202c31a881b08fe11f484d896c9017) (ReplayFast.packedGroup 6 0x3741be86ff117a12d4212851105521f043e18a8b2026222425d885d09f240d245ec8bd01b91bfe06e86ff117b205443044d989b240d23c8c6a706761f1c3bd87d1201a413c3448aaf11991bfe1be884910b612d445e84250a221f0c80986e9059213f481a86ff0d121e42557c4bb241922f63e3877d0f921094436488990f2147435c91cb235603a48088830902b0cec005833d002612fc2278aae89b32054827437d844221c2140c31911890376140822101ba212442d8889117a0df42aa85430502088442480dd11121a8484784d915662be446644d990b6088442480dd0502222445e842309b20d4a45ec8bf11b62354467841d23aa1a448dc87c2911321a4110885b11120df646b88c108460df495748898442423c19d850d0dd20b2407384790d1222247fd8ab291130b1c79c46c5820a2bca140c0dd10920884140815322a21004438886910ba20f4164822315ce1a4414682d10d890a06009822110b6006405784010aaa150c350908f10e220c4434885d013e2b9c3488d4081bb2124110885b0032004c06e8889050202bc2aa854308021a84438885d10621a4444ec09f1a892226284885b04420a7c2a8855508021bdc437889d117a23242408888917b14242aa829f0aa21bdc43788bd1102222c8518882917b148418c8852913b142414f84610a322bcc19d833f089a0fc408c8fee911b086487d40dd9092037445e822111820b24374833b1ff61a243488b37117503764308fa901b91e4619d8b37112d037643088490442037442687c320261ba416484fd22b9037642d884910c210748f582c7053e154400c81b510b6107425982210a221f143e687910efe03748f68211063e4d2c168889d214e22328f6c62b0a96004c104934b0301037616780dca3d70a7c1638551003206d4287833b08c22e4c74a8f3515e636e408c838719c619ac0dd8ed0a3933a5476881bd1e7d457637f86890676232434888c3166f039c99b4b05968e2332557c069074528be25d8b4688ff28bc1298b04880312e45a34281a4e23de2110c2811092216c8ae842508fe10040058013044201ac427883500ce2aba110c47f0d5a147426191cb0442007400993610e320be407d422188fe1ab428e84c323962cdc19e833b0026002c03483a70b42216c8ae84250c1621a441a822107fe195a59bc4c30676002c19e85c522d60e9a557c299239111fe42d887922ba13f48e38aaf08fe109459b888105e2040444a4b3790f2457427e91c70aaa0a7c2a886f70a1e21bc4184aaf88fe45741408879053e15442aa88ab0dee13f48e38aaf10f911fe140884922ba216c43c84fb075e2cdc23f8868a3c70bc448d447f85360f0c42d915d084a1004005801308fe1b5c03485c508a220d44278ab780ce314223fc85b22ba0f0c20088790dd61a7455b845108fe20c421281511b893e662568f98a3c3216c2a8854b0c7e184431e84551eb1457620088609ee347543e1879709f2439a557c50f10dd29165708a448e4b06041074101820242e2289c1f10e2911fe1d781030a26217443c915d0e763e42200c281201e2122140c2811062040c169885b013e1c9409d428185023dec43042818802216c41881030dd20b2427e847f10f21ab418487c105022a2c7b8883c86134ac4557852885030c24140440190b6100427e86ad08ea21748f087c320260da40398868a3c34ac48ea8aaf909e10542118aaf10d1100614f885b0aa2155437484fd0dee21e416a810510de1434287885d10a612b420c83af2496485c41087c1107a1214183879f08012ade19d833d0986171455b83a6a28b130482f4401880203dc8a251cd8592482a8e4c45718a1470619d833f0a1e0fba8ddc6ad00e518be28c8509021618ba8d7c6b1235d46e68098a08a36f147c088862ea1071a4427e84b5210546be28c84c12395458e14d8fe495872b0c8b151ab8a3e03dc8e544e589d6139425440c9819214928d4c5070a5d468e7e4903e8ac315841c18d82a33f130436a519b83f60cba8c7c50f025546260598d34a257137c2095123807e05ca5dfc0b3177d42a685890a8a17b125417a880a825f0d8c20f8611025e448a75dc0ad23112a9e94e912a903713d41ed912889a308d485e448b852a2a9a23ec47d091613448d947898022005c057820a858b1e2440d42bd857a0b122f7c4e10bdd39366be819f1ac9065e0cb8ebb1c9a060c7014197832e37e40c58ddc832f06140cb8e40a30b06cc1625183a53608fc12f800702e51fce01287f28e031704380517f8026007407d91caa2ef3eb46044e3b8d5a2cd48e48714854b38c471f82a51c750d660208358878f142c1e340e582a20bd40725155844a45528bac5710d4215242e64147820a3f3c0a38039025145c693392da8d0315bc32d860084b71a0437b868504b545be2b9915e84f712a413d90eaa2db162c0ca85b525863da27ecc03d1fb244a238ec15f00f6011c38e513f8f9e18627ebc1a911f917de0ca85f69b1700c495045f78b160e0c012856711f214ac2fb92c49acf359c0e38db89b0700b47eb4d67a27e359c2f88aad1f8a362c37c8d82a2d7013c03451698312162c02592c687330e6403851678b16012c74d4c7586f20f8c8af422f819e08ba556caad18f631d40e38c80a2c7359c6ba81c71ad945862348dc095872b0c89fc1d9252121de43b87daa27b))) (q (q (ReplayFast.packedGroup 6 0x3760538131013a1afc42d85550032150c00980dd09ee22bc20086a1115a1a44057889c89ef037424480a7013a13dc18c88c505523e2c46c44f7891218bc37880a7013a3e2c43c40dd813a029c36580dc89a712fc40844c7811e0376053813110b60064009877a814f037405388448443118457940a7814e0884430423582a20bac088814b20ba21d2110c831046a20c40a990531061029e41880a701ba21140a8822087ff3fe412984728613091c124847884430bac923901d0442004c005806b0a42027435f885b0a96150c184822503d6173441a86c508ae10940b98c4e8613002c009806b0d7e152c2a181810b9a20d40b98708844328bc24482eb013a216c005815110ba0884429841914160364844812520864992110d24f01b2109450540a7906203744228849014e03f404e885b10f22d1c25d8425109e13f44218834814f0884053884910ba46dc370809d0d2213f435284b50a4e148c7fd87c5062642b2053c221013a03f445a8511236e1b84053809c844303f4287822110b6027425a830924961f0c80984f70dc64bbc18d88ac8613027428788ab11861b8c34880a6844322d4465885b013a12d492587c320261444590413d8d2222ea07ec92720ed03a611882950905027604e82211061027604e80e910910276438900f013903a606e884501d203f417f887881d30b6c04e887101fa46bc074885b013e04f207ec83d013a088443880dd06120ffc45382d70a3211845dd882b1fea142457980fd21c90ffe26085190d5a45fa184c871218a21e45dd882b1fea0b5c077879d10b5027604e8860844302744308f7b10e10276184887101ba216c00c8013098e02bc04e83ff0441132e356869e8443132c27e8425044220da265c8a1218a232a1ffc4fd07fe109437184d3106e3a8c3e1879721ce228421284cb05b622548ef88aa89a715442a188811312181c2fc809318d90ffe04f888106fb0df44c485f9012633fa1bec5510a86181a04ec37d0a4211540098019015e216c21280dd0aa2150c2ff85c909a61ab437883ff1a761ae444388c709f6027235cc4250d72132c1c582cf20291ae62f9888087ff109404f8881110e21f434f82230c160ffc52444d38a8615442ff852108aa004c00c80af10b6109426990df1a7a027c443437d8a4211540098019015e216c21280dd0b92400435c809f1102221c1be888a8d73150c2a885ff084a2c6c69d45c98a8615442ff88a110f6228c04f85f31a75131e4388309098d134e46391e11195131e263885b09fa109429487c30f2e134c87388aa89a7216c06e884509fa109485f85290f8240843e18797204e439c4658bbb1129131e8b1848886fb13ec97e430990e2216c244837d10ba13e400c8013098e0c2405786ff10610c2642d848905520df442e84f920420c248b18848898f0aa406d883102a24084184884886fb0cec073837c89130374422437d8a162952184c309107a21e43e0902717750aa6378851d067e118408591b0846b12547bc413d827a2a2c38142218f860ebc3d440dd81ba0df210dc6911199037606e8221053e08d410d81571a0626240ab8543102a152c0098489066a049412685cd052a060415444898a12055c29a800b0aa200642a1866b036a05cc52242a98016004c03587091069086e430821b0d961224154829f003a155411f85510032131c16781b51341131e83e80dc8913086c11a80dd23ee0aa627e87e110f108d6434885b0f22108c10d86cb096a0aa40818131067a0064009886d0f821f0c3e28a8b046a404c3e880af0f3221e404f92f50716134c8d988170d7234140748489098e115c40085c921091e668b9883c8f230aa4430477b815e1bfe04f8d088d8b1b142d485af11211b1645f85ab111d0aa606e8221080215542a186a100de0aa22e4c69110b9144634888d2865b1a44467406f8802055c284800b002631740378bf10d222cc2154c0dd02ae0b2c6db421b9062086c06e885b055208940a8925b02a20bc4082851f053e118457986e909ee1434287922105ea0cb414488790a22226446682df21a1144628882df112e420c44a45118d4a43444108419118513367468e71039637b21a9c1511f6d0aa606e90bd1ef1086e06e829f08c2086c28c850905522e1436242a98442037410d84010aaa150c44388830d421a44154887f211e16a47b142a982ae1bfa10dc85b043622144438423096a0d4a10dc2210a86152c2e480dd05521364826821b06220cec005801300d2491422b91c11506133458d8f4e899b217c3cc84cc89b315442a1860085530374178829f003a155411f8151020a147c2a884610a862bcc28785ff055220fc19981e5163639ea154c2f501b9086e06e815124d90376154884910b603745da886881bb086c154837d01ba088426c851122a21bfe8658881110e15442aa854308021a842ff88830d224712288c0dd09b20aa41be822102a63e1444088870aa215542a184010d4217fc587888289b31444430421b85520df4424885b0436027c39f8a8b0eee2ed43e3891a843720f428882a906fa0374424833b0d4e0a3410d888711aa054c86588c71676140c26c88ce8437212406e837d0a220b4414686a704361dec3e88831221a1e4482784ab160914461be88490552037416486e906762c247fd87c30d121a448098aaf06d2233a154c85b1092) (ReplayFast.packedGroup 6 0x107c2d4812e8caf0ee481b4611970a0fba097c6110cae1fb43cf9027025d37f6033890a891300b424446b795b21ada413c6f5104d23e618888f88693158c1a4490d8c8e3dda43bc19512191c4619e871080530f3c01446878de61a1a362c00d0d8918a6311861d0c5201bc2ad414782a2051a015c02b10ed2f4e2b29168977f105c85a497b97a6411405b8bbe90973e744bd884a926324c416988f49be30ff442e4bdf81662f7a6f6c09b0fdd379687b8d4499ef08dc0864c59a0e63142603ced5016634e25a7c61118b11c462a1855519ed134619e833f169d087e10f84d0847b0bec83c823c857b3e7415e855a847b08f417d922d0e2205f40898c0696433e940898b20980f08c491682fb02ca301a6eec30f0c723c9a5abcb571b6f18c434f477f8efe3fb26a2c111060235126c4d0490c61360e314917c9a8b41948c64d419f3a3e023fcc6af20b23e743fc4655881a01ba2f9c5f30ca934ee2dc8676840f05940b382069a473f2430044d185b61342684d0592595341616c82d5141933de541833f23fa01ba65ac1db18f532c6145890a869f0fcc1fa834f225932a621f90e8994b079474a43179e4e0c5c7854c618a0e10fc86d4c5da13e367a182c305208d295652a8ed094371c6438b84a714350c1618284a7223d313e6bc8d99032a2fa2619c3db07ca13d2610c91905162412318c63b00de18c2608d04b22f9302e75c8ec304ce38fa20ec41d129519562178654941f0a5c5074c079f3a46142ad4c05a35a44e47c84bbb885a3142185c6ad25660c2a5dad30508a92ea627784f1057d2e8627084ef07e12e7e05e8d90970b17ec6914b5b8aea15fc36d4b4f882601ba380c44b0e012d2628481530a692d1605390c90635249e49388fc96572cac5a28e1103ba324a5a2c1d903b6336a595ccf71c4a075c79b46bd8312301a162c2c50b361af2590c50709ad2c7e0ab8d02961f43345fd4b078312392a582cc471c2e068479c4af999c63cfc579c1c91d292a1e5438183030e2be2161c4e305852b9e77a8e2f0332316a266c4cd15e606fc5734af395e6383a57ccc23037e3042309ca551da2184c6614a5594aa3a540e88cb295e713340dc8df895cf3a340db8ec692bf450c573895f1da12b9e90c81b91bfd2b6619e833f081601ba568cc0515a22b640dc81d31be12b666fe81c71bc92b46602922f03b23bda566cacd15a232d40e98cd095a307740e88ebe959b3ae466481d51e0d2b0611b8fd2955f189c2dd867689ff02045a9427989fe09e2546ca830ce12a1e5438e33036e38fa543c1cb037e38c2541c62d00de25ea52ac1bb0372338a421c84316b62b440e28b449087210c5a481d11599210e0dd81b915b120d641a8a55150606ec4214a8394aa3a440e88cb094ab074c0ea81bd195129266b38d888b9b1ac485082848b2316442e64a0b90e613d24fdc211018602dc11949ef8a7a44424e8c10b058126d64da8e4d1af526d64da8da9030a35ca4dac189032635aa35ac255220204a400786b4935f10ec21889ee93071ab438a495d8a1214d2493c8ff0686240a388c23102f609f2361c4ef0e22104a343c2390d0d0a4e3e287d10f863e5c259829307061b0a47cc8cd1f5e0a2c48e48d989861ab486c48d381ee0c1c8c640298ace00a41a348cd91f63ebc48448c7951a027c4da47bd8f7a48842568970854f3c9c1538ef8918705940b38208854f0a9c74a48bd8b16159474d48b5916a302245dcf930df522d645a8e5687630ec430248b58342376a453c301231922861cb910a913b178c3034899938627ec1718982912b22545d2489796022ec42348b9a912b2ec43608b7a912307545c3488f8df22ea23b0c1830ec1222e0c792d691132e7c37c8ba08ec3063c59547598eb21d841174887867216d2442c03725a9220e2b281890b1616d243ec37900e121ee0c38a5e8f3b0e0c3ce487589da1374096446180621184232807d20e921b64368b2f038e2c7a436c1d9037e2d3a434c48d2639217e0c3885d8b1a289c42dc7750c31214e63080b91959210e0dc8cdc906b20d44218ca5038e32da421c1dd039239b241accbd1cea07147654821886e10ec543481788be26ba40ace691ec6065462d4279895e420213bc27704f21392400c50f206d1fc6219843b15091f863f08cef1e920f347a647e18fc23d5c1e58cfe8fc30f241e78cf485670ad415947c78a1231721abc357234a426a3d4c4fd096a488c892434987060d223cec02511f11e662b6895c814f140c053479189f63e62362c0190d890d2e2b6834a8ef71ab48cf46818bba1a023a7c56b1b051c0e04487808dff2b04037420b960e01ba0efc20b03bd11be270846e84df03bc13746c5802e46fa35cc6bb203518be28289d08b930b6c3f8434b805e0d2a11ec6f304791446287850d0fcd13de70281951bb1131e26384f71bf2063c70f44f78312060c76e44c79cba39040cd8ddc891315ac3a743ad875a12247bf81a50346302a244c3ad180e38f40d38e4e875b0eb4244818d031e30ca244c3ad1842065475e43ad8316064c0c88c28850330dc0c38e0881bb126c27a40a78836439a04ecf73094e411a047c30d0c7602b41d6406f81ba1224053809d00de0a04430850f096a023c84480d920a2430442e4281813a029c263806f014e0a0404e406f813a1afc2aa854308021a840ab806f1ba5)) (q (ReplayFast.packedGroup 6 0x15d4336838f02e6002c903803f03ce254c6af84691e86115486981e50b7a0eec81e48a78e8e311a416cc4719c6385c0e08e951033079430ac0b11a690f4e0f58d3480f301e41e986150ffb15ec44e8a548ff7092477c479586fe0d1a30ac079254d16c62c790c687a7338c03c8ed103aa3cfa03cc07119c61e5403c8f3f188e19ac3a340798c7e311c0398521017e3cd433686651e8201e41fd845080f33ce462380730ff617542c3855f00420f3c1c187fd116e1e0c3c58c870f9e1f7430a85b50b621a9427e81a90d16206203bc07900ee0f4a3cacc4719c61e5403947fb9e5a076c7e08e168f2b148422c8747817e3cd2398c57922bd18961c283811e7245bc79646038c06178c4af43d3994a34d21e6c1db1c2d0e5e1e683cf1e6a0e5c79642fd8d9a2a92039c2fd0a1201cc416901707a63b44312873126221d1c4af47318e623b423a3c10b0a1201c4623874720f600e401e862f124e3cb23a3c1990346069c45346259e7e3b4431291c887a7142480b807102162e3c5c983d30cd619a47e487fb0f2a3cb449392bb16090f4e284901700e2311c0858f3f0e8e239c72d81e903c20aec74a83d31f6628e4796847f1e862cc423488ef848e357a473c187032a0644453ce171e723c2c98692d28e8f311c3a38e950386072470b8ce3261a3ecc79c898d0bf227923a3c63f03c207940f38e5b1a6a3d042ea8a2710ba1d341fe87471e6a19b479c85f71e5a3ecc92a8e16905b3b544cf4731948e338a312c1cf03aa385c671803b20f5185e7968c471cb617dc79c4353839e3b42191c1e71a990bf6312807306460bf484c82f11276185c0f29038864738cc312807306a624ec1808731210e3c9c8f28c2106460b6450f8a2307a31b8c5a24323953a2a8c19183d1014d1fd61bc84508c4b01cc7198ebd23ca0ba479386251fee4d1a3c4c03102591de601a92a08c4b18947688215130918961128ebc863b29c453f834314cd087e186862b1435023e2348b3080e7087c18e821f011e01cc31283071e4e0d4c49d892b05aa25ca312c073043e023c3128ed1043236e40a8893a8c4b089431281ef1e4e1de449d4625844a34d449d87790c4a30847938f0b03d2396c39886bf0c7e0de42e28f3917a6385c7d9824f049a0904244cf2d1e86357c77c867d09111dfe525907e80e7023c9a5821f011e01cc8dd84a7209a189449d474183fe19c2398c071120a2524623442b931a3ce220fcf2d083e338a047c21f011e0c760a98db8811f1cc410f896f0e823cd418e89bb011d0c762158a84811f023c18e87411e6a1dfc3bc8f271f1207c41118ed0885710ac3f8477f886629c23a0c08f063a2e3c22c89bb0f121fd44b68db90ef23c9c0a190cf0e82296450682230fd51d0635187410dd614543bf882c8e832a743a08fec8ef334143bc8a588feb0c74047878913761fd23bcc2d114651d063a087788feb24ac4b88973247a40ea3c4c9bb14e228ec50a8a81217220943a0d0131eb91cc622a8f350e622a6c20d8aa08e63115479a84331ee50c760a88db88533061c72d421f9dee0a6475e8509202e0c743c487f50e6221ac2238071188e087c6fe80670c6a240460288fe843f253c491821f11f91cc675e831d0f121fd4284901711de040c1698741114e1cc44b18959180a25e2398c31912b61cc44a848a7a40625323a0d017088e18b479a852f0922104404d874101860304623923b19c51fd6284901700e2311c3d6c93300ce23ea3c4c509202e12060388c47063f239c03388de863b4d2c18e8ddd147a26a218ecebd0a12405c31f87050a5a18ac0378f410902130459a82cf0f5a1fd418f87891ed6435c8c086710d120a242f8928706391fd63d6862b166a0b3c2968933126a243c3fa89368f5b18ac59a82cf098214b447288e300de18ac474882f0a063dac86b91810d120a243d644819d7a14b44538a57090223be497831912491206477896309022562477c2d302060c648d08912914f2394312c8f9053a3c2a30bc2191da10f4e0e18e16863f0b3c10881ef03c607a418f8d351d2a396c3bb804b00f6176c2c68a8b0c2e1f943f187210eae05e48b981ae86cf48e4500429985323bdc1b388ef044a1894768900f07a6229c74d85c51e72069448248efa01e23ba1b3ced5053223bc52181031b723dfc55582e10dd60d9c7bb42999dee0a644aa4e9b80e2311c0d189049293019c4a449559daa3bdc4aa8985044a08547684a3d861e28f479349a993520c3c4c78e431e4d295e49a8319127d290e521831914ad255674d89549f2307046714f8183da396a7bfd06f12a93dde79382ef14613dce22a8a97084e3cd2542c459150a10e479a4ef79dee267a523c071017a311a4cfc22720c63b42498ca4711ca267c16a8930933f18d44cf4a47948e0b6c4984a4792820b844904a37946e29d41698a46946f0b6c1708a369def38cc76ac1571b7138ce3028e331e7d3b2e0f68ff29d7b05646dc4e9b863225c2748c53f1fc139ee2a08fbe9ceb17ac37b4e699ace36d272ec3b71f622d4c5d44e4f839a35b2726ccc91c02070473f4cb59b6a32d46b64e3d999238040ed8f069c6717d42fc8a9a831b06346f14e318a8241c270fc5f50bf2255a453cf0b224e3c9a3bac111114d05de2ed80490b1a05dc3ba8616970b16bc54847ed8d823b2232bc0050cad107e1e78f3e825f) (q (ReplayFast.packedGroup 6 0x12c135826d83263c2c1268241062e357a135c15d0c82161c2ea92db227a1d3434587b682db3cfc2ea8e170ad2076c67181e503c234d472d816d1e7219040c4839b073a3cb20b6ce1703b6338c0f08e5b0b1a079469a804b03c63c9c2b485d507862e345c883e502da028479a864307fa18643f287e30e421e1c0bc826b04da09a41a583991e590d2e0ad833706960d1c3db84af0d1a0dec372872887cb15a42ea839d1e5a0e6c1f186431e690e760178a5e80f33d0479f85d500020f0c623839d07ca3a540af81c919c64c3479c855f0b0e3ecc796898d00f2009464381a91f8a3c2c7a182410cfa3be21f2cc471e7e175402380010786078472d84091e72157c320819500f20e6c67183e50c291026023930d1032338a1cecc471c2e0e742048e5a87370f8c0f2839b1e6910267a081871e7e070c74a80230ad20f9452f8d3487cb0794023439d9e7e385c0e180731d2901e662380791e590c5e77c81df8ffe19f429d40a1873a01c2039c1e1008f01cc023928d03be028479a80471da2000470b83171e72194c953895f03f207fc1f58e5b1a6a3cb41c7c37f17a50c5e023868103bf028479a804700e6000456c928d1e823b441e18b8f1726385c953895f07d63cb4017856d03be3ce40cd837f068e0ce497041df87da0f7c39b82b30062077c950820c83bf15bc0b3805125e607dc01887370226077a050c07301424a3402340a1808e00041f392a6808f3b4479f838f062e3cd47688047239207fc05d8d34808f028418b8f351da23cfc79c864f008e01cc7a085d5239202041f28e5b031e37c43bc8d3487cb2b6401a816300a2007c0b9853d0122060218bcf3f01423b44023807300020e3c79f8f390abe3b44327803507862e3c5c983e507c60f6c7968317239202040fc81ff0bd2396c69a81fd036a063c445916702161d3440d87850de60ae4204824f049a3d0c3ff8d5e88133c9c72d8ef904d2058c785827d1fd2246c2bf8a82862f3cfc79c855f1da2193c7a086710baa0f2472d818f23920c5c127824d1e86418c23c829b13f90c5e0408f411da2396c79c818f171e2e4c78583171a6a08348b3885d05661afc7f483fb036a094c99d847f24c10c5e76881fb23360c5c4ef43c9806a4c82050c047261601ce7688c4700e6028400083e7017a338a039ced11e7e01cc1c7c1d519c501ce79f8073188e3b448e480a1188e00041f1838f1e8207fc05b8d34871f3cb42b38c4700020f0c9868f39034e01e64c687f306720e3a039cc470002011c9538ed107ce0282014c90d07a50006039802900021dfc9888078873737c469a40799c2e0f2479c8565160a0e6c79a8c4700f22e3c5c98409074a00f42bc85111f9644a2204c3850a4200ac39887f10cbe3cb47a085870b6a1f6c3c284310fe50f268998078873744c403c427ba4f249a203cc07900763b4404c807d02df34d405b8c4680f3311c76880790143030c79a4079988e3b4470b81990046148403c8f390aca02841bc816f0aca06643a487bf016e4b8469a84091e81028670b8565188e3b440cc84590cba3d04398898d25c21f643a580b712be0f2469a40798ade199c301400180521dfc000407594960262036d16b00da0e441cd827a808f3cfc76881cf1c2d00ae2188820800300a40398c4700561e649868f3900ea06540d48fc51f66396c7858f431e5a0784120824d066e00940f58e951df2357c69a815f00f6033c2b08047000101d662385211e7e01e41bc930d1e72157c01d904301323a5403e8d35008e1d3c72d858b22da3da431f85f70ea61d54796872d0f7e16dc03a864d1e6901d62c0803b0a22026408480750a4211541fd85e701421b2c094474f8076026400690431e7e4c3479c855f171e2e4c7e28fb302e63d0c796853d0a7e15040c081e903da4cf481c8f410dee0e3c89487db02461e143a78d5e80f33f04796930d1e72157c01d904301323a5403e85d71a6a01e405c8f3480f31164228863f0cca01e41fd8f410fb2161c89f4799805200ac01d904323910d4e048801e80573cfc01480731c2e00ac1a943c9a38607dc72d402b9c2e311c79f81c31d2a00ac0c3862480573cfc70b81c31d2a079c7a08569188e14841e483790ffa3cd48218039007a357c79687991e7200ac1c74799a08600f4796837903ce3d04336845507f617540f281e11a6a396c42f8a270f321d323fec1c31d2a079405c8d348c4b078472d43c99e7e15a429083c91e6a410c22c8039007a357c796802b00f10f261e48f2d079b00f482143c98c4a3cfc1e489e4871f190496f40798c7e19b43328f391e820e0c96f402980523cb403c8579071e4c243fe439797a6396a1c7c0291e5a0e3c02180790af205ca1c7c82d254d01e679f80291e5a338c7d983cc8053338c3fe8029071e3b42014c7fd005201e49468f3e80f31ff4014807919c60e5c4538f35073a0e6c79c81c926123a542bf931703c23d0c4a98e5b08d2357c1268f0b0dae064c7f489f0914f072474a81e5016a34d23fec7fd254d102632e84088ffb338c1e68f3f1c2e070474a81e51a6a02d48988f348053338c0148ed1254e0e3e0ea87fd1e7d00a603c802922620d0489983a4805320b46238ce300f20de403985211e7e159c014878b0fba072474a81e11cb6229c1c78f39032a162c05885b51a6a19040ff8f40871f338c79f83cf02c6) (ReplayFast.packedGroup 6 0x45846e944b78f36207223ec363096e145c07786a708fa1e8a2e4c6390b91140e280850286b73c6c4dc835a90bb041442e801321fd217608290ff149e000c008804d0735216e47a831912b5214e5f48d99034235a2416cd9518fa02f45f6481f97d62e7c63c45c98b924bdc50b45c98b92207a3ffd0130ffd20860ff9246903f390c4c7479b8f360f5240cc97511e20c644ab45a797d2365c1c18d9886370c6c2d3881e8a07140c4a940c1817603045de480b817e318a3b1c7631199202652b88e4900314240a9880b092a14c23ffc50125911ff6284815321de14c23fdca6b085a29ca3f9c06712991fc66fe89ea8fcb214c05880bf1a311f8e562895e8f3318543cc44178a7a105a3eec7b5100110a66449059200d0d261a48a70882f151c30341c183822f1a1a4c417085210645314025804a0d223ecc49109464aca3e7c3b320791ede7458d5108d23a4a3cccf2f187a0e0c7944795806e0e820e0cc1503822fea3c5c07121aa130c3c3c05307411e160dd8cd88ef3143c9544655867a0cfc32a4757809622f23aac4a50b3d101e2038702839b2c9c5ac81cd15ad1d4e03e91368e5b1cb4092474f98e2335c2348ce0882f299c20b8a768e97384466d81c11d1d1d2689d8c7a8e8f10c44eb472d825a04140ac416d82da3b2475c81a9184501e603c8df5184606847644729809e2022390d30926161c7e2bf86d68a271ab4289917c8e1f13848a345978bca165c387863c8dcb0fdc5da46d383da07a459a46cd982a31040e48bc68d1b4234833432383ce078c97f83228d1739fc78381c31c011a0621c87f08c3318648bb8e4a8c3318640c38fad1c0118665fd8185186101de1c180768b6f047456145678ace16dc78281851c21185630a8f2b070a30ea30ac37f070230fa301c42d086227a22c5c58b1e6d179e5fd8c41038630522dbc5b70acd175e7448e0b03863c8a2dbc193031238022b5c56b1169076e6998c6703b634322dac1db19a9162e70881c31d1d15ae2b58189032a2fea2c0cd0d0386345a2b5ce11187e061c72b45679cae376c0cf8e4a8ac33cc470781db19b114ee21b8421152d12be1c18bd28813162c2d943e5a61a05cc14d91d687a7012c0c4913c873f0564734439d8a3e43f21cdd0f71f450e6687b814e80ff048403f8028872749dc08e862e86f70ae4342823e86b703e41414353995212441de43478076010c1fb4059815e015402c43399f0e0c8e4398716862f1264275871285fb0864458426d82ae0492135c4d300e1077e2ea8df080ab015405741a397162dfc2348afe82f705ec1a9416d82da30fc0d18f0482db069c0d28c3082bf165436982fc82bb073c79b406d80a200c4036407980f22fec0d38e1080f3066c0cc8c3e80ef15b401783470672220a039c37906b501261598a0a808f163442d92e28053048408c84f48043059c7ce88728003011c01080290cbe17747e88021008e00a432f8b8f1726385c0008ecb00e6311c0f68e5b03123ce42b783930c6e2edc1cf86cd0952012474a8f91006245aa039ce17030e3e02000ce1700520084023800100923a547c881ed1cb6385c0f98d350d023ce42c5807311263da2014c001008e008479f80291e7201e403b8ce28143076c67140798abe0f0c0f38e9502be175c1918e1700f23f147d98f431e5a0cdc0f68e5b0b1609b203cc3231c2e079c74a85d7078601e462381ed1cb6162c7d98f2d1f8a3d0c0f68e5b03ce3a546c581f11a6a01ec7b4874d0eae1e140d787ff11de0a9a03cc3231c2e0f0c0f68e5b00f23cd443b87db0f0a1fcc7d98f2c80f30f0c1f1879d1e5900a679f8021008e00a46718047004201de0f38af28093011c0f3802080533cfc98683231c2d008600083c31e8201e4014928d188e008479c80491cb6065403b8ce30f3a3cb41f0874680ef161c62383c307ce0fac79a8f2d131a191c2b188870fe50126023807900524a34623931119c602c41e94021808e01e4014928d188e15ec7a0800107864c3467181731f6601dc010803f1e5a357c19b83171d2a057c2ed80a11cb61634024815d0e9a4b8c0c88f0b049e09047a18ef90ad6077a0aec15f066e1e1438f87ff019e1fec7a140a18052011c9868ce303d6028469a402980f23d0402380011c2e057479c80291cb605b469a81e51d2a070467183e707d601cc79a8f2d0f16191c1bf87dd110505b670b815d1e7200a472d81890aca01e47a08001144e1d343c2807319c6009c52f40738aca0f0c1f383eb1e6a3cb4017879480533d040ae8f391c2e159403c804700020f0c0398e950382338c1f383eb1e6a3cb4017837f068e1e0c3e7802882bb385c03c8f41008e00041e186690ade09ac72d83171d2a070467183e707d60fb479a8f2d0696311c1c990e902ba4c047f98d8b041e34d419483fd0a6a05b21a5c56d005e061c024838111364b6a18bc04700f219a42f1903e814302c405a8c4701423cd2135c1eb1a6a078474a81c119c60f9c79a80b923de311a0b6c9f7087627d20aec2271b160c9410740799e82011c00083c31e7e175403c815d1d2a057c0e481c319c6385c9868fc526123ce47a18fb30aba161c796833702da47bc1368e5a82db3cb419b8f3f1e823ce47a191ef1cb609ac0258d8b1a69057679f85d5078605b4985930903c23ecc79c855d0afe396c796858703ca3d0c0ae83371a6a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a847b382fd1dea107475881c71e85006600e85550a861a8446b821b0032235415485f51ecd0aa626c801988820062063c0c70552007446b821b0aaa150c350806f0aa2152c19684410c02470421e8b12865b031c00cc2a9003a235c10d85550a861a8400585510032231404c8607012633f2154c5f50bf2235422088c4818f15442a1837d0c02002c00c82a9018e026454040c78aa2150c3008555003a1a84037833b0a96004c2c4808d2382105421e85c7018e3d9c7a68f5f052604f446888c108d20e0c6b1911d18ad04f62d4813c8527007419688da818f00742fa88dd11b6233c45f86a50f520cb48ea82930c161f0c3e684d120261ccc04d845b03a6031a154c5510a860df4300801d00de15648e082a9082a10f41b085f511b6233c45191d50dd20b2c3ff87c286c313f400e836111b6233c451832d23aa1ba445d4361803a0da4468836111490da627e84b50a4a1f0c8098369078a227a37dc6c11ddd15661be85510a86180400c800b013229fa1bec5550a8601bc0058559067a00641be91d30dfe18a404c92ff02e62a521bec06f067e444c220884f0016154400c85430132181c1be801d0676234442688c886fb00640058099003a2bbc27e85550a861a8400984370a4a1f0c809837d12a6232c34886e30d4a116c14986fb03ba01ac5e7484f8aaa00742a186a10016154400c88c1027a110404c86071172024c43b484d81262bd241ec44714d51f2e14a823e8bb304140a99156827f0414548806e803b2b9c418801d109201bc5628adf10c204fc2ec8878827f01bc562801d15be218427e8ae71062056419f85550ab20cf42a187cb1b0618a458c884f0de241544268845107a04fc3e04ae78e222b1256fc5091f192b162a885430c022b1253fc17314fd16262878588958b0074005854302e60bf452185510a86180420e8aa39de23b4454ec1d91bfd2a5600c88cd0cd629fa00ec00b0a8605cc00e4a9182a2273200ec01d152226242878a95083a150c2a8860114852a56037833b067a3e0c32f86fc95230cec005833f0aa2150c0b98a7f0c0e1804287866b07e12a2e815891a950b0ae412a401d803a0ba48ee401d950a002c00e80190a86004c98f817315a12a162a885430c0e11043004a8195d229fe522841d0d1d1fae16687ea85fb087417e4a47948e472473c81c71de114a64cd8528888301bc2208a6b8c5a2b62534c3e72351299e1db8fc907dd294617d903881cb054408289cd00de039211ec2970462095c17d823d14a22d6a52cd24311de20fa4aac22912a9295e27e931a94ab06c46f2460996a21822317c60901ce2cec09283e30c5d1df64cd85268eef1ddc3be879f0f924b32324c2110c92192a527c1d3037a3a3c74986c11cfd291e8e481b903a63ab2204c1930811290e6ad8a431c56071c6f94a43837e07647564a3d884e10845344a3b9cc6061c62949178c82190c7a94653922e3bcc7b086531eb110be2178edd1dca190c773442f885e19343238eec885f10bc76f464b95d6192c3288f5a8c9319243298f54869311ac1a44a3997a232640d08cf89467071c6854a27944e317c0ee8d0e944f07640eb8c6c9447288c0ec81d71901288e63981dd1ae9287e76c8d5508d23ba250dca1b03962a5250dcd6903a635d250bc1dd1de1285663b8c7b039631ca506cf5703ba3cd21ffcfb307fd1d260f3913b25061d2220ec1e703ca134220cc4190b3a1072041c08312e9282e26f909c8d0310e4771402b80561a0209cd07902711a063408a91085a2a6a09cc17b02711ebe49687aba38e23c231cc9770f5625a205ec7af0c7202dc05e8c6e9403394c607819d1bc50bce179914093fb193476449f784be034c12b460f8d5e130c30749f5a47608324efc1851801274e7138f13033a31524dcc1931af1266e27d84f912a5261625889d290a7039c09241a789e645220ccce991df90636429819917ca069c6b94183830626144cd818c90b7216c4bc49a998b631342348be2830726146008183181d2616617899b1bfd11f604f847c86cf0d9c4c2499f99fe1be468040838106255a4c7c6a50dc61a4477d904e8333214c0cd819917dd20565738575102925ce6e4832b1dd511de34e825f04b2091c23b496d852a4cfa4aac29504b125360ea8ec69293177431e476d85d20a6c407903902fa07e43b681f70366134481e4945844a4772497c5ab051e3c4a495c5bf0b0511ae21b846a886b05a4858442f8c823b82211c1690a8a058c2ab86a104ad10762178423083910be4b0843512891066495842f083124ae4ab842312a1249e67c8cd30d823402410cfe91e150c267d98308813b0274410907685cb13f41724655877239721f2c03b07c90eae32a83aa8e630fac39847118ab21c423fcc4990ff11ad684486b4869f16241a7490f8d5e42ba486c18f22cd23be056806f2315239e37a91b4919b48ac1ec868e883310644b048bd9ace36f245bcfb11cea13d22ccc5990ced22d60f782050ce5049e071850f024d229e3568db70d2e2d5a44dc4691b2d04ce27e8132824f025c09348938d3a12f436a41338266495a445c4fb0126032233fc67f0fed221e21b843114c1062e0d2818b1af90b961728b089107359c6e7432381020c8a43bc5f919f9217e18c8962903b399c0c38c568f47024c5df479b973a2ecc1e78ade8c732f7c5e845179a96) (ReplayFast.packedGroup 6 0x3f3c175833c8017032438280d90216143c0aa80db025643040058a8b12d10366064870502aa13f449687ab0a1e21940a881051f9e493c09380951189032638281550192246c8f188f10a420c4404184fd10ca471c3b6892c8193255c064854312590326382815509fa49d4064870502aa49d406c89570216219407289cd12d23dc44b040d98e0a055427e815101931ee4478400b88da1bd40648865052e002c2b9817d2459002e064829704621ac412c803900150326064846712ea4cd4382813b127a055429084f90d96020c28791c7125a149c84487c301b2280a09dc9750642032638280c912de05544b4893d09720bc44ba8f7911e2206416d878f077a3e14414882b12c2252c3d28ff5013e42dc26a813a85e311d44b440c992d213f4290850d01ce11d44ba84b505e224f43968e0d011a23c429180f7059e269410c809b1376106406442f185e23fdc3d742e39ede254a170c4bd08ed0b7e18085ac82ab25bc0ab82e1119223c4432897723c6031c0aa892d01b20b8c16f90cb0c5e18e2171c0c70bb225fc17a42e192de055c28482e30a6212fc098900f12ea20644bb82e112950b8e098896f1192233c465897705c3055c28482e1211218244b4892d0a021a4416591192012495a170c37902ae0364317863905c60b8448d848b1259233e4b788cb0892252a465c96f201e2062464d00f12e90b9e173903885eb0bd42d648c581c22306477839a917f04144dd80910f22038c396809708aa086c1138ec691770b3400048b9844e3b0a459d10904bd22c617f891a915f2d5445781b9036e2c9a457cb59037e2c8a3e5ce5518723c7479085f71e45041e08581070f9522b601c811b1fb644a2455c23104ad22a61478974914b3ce4785898d1fad228e6238c1f038a2f4244fc5cf1f0a3f8a440c7f3121121fe78386c11e6d21e60e38e6e90ef21e443b8ee490f306e40e98ea68fdb142c43c81c708ba1fb475c48799cee39ac3608e7290ef071c73948238246208a438cf311c1e073c763486f943636d46b681cf1b2508f62f483ae8017002c11e48618016295209cc00b02711b9e00586e686b7002c1ad4429801610a23e7c00b0f9d05ee005817a909f002c9374021801600821cec00b07390e6e005839a8733002c1cc484d80163042425c00b1a1121260058d408c23002c30842bd80160af2422c00b109520f60058b209063002c6a247f980161fe23ffc00b141d1ea600590588f23002c469477580164632395c00b0ee91ace00586b28e23002c71d41558016055237fc00b21ed198600586608df7002c55343d780160f5a32cc00b0cb11b0e00593628be7002c83645c780164d921e3c00b078d16b6005891081f3002c07c41138016044a087c00b021d16a600590e28b13002c8c34573801640f22b0c00b203d156e005872a8ab3002c7dc455580163e6a2a8c00b1f39152e0058f9e875f002c2ad401f8016007a13cc3af04f20d0c9a745439ea242e228dc1b92401142e77286fb1d7d13662a2909089a32fd46ea81911bcd06760ec819d186a0614606419d833a061c72844bb897638940df8ea6897707640e38dee88b7116c0cf8b0688b7376c0c98e00888311042d685ab1525088e111856088b33d3c72f81931e1d11065c28aa88447088c0ec81dd192110764e9841d033e068461b441da1563822200c57300dd05762008e1102ba3b22200c4010396076477244019c4a074c6fd437d9d7e0df477243c59dca3b240ee8cba86fb064c7224369882e100a1b0c1d903ba322a19fca4503ce1a3a19ec095012e0cb219dcb5d16da2bea196c00b21ee3db217ec48f093e1b62140ca01050206444ef42a98a36115410d8ba28527002c81486010aa61774608427b8142385c64c81dd1c55028613d80a11e7d09ee0ec81d719fd088e71081d719e508865118cb48437088410d841b084a2a6a110c427086610ec54b421b954210c454c420b9ce632bc0e88e8e827f0434477413d8de24a72099c11d01db059c0b1922a818f14240a9924080df1384924401d8016059c8ff401983ae37ba009cfff21523fc40b9400b80161c440638849018e0064200910e80170064200806f003203b45a38019003a0cec005854b0a86004c25584bb00d600ac2e384591ea63d246288ad915660e0c30588b9117e088c09e40ed818e150c03785510bfe006445788ab1162437c517845880df031c00c806f080203b40ac80ad0032142c03780c7080203b40ac886f020a2d1c24a851b067a053c3618301044103b62a1854b003200745a384bb0882171c19d800b002601ac24a8401018e03b40998fa31b9237045f88ab3070622a4706887e8267110406385510a86180417e8d9f03ca220a063c0c70032100443040c781da006419d813f10621b2c25a8b3721821a24063884481db007443840c7859604ca00cc01900de20f42a1800b0aa2031c00c85510a86180410540c78bfe262453f4019803a01bc19f80c7003203b410d88b3115a22ac34887911152444c063821b003a22cc456869101da22ac2aa85430d4215442ff905b1161086e076801904361c4433f801d11923834440421b8a8603b42a885ff16364d6209ec27b0be503b622085510a86180400e80c700de152c2a1821b0526470421e85c7055204f407688b285530bf47af8eeb1e72071c20e8ea88437007406385550a86)) (q (ReplayFast.packedGroup 6 0xfd41ec866915ca070458288fd070a02fc66d43f587ea3ec452243f1a0be12fc25c8493163e141c8a2844d0c5647949a58713053a13bc27986ed0fba3ffc211809713de464c30843c78b2a16621cdcfb307e60fc494584f10f690da616687ac867b1a2c19e8de703b23a1219ec1bf038e381a190c2b91ce909be3f8831f04de23da188c2cd0596248217cca5105390bd617a8b23165e074c59342f585ea072c0ec8b6885eb2e1c0e78b58838721b45aa8b8703862c9a102c4eb09d208144478b8285e7311c62d86f918ad0bc653a842d14d904ee4a9842d14c9049e2b986868183019c5dd40bb824e314405d80c117ad011e0238ede824f049c09d406ba23a1e2403542eb85a6086447e842d12b626047f589f085cb038c070801e85bf024414e40438086111c31681ae85572ff422d82ab033a06540d48dd885ab08c414e42ab833a2ff45fc819317e508d61188ba8832f065c11a82eb17ed08d60e781d317f5065e6158bff03963102023c1d91bf1010e316844702ce021405581fb03ee079402182ab0a12011c16a901705ba08d40cb9191053a06d400e823102162ea412e85710b8d0b762848157241d08d631681e50086142416a80ab05be405c023844718a202b40fd80850a12111c1558167232206d408582dd21d208d432c42dd91fe111c155852d0a420c7c3f88369251e0b6c18c89e085ab07948fc404783ca011c8fc42d393aa10b44eb404780860794055862d05be0b7402381cb039e0b540618c40808f0b7431682d305aa18b405581e500860b7c1fd82e5008e30ac175c1d918450b9676681d91dd9011e0c380230c7e4b8c023874d0a72486a16ec1e5008637fc31680ab03ca010c16f82dd1c2d0b7e284808505be2334085812d0886447216fc03105e6456216ec1d305aa030c5ff42d58bc615bc1a9860685a7010c0f281f70c5a0b4c6ed8dd703a232141a9915901862fca169ce490396396a168c2d1142a074472742d1942a364c0eb8d688557451433a86770bc60a962b78606803b0384071801c85233cd4146cce3017e311a11ac371139d010e22381e50c5a021402183d90ce9010e223862d03ca03340558085036608d402186070c5a07942238674847b33cc0e98cb8819b15ec066404382ce43a42838c61076a125c1b8857b07e20084021883c846b059c01d93270226141c1e386c31f7a19620d7c411081e12448f9407b8bb601ec0d7423380fa015c00f4205974e2e9427a420196ca2d9c27a41ad89261d72060c9fb018106ae2c7823c834f14742f2917c8293254c218841b153d02ee05d80b51785049e05c8126827708cc061880a826307940f1883e80ef307c71c8ea900ee3a7a093c9fb046602c465c410d821a049c76981b91d2d049e0e98878821b3c8c74481bd1d85040e0da8111073104062bd811481fb10bc324864f0c9503660fe883481a74a2c0b980cd8aea19ca04ec6690dad020e1268241021901962b1837f0b0e133a031d14b0c0d002e03188f1001625dc186806500c623c40058977013a020c07e892c8107020c03188f102a625bc49e867f12ae143c10c8865019a0b4445f891a819b19fc4ab821909fa020c42a90a50d1212b4259896908e2252a04ec065127a020c03188f1001625dc4328149013a032448d892d0c0a387c1688f2280cb020c03188f1001625dc43282f902a20194064c105067a463a041c06311e2002c4bb82cb059a24b411a893c80cb181470f8f3e80c7018c4b780650106246c005897702ae25b2041c08312ea002c4bb806312de0194284909702ae20444b4899909261a4449682cb05ba0bdc1988715034e3c92041c06500c6403c4b74065927a018c4b78065010624b41648103001625dc43280c912361ffc4ba80cd0f261a24348903312d1033614889068193040c00589770e7246848b9828912ea1cec5c4847520261a2450489688107019449e800b12ee431417f8303241225d448d8f1f045203bc14686a70ed1019649e800b12ee0b4c16b88b11259018e031800b12ee019449682f7010625d459a873d0c160e2c4b040838dd20b2c0818b090d960b947fd87c11b5e359c34486910ee20b740d5896912360aac073895480cb0c44290800b12ee40044ba808316121b2c28787c3218242247cb8a8f12d1018e2908131221e24f2005c00b00ca24b2005c00b127a018c47882db01921c2c48d40c9801624f4166806311e2002c49e82db05f6086445c406580c623c4005888d1279018e4328063125a01944b780c705be1762032c00b127a019407b891b04321faa032c063125a0c04005893d0a42219488f809b015a2584212877700ca143c0648219059a22fa064c91b001624f416c8f1e80cb018c4968301223e02b44b0809b12ae002c49e87f70f821e7c3f7847b084a08644454063801624f437582d500c6255c03284fb24ea1fdc08087c112361e7c81380f70a2a12144dd830712c237b44d2406592de41a448d896f018e176401c806312ae002c49e915b0ffa105485c88250f2e404c2644063801624f4432886710c6143c064896f02a6031c2ec90cb0b5a00e404a894b10ba0b1c10c839b03f607bc7368c23035a018c033806511de080410280cd01a60a948b88ecc8193002c49e82d5019225a423a852312e90326005893d05aa1ecc7b7400b90ca032406c80e5001623c2072c50f02a2) (ReplayFast.packedGroup 6 0x192219cdbd03ba31f2015c41504363e840154373935e25bc21989ec81570dcc055840c8b1715ec2b14581a31e419c08483d88ac714c40b945619b0a36c40df8d708a9f1ca4034454396f6064c59f45378a6e36aa29cc1b50a7e153c00945379b4a077463c4531807e00ec09245279ae2370c0ec8db08187126c24b84650185017e248849500bd14566b58dab03b23692282cf031e1e0764701442f885e175a27ccd1d0b02076427c44d1867a18640ce850109a206440e38de08a032fd40e38bfe89f328cc68e44d59e2a44a2267c02f033e0192264c2250c0912ce2bd9122825f240409788fc8777068460942dda236361c63f81bf262235ca13cc1a3038e225a063ce831e0a07140df8ccf26223812033c157096609e403380c7066220443e3895d05ba124422983bb067912f629b853509264592256c7c710262572063c4ad064a019c3e380c70992079c25e44c980ce12cc4ae87c708a6204424884ad064a031c28490f1013200e409484f10826079425ec6bf0b9e14848209296896712b413c82dd06c20cac11044818e321c5c24984e10a650d861b08e3c80331d2c00c81c5090112c66f38ca703ae39fa1ddc4ff03fa07ec1dd44ad80ce12b213cc06704f212b60ab860510dd122e64a81851941031e41f85d9018e00e48ad448799f63cec0eb8e28890b16b40634481837e324a13cc27905bb019c30242798512055c19881e31485019e0ab8067239d06de25d858a80cf12040ab927722a601e416e895d04d6121411284150a0606dc1798067166223fc480869104f106de2f88667090e019c59888ff0d2206da243c333059e0a2462382cb22aa0bdc24382150b5e30a2243c985120512160ab927704d60a248a98225090a311c16591551245121619982cf166212c417b894e8907240c56488fe8903055c93b850900f2093c35f933b0902452412883c1021206d41128ad0890338c493143ff897214141ff447d837232ea23dcc65178a02e4666436186c233440eb8e0688ef071c67f4471994e06fc645446d83c60cc2233c1e10555006600c8cae88b7178c5a941db944e076a226c015000e0262217c42f038e06fc70c442f9bd6076474b44239da2285c661441997ce06fc5f241af8cda199c347406b8a12405c223862d0a5e31440d784910fbe01aa207c5550251100e6dc8dcf03b235da035c04d00d50fee35685090982441433086dc87eb079488f43f182521dac09543b7876e0eba093c557024d069e37781a680cb191c03243d182ce2182190c42108f90c6e280898e85f71a14190423382ca08ca0d5c16703550b6e01d8752858705a434183ae8427127c3fc417b82ca05ea101c3151dc5065e2bd85750cdd05f6371819702fa080a0cbc5090426441420a90170d7e065c56f807904060b6c16189510136121c397822b11fd0b0e37182db12a2027c69a8ea31a720b2448982fb124908d6335827a8427080c16d82130dc601e418d895884273e2c101c1530a12405c166848083834cac1d285c10be506f627082c2836f024c564419782a601e40cb8adf036e26ac1e889ac836f0b6c371831b1285065e4d982db15121b8c18d417d85b60c6a0a9c0c70bb200e40a9850900f214cc24a915b1f45056e3b188f9127d04e65aa81390372071c5b4413996b206f45c3410d821a0fbc2fe87370ac208c435c410d846a3ec2069cbd9038e2f52061c05f003d01e622691450a0e2c7c82f84bf00e201e425c8fbd1732030c248849509260e6c04b9311261a01bc0ad91e9100204e4069810d13a22b0437d805f03fe19ba086c3110b921f2a069c44d1002417c24991e9097212fc03c8fbd0a0e0e6c98883ef09e201bc9868097163e034c0f6866e81a7034c0fc82c10b9204320adc4b9097e3ef4226850707364c440378fc30a824c3404b8b9902c6125424888b50ffa056c02f820303d2034a0adc4b909262c7c8a282e5003e120c048823710060c3a061c163092a124416f829d04820e6c04b9311261a007c0bd805f116a06b203cd05f097212fc24a8493163e141c8a2844d169201e408580c302ce06c40ad829d05aa0bec5d482870fba025c0bd415b889a45145a48079018606c40b3905f092212fc038849502b605f407180e105ca017c0fc81e102fe1c6a0bec4b9228a113496e89870cf2079c337415b889a451458f905f018612fc03884b903ca056c3d6819725ba4a9c08e895c82b7417c2269145018607ec0f281ff09722cb433b8987023a4a9a061c44d228a2c7c5a4807920be12fc03884b9092a124428382f90846030c915810b025a195c3ee82e509de05f416040c3a28a417c25c8b1f089a2d2403c82f90a0e340c08e815b018505f60f481ef00bd056e96e898715a207c433740c393a213bc96e8b4b0c36097a03cd05f097e12e4283844d0382025c03c8a431fc23ec429f89be80f3070404a8b1f20be12fc18883f100e2123422683c30a3217ec39883df07b201e46288bfb187630540ad802f0ada06dc61186690cbe257430a8c3f188600a42c385db0dee19ec6434079838202541ec905f097e1cc48a28b1f06220fc4038844d0f5a24c41fa84cd0186084c03c8df51bee100c543817d061d030e0618ec5070223f21facb1f20be12fc3d6831107e201c41088669160a1fc447e831f21f618d20e0cb1f20be12fc18880710972141c2268657119a))) (q (q (ReplayFast.packedGroup 6 0x9943bd8b89049a4c348bc42658d1e437456841779712006c28984e11f4e0cac113413d8fd20bca093c77b002e0f5c289801b0ef6170c2de80170e2221340fe8b8909823e141858ad10482362200bc16702c6006c260801701da2b44534830a802f3dec108816702c605a400d86ad09821424807813d08ea3e9c00b83bd0616291408e825d0d1218ec38c82cf0a06211c42a8840802f004409e900f002e02bc423885710824734417401b8d5a130429685091ef221ac7d39017024e00442a6801b06ee05dc332866d22fa1c648c084e504ee03ea0bbc16702c6006c00886ad15a204cc82b83b309ca0a5c07d4127824e21ac03c86ad07f61984401877b0dda1bbc34d824f04a218a4359917904ca05dc141866b03de13e2141c6070ce105de43586610d5a200c3bd869b0dde01e41418607024e21ac33086ad201e200c376877b0d3618a435983fb04a245e4132824f0a12405c038863f0e0a19c40db86d302ee0cdc587417780e20d5c6f48e1517f605dc6ed435780e20cde1b485008507049c435866109821ab440186ed0ef61a6c31486b307f609448bc82650dde15cc2c2824f0a12405c038807908ea0d5c31f86bf0506181c33884bb03b206fc369856507a638da141ca250c0e18fc0db85e70aca0684928426583c61cdc33841278de24a7435684cb0c4618742b981270ab61dea0d1c4850bb104a62f48670804b01d403881a3261a00ec0b18283004a071c5aa81e101020794061402583464c34094802508be01d47de8b9b174a099455d4283804a117c03a8fbd16fe2ad45c182658706251a0d1c12908be01d47de802508be13a426e83f70f36254a094c4b30af6192a012c025262204a20bcc46308be1794350412990ea12cc012c025048e13b426e812d08be01d47de80250492068c09481c702f22d52102c1b3075d05e604081e1007601d40b181e500e2030a094c02508be01d47de82470492225a012c20516ee137409484ed170e18e45aa812d03c22cfc0128b7b04a619ec13281e703ca2ebc578858d009605e43a6875f045a078c1508b94840b04a410281e10c722d52102c35b0d4e126424d8025050613a426e845f00ea3ef409483f709da0cdc2a1868704a6099423681dd16fe2ad41e78a1907061a2c102435b8d4e009427484dd08be01d47de812907ee094c985835b0df219ea353c12910e91a1e56a81dd16f1150e5ba81dd15a50cde59c81dd159504a6353812916aa0cdc5d981c70a850cde01282799f8a0962094c03b02c607840408fe103ca14fc98480c2804b117c03a8fbd0d0e00ec9888fc502e60934120853f0d4e3f845aa82790d0e1374276824d02520cac120803b0d4e13ac0b184650932126c012823303de23bc14387150b922e5a012c0750d0e0934038803b02e614fc12086a71fc22d54986931108be3ef419b8b9b16022ddc5d28af11576033c01243378d0e00ec0b9853f04821a9c7f08b55049a3f14986845f00ea3ef40e381a316ea2bfc5c18aed019e2dfc01280711569009619b802d004a1c743c146a789da13ac55c468789da137496940759f6601d231cc639170e072456b467b95ba07745d8462f89da13740954543823a2c421adc499091a1b6c5bf8b8b16f22e0c56b8b39079e1b040c989f080eb18bc1238253049a125c246868b074e4a3433d848d0c5e093412982470d16126436d835b0d0e01d40ee81c916fe2e2c5bc8b8316aa0f3c36081e113e2064c59c40758c5e093412982470cf61a2c03a8b870a8618e40f08b548d1715d485445438c5e09345bd824716ee2cfc132849909360a0c129848d0db622545d28543138d1a1e317825300ea2b7456b86f915b519ee03a862f096619ec56b8adb03a62b3a33dc67b11222d6233dc1d103ba2da2325cfc310e918e60e381c515b518be43a807580760d6c24b848d261a01d41d3446d95ae1be456e435b89da13741ad812d0c5e0f9c7e28b8f17661be45dc435b89d2137425983f7261a1234317844b049a13a426e84b307ee047404a824704a618e4236803f08ca125c24c849b074e1b6c1ad83350c93056c6d6446d88da089a31ccb55171e071c58a41bb96aa06ec56b81b9159d06ee0e281bb16b118be24b848d07464c2c1d0447188e2071425841078c0a089408344c98c5e0732083c4c9020e4a9a264cced0991082e10581c503763b22264c4c9020e184a31ac96711da1b2c4b5447d995e11f466d462f959e072c563461b9042249c0eb8e091c5e1b0471346119d8e075c6fc46099d1a1e14763448f9c72347c7528df11d5d041e2648107023a4c443f141078c121cdc08585e31346123c98884171c62181430391e70ade15dc308810704ba00044cb82fb0c3619dc14a899d03020834203861909e9186e17d80010c5a2dcc03f86199666072c5b846118c12268c0908332820f04a4083825c8c134c444af448f8c0a123c8ed8736891f4c44247825f023a2b8a24fc6bb0fa6167a247c5770c0e123c99d85df0bc2178c988845f133a00a4571448f8bbe17842f186050bca123c014931115c5123e247849f133a4c3436e45e5891a12645c78b550dba06e40df866926222c8a158c6070a1a3f22157c2b1055e3f6a16ec2dd1b65176e58a8b0303b22c42238c4711991175e70c8ce703ae3c8a2e3c64d0c8e121a2d7cf07039233222cccc0d1812071c6014595805a) (ReplayFast.packedGroup 6 0x77c66e40af851205fc06e81e3015e290a06ec28905160a2406e8139098204c40bf827b12fe113408e81191096239c8804139851204c406e84a102fe08940ac828b020a46ec09c82bd148a07947ba89a5092a126c16c8fb12202047c45b84f50d2e1a1485442d982ce239c42542bd851205fc06e8131044a05641458139020a25fc226811d04be440434b88e715061ea42b985b9057a07940f0875513490af6144817f148504e60f18301148a113409c428b81ba04c47e1930902e600fc7d98375044a05fc05781e303c2058c359828b078207940f3815924ba089420781e3059a0a347d5428b8a12054c50291050b9219b43e5828b0f5a2f240ee8c4a851705f41638cb1142102be0b9803f000e00140018fc3004a1284112917908e21a4c145850902a62b7c2608a05220a03ec057830f0cca43ac107428b88de198c06e81311f864c240b9803f08e23ecc1ba83c122f21a4c0b1817f044a084439684df05b2212c248840b081e4cc43f082bd0516244a237c0dd02623f0c9848173007e11c47d983750782058c0bf843288a3172465544338cde1b5c34b8a8287830894332866d08a21f5c0ac872d015a44aa1bac5c5220d0b6626f85ee8263158c098424b886636ba098c17f02620882109c5d7042607740ec8c8e842716d4705413181ba05fc098803920862b0a098c0dd12fe1134880825f04aa1a0c86086a1114e0f040bf8ac312fe2a0c0bf8225042207840d983af0f5216e42cf836d136a0dc42288527057a0d2206ec17f05b203747e1850f012e04c408c811b0d6904c60bf82d908e2037404a80970a1e3f0c34b84a1042646ec098811d07661bfc125846519ee22dc52142bd857a271421289c2857b1fac658424b87661cac8804131812a025c927813101c22304008816521aa1344419421381ba025404b850f1f861a5c03c84a1044a056435a8ac30bb6092c070816703ce078c0f0801f0d6622dc15e821306e903762508485148a07940f18079044a11bc287872d0496088408b8159057e26947d880dc890b01e411282530a1e1cb2240c2b914850b66854843502fe11c42408fc305b2097c4fb81e703c2020401c8539003e209c11c87a9075e0dd62dc8374890311c4236817f07e63ecc13d446d8cda1b5a16ccfc30b6e097a0bfc22502fe059c0f085e302b6197c334809d191206f63eb87a90b3e15ca0bfc66b0cd20b642388c890fae05fc30381bd21161c8495141bd8cd619a43eb861f10d6027411292a31f661c8425982490e5a06f420788a30fd20b1c452417f8cd611c443586690fae322404e82d908da197c11285fb0a1e10a43d488930ae61cb432b859f01c2038c0bf4471844a056a16cc22502b60894334809d0d3a0d7c3eb8c8905b219ac32f886b0f16422c1eb84710c0e1bf41de44718bf6187c1a442d9894211b416c8997082e060422693110cd6197c334863f11f21dfc04e8c890ae605e42e985df0bc210740148471024644044e881ef091e4a946bb44718bbe11347e488ad0216440216cd3110cd6197c334822500f217ec2fe83eb11f21ea404e884b0fae1e2c2b984950dfa10742cf81eb03d21b4c4d28fab02b20b646df446d8cd619a42a281630aa6155c1d984350c0e11b41f590f90f161074419446d82c64a8a235c4711c990b6644c82d9084a271216cc2d905ae262a229c1590a29104e7d9803d20860cf2207c34907ad0ffe1de83d687f71eb461b43d780e21eb462843d383c20f3e7138de3032a30021dec46b14b50dde3a389dc86b7362c10743378e12197c0f381b7066e06840c48598866f0cdc1ad81950a022fea1adcdd5038e0ce21abc19303522fca19ccb0f0342062460443379bc238940ca8bfe83930cdc19c81c903ba39fa19ccca7038e16ba19bce8519a20714783432385ca047402f8532862f02040f1833882730474880401b803604e481183250656120418b8665095909b6126826c862f006c811832b064a12f2185c9970a12055c207429389a6220209cd02300360c2c1498fc302720cac1918ac286173e14283813900360c2c347883507fe3ef41fb82410ca90c2e283813900360c9419584810a66079c2498a450e2a3ecc38742938a0e04e400d8293064a0cac191899915863e14038824f05e609044d087e8852714fc283813902ae26647f091148273055c08380790a0e14cc29a849307ce04e42bd82f70e321d24199411589b20454427428383ce290a13bcd3f1a62071c68d42659042069c0e38ea8834f1dcc0bbcf670d823d7a09cc601022a1bbc389401b85ee493200bd00f002e006c11340178a12049c00b81390d2e1a6c318413982ee04e4568868f01021ab434f887322f904e626081270d5a04e412786dc8273049c2bf80170e221b4409c84c10a5e3e9c0bb801b0d3a1a5c0d383af1ffa163c2c9860f09de3ef413281fb0826114c98683f684cb049c2bf8177039b3f0c41a41a78a3a151c37781a7109a13c40d58029106904e60bb812708c60c5c0e68571035604e20e6c1270d5a130436e824f062e05dc56884eb03fa260a0bbc4c10d5a4acc00d8292827b13240e681d103ae2c8a093c177024e1dec13b84e10de213cc2758265024e1dec00d851d234601c409e426582ee049c3bd826504ef006c4c1917d0c6e16c40fe8ad084cb138427984eb0ef6006c28e91a302ee0a7c27084eb09e6)) (q (ReplayFast.packedGroup 6 0x7745e28c9d199e17dc66540a19e163c5c0ee8cd2811f19a4336801903ca023c04ecfc30b45023e1b0930908f63c5c0ee8f0a80330cf47e181c8801302bc2508009011e02840d9809d0486031c00c86690b8a01c40af401983b206fc0b580190cbe07b40db81891c6d00660eb81bf044a00640f5805d02620a64335841121160ffa098c07104a20144261866b0f2a01a200cc37700e200643bf844b05ba19ba00cc16b0032062464d40c7844a059c0f381e503c2031c334866b0bc61ea409883d7077a0d54303413189860dd2063c1e103ce075c0ec816b044a031c337829900e2112c3bf8b2b03123282063c5c50f5a01c462b409d82d63c2c0df80c702ce079c0f08187013a19bc0ce85c500e102760b386690bc606f404e40c782d604c419e84b1082a19a416e83bb018d06ce0d980a180120284081c10302d6070c16692851486077e35f863f0cd2197c7a08f390b0e159416e85b3188e1f6c011921a83871afc31f81e503c2070c33482cd1a6a3ce43ab8e5a8387079c0f081e5020618fc1668f351e7e3d0469a81df1cb5040e0b586bf0c7e19ac3368a4303ca07841668f3f1a6a3ce472d856922cd0286004816b094202bc081866b0cda028419e81c315c206dc1218189037e076414c806d1c6d0286081866d0cd600240b584a1015e059c0c38243053201c4225877f0141061e336866b08660db2081c08f001205ac25080af051a076416c8337020619bc0af81e11039057e0ec81bf02d60cf44368c1d02be061c71b4103837e0894334810306b90dde1bb8e35030e306a1bbc1a10312300a1aecea90342307a081c1d702d6059c0f181e503c2178c51c80812462056408180970c0d0b660ec81bf00e2130c2e282d90cbe0b741ae816703c2178c3d483758daa26442b9435d82d64a8a16ec77f07d61e2a16cc66f03ce3ab214cc1d90532078451d81a10312303214cc1d9037e05ac0db81a118390a3600484a1015e090c785425183c247bc570424382d618fc5c7824300e20de42e28f3904a2062431292a284a3362c8f783971a69090e0b58b05188e057c14c408f8012023c166824310d605ac335866d089e01c42b581e10bce06840db4243802e05f4485408f844a23ec004828b098205ac047824315c2079c0f0825100e2113c85d425186722cac336886a848701e411288510efe19b422787ad0bce30fc0f08338811f130411281bf03b24d743d68071183a21440f0866d181a06246294009815e089400484c1011e090c128935d05b2058c7e193090f5a0a344258bc503ba071461a85e318250b66112825126ba01e416c82dd03ba07143d6807117fe22745fa42dd844a4d743d6807117810b662608079044a21444cb866b0cda113c86a87ad07a61402128c25126ba1eb40388bfa84a33ecc98482510f5a30c4146c24f05e60a2e335886a84a3113c09b424380120b340be801700f221ac335895b022f024c2fc8e131f863372047c009002e089404788fb02fa0b344f1408f8012089470b84c1002e12847d980251f864c240b98003000e00fc148866b0cda14240a98a05061e172407d90eb0f950026047866d0012385c79a8fc326120a32004c08f001219b408b8e23059a04e2047c009015e023c16681b3844a23ea08bc173007e4c247e180af0ac60b3415e917908ea3ecc11289d701260b641208159020a358416589ca811f385c23a86bf1f663f0c98481730ac600fc15e83750482093c1e083a5011e0e6c30a874f13cd00261bb8e170012038c08b8669036600440b2816700d24a8c08e82dd051610620d9c11700120ddc0d992a300120ddc08e8d76836719a42f187a907a601c4261842904a21b5208bc0af06ee290c0b38e090012090c12880e3015e0ddc0d985c508ea0d742dc866d022e143c03783ef23320eda08bc377001203840718225022e007c13d80811485045e0068997044229140ac811703c607941cc41b38366102c19b866e8367038c250807100d2130c008843304a2236436a84990d561ea4541866f08961dfc1108a45023e045c0d988b6886701c4219836108961dfa004c3770012102c7118c0108ce02e4688446783ca07ac5218669079d0cde0f68663066d10ae16387ac881719ac33683d314850db6336866b082a119c0984009801201c42e283771c2e11d425082250856102c1b6442b80e2112c3bf823486db1e2c396822315ca143c44e400980e2171426183771c2e11d4250841508161e2c1d084a300a60db436a80690d2e002454183af0cde178c951440b80e217142618225006e1444034872d00220d7c33781e70c4221b43d487288797078c0f289a486ef11d405786bf1f663f0c98481730ac600fc15e837706ea090412783c1026e0e6c5e3874f16610e6e7d9839b011d0f06336842b09110e6e1cd80bf18750e6e05f83cb188a2f841c3c46912a5023e6288f291aba023c799437599920dd461883c1017e3c0a1bbc377057a45e47d98225059a0b2c18e83750782024c5388a61110e2ada1bbc2bd22f23ecc23a8225059a0b2c16c831d848205640828d6112410b66112837519960f0418e888719990af67d9850f025a0e6c3358386851706546b24139844a2774212843706ee27643b789d4809718fc0f381e503c23c246938e4b009637c489e85d51e0a19a47834131867a19ac7818e03037e3a0206ecc9f19be) (q (ReplayFast.packedGroup 6 0x5423281b5148a04847ec40a1820a00242a28541047e1dd412e81e3023a2912041c111060223bc8a6839880fb15dc240404b81a608940048027009615d42bf810500fa07bc0a086d70a8a020c0b8877480fb00242bf8225004e012c2ba807d03c6028203ec2250012009c02585750afe01f4050c0a1134901f6013822501a60414004804b0af6009428f81f106023c5403e8171026e070c57c413783e2065c0044103816202e466c407d801205c411280090aea15fc2bd8fb30a3e151403e8137001e0384041844d00d2156423683a509be440c081407d844a04147d9851f1d7606741f9878b074a061c03e83d6833b009423681c3049a0af209bc225001215fc09b846d059a0b2c18e4137801215d40128fb30a8a089435b8103098604dc1d084a30a9d040e038818700fa103a069c2250012009c02585750afe42cc050c495094e1b5203ec2c70fd23142025c57b0a8a0a740ad80a10ee6041401d81e303ca02041cc4027844a012c013807c80f7071c37c8eb0804f0024013857f0af6012c03d853f044a0564081846d049a0904092929301a5040e11280090a7e01ec013857b009605647d98103049604942e482470d19040e06981032112143c99392648207042c1238123167a0aec03783f081a717247f088bc811b064c89e4077a2f23f1a013c0270096089403b8159044101de025822500ee01f614e81590c9101de11280090096009c33592a303c218cc0ac807100ed009e046866b001215e4334807b0cbe17f429e89970302034c1d2804b044a009c0ac8077844a48c46bb8bf102061eb2013c08d0cd600242bc866900f6197c2fe853d132e060406983a50096151431f819d03ca01f40d982e5004e180c03b419d844a002404685fd0aee01ec32f853d132e06042a2820f01020b940bfc29d04bd034e8ac835a811b002431f80d30ae215f4046819d1485034e025807b044a05fc21780d30b6e172408584e1175905fe004817f009608940e4803d2086143c0ac81b68393160c2df829c836f002429f8fe10216079c0bf822507e20a742df858307c619ba0bfc04b001214fc112817f04be00e42db8fe12086047428784a1036e114c495815a836f042c12b82fb0bb63f620bfc17f148600242be85710c7e06760f281e102be45642258070830b2e3c59981d9176505fe00485710119034e21789d10b910236141866e809700242a2853f0a7a089428c8079011a034c0ce804b132e1dfc0c08509220a056c06e833d0a0a104c021870320863f8401c810b04be07042b882ab05d503762bb931912b9012e0ce80d3009629140bf846a80970674069808d00f600242ae82250c7e079c0f281e1008603743348c890aee05fc30d804b036e061470181d7199906de1668a7a830b01e420d895b02fa29ca025c1e11e06159c02540dd86c2088c10981db036e02d464f8c8d030a03720dbc0b5062606dc0ec848709160ff444c41b7990a325c13387ba833b00242ba857f0af6034c0468225032e1b5c0f381e881a70234112885109820a72046c225011a0a7404684470cda1994335807900f6002411280d3039209342a2853f0a7a14240b8819d132e410c0db419d8ab2281400681b50339072622780790b06142423a919506b2084c50285c881a700242a2853f0a7a15ca046c44f0cda19ac03c8009044a0724344857f01a6078413d808d22b20e4c15588fd090617e447f41c9888e113c33686650cd601e403d8009044a11b40ad853d039207940f081ed06c23ecc03880ae83db031c9938582839307244cb81b7a5b21c92069c5450a7e14f42bf833d0ae6056a03dc1e300f6034c11281f1001206dc33681e90dae15fc52141e982b61dca0e1c121103506de0cb8a4281a700242bd817f157901ee112829d036e0a2c112829d036e11d403c80090d3616fc0f881e30cde113c03d9197148901ee0db8009044a0a742df81f10cde113c03884750d36078c7d9824d00f60bcc3d68b31059a1eda03dc1e30012089414e869b0b7e06dc0f781e903e219bc227807104820c3c1268fb3053e157403d81c701a60bcc223844f044a06f63d6817d1bfa231a069cd311a26034c2fb8d2c80f71afc77f8d631ece08bc03d872304ee34545ee87510a5501ee33e822f0ece1c8c36f875b0d2a01ec2348f4a836f0024112829d0d360c3c14f81f103de078c0ac8d67036e2b0c5248dcb1a0e3734126824100f635243ac8da0836f07c40f781e300120894335857b0bfa18cc3ec856108223fbc1a441b3a52e0ce41e781bf06b906761878450830f0b341de415f811e02740ec8c571a86399c7af84af1e99031e1f183cc813b185c79f408f9c4e38746f18c010bee38aa03bd297011e28fc03b8f351e823cb45828064811f353c7168e1d1c460f3c2ca4077837e01da013ce231ea63d6479a8565037e28fc75281e503c2456469e8e6118b2297a00ccce32546385c0f281e1004e159469a90311cb50026004822502b60a7478582250012056c14e809d1f86023c00c80c702633a1c0df8e08818f3f0c335863f03ca07842f1860707d63c347888d2b1ca63c4c1c78e08813b0064335808f044a3c2c04e81e51e22334c05a8d2a813b11ac7d99309074a0da45e281c518250066047801903ca078404e83611f664c24057c0c7015e392c7828b2918621e7478040c799a234a40588c34815f) (ReplayFast.packedGroup 6 0x34e0408fb110e600a2060c6ff0ee902be0048a8c815303e4143409d8012089a03fc16302ce2b42023c871008e074c0e58e2080d7184465c4027947a29e421c8a628033143c8494009844a009c00a857b0012006403586070bc602a2035c015004e013e2599311057a162a00cc027002a19ac94693110521005602781e1004e01ac03c9327002a01fc00c80418a12281200cc24d24590056013804f00d601e4993801903c207947d98225001200542bf8575024e010203fc04f03c2078c04e827d052e01ac9a582251b4601fa04ec06b2696013c01381e30492091c6d1809d044a0c4204ec04f004e01ac03c93270a1204b408481b50a7e3ecc23f81e302d6089404e811712a502763a78d59012628dc474406b809e07840f18027044a02740358159015e034c13e82470181034e12680c18ac63a4409240af8462203c84680a1849a422204ec04f03c6079c0138163044a005404e8159014202bc59a829c815f16a40ad85368143013c0f38316813b009c00485750a7e005402781e103ca079c7d98225014246ec182815b1fc206d452580ae80d703dc1e540199f664c2c00c404f804e030401282250942013c04e934b00d60e7c03c8509202e01c404886cd0f5a05f4051cdfd129d02467e1803b09a901ae04e80910182009c0b1806b00762be204ec0c1044a027405180a102b63c2a04ec027001215d42bf80151f66236436980710139028e0518027001215d42bf80c11f660894069901700320a740ad8821110230c2069c0c1044a0e7a051c0c101462be2060c225009e0c42054ca510621028e0908e68809f2944027801480d704143c8404f86063f52013c06b044a028c0ac84030152089403580a302b2009c06081e30e6e013c085920507e1013e01380a90182013c0f08669044a01ac051815907860fac6e08dc917e21e746bf404f8e6e078c0b3866b22b243541f683eb009e042c08640c1844a01ac051815915c502a6112806b014605646dc8027001200543159019062e2b0c334866b0bfa15e43bf8419074a10ac3f440a3804e08940518009002a02842a2862b062e0c348dd815b067a16b44de40a3820a03dc1e58a430a3e03dc183822500d60f2c4d280a3004e453c090811d1b1607cc0f589bb269619a433580c1052e02a2060c66904be127c13e857702f23f2416140a985120be416f88ef007a025c1d2840f0152307c62381bf180102a63f48881058e40ec58287f08147009c9a585530aae25fc8ce92150932290c37b8fda811f27a421889e480ff01e4290880900f214840be885a80d7028c0138079132e43542848153044a405c035866b088e4b6403f84f9037a179c28081d9037e307203fc06b0cda19ac03c80270a12405c1c991950146265c86a822503c2023c03e87ad02fa1fc414c856a80fb311c0ec8c5680d7028c00a802700f2142428c8225220a14d4297848d0926125403581e303c202040218703234e06b401482d510e501ae521802700f21424297848d0a6a047408c91050146005428c82250be219a432f8fc901520a2417c86071e2a15dc03f9095004e01e42849105202e0e4c051899721aa089403e817d12b603040358c590fe10306041842d0ad60b1c520407d87ae01f43fd831b027502a628c802700f2142429a81190a5e12347e480dd0c0d028e01382250c564d2c00b8009053a056c18b833d0cd60372013c0270a124a8c0f180a323d2124c11a852e8147009c951804303ca14240a98079014605f44ad80930152106c4b240a981a6405c46380711bfa2f42051c0272546010c0f2850902a601e411280a9202e0f5c03887ad0cd6076c06080930146338a069c1db0cd631aa054c0272546010c2848079044a405c05440c194de027c4d340a9882a01c416980a90182108453740a994c2106c531408393e610b44f54027a546079413d866b0cd2078404180270272012c05a8d3503ae3442013c0271e69028e5e681d917810286112801523760a72041c0830142041410f90e100290286112910e81070794951407d94ea0bc420d844314f9012e67c8c990312328a013ce2303ae33d200ac01502a6009a020c29d02b602ba011c62d015a104200cc03500e201a422784bf0f0d005600c804b004e002429e8023002a19a433585fd008218cc03883cb00fa4a8c0d98997030101f611282cd05a60f5a020c009002a15dc01180190096009c2a08225053a056c09880411ffd005601180190096009c11290b3002a0a740ad84048083078c1fa4015801216fc01385450d3600542c140238096009c011849b0a3e002429e8495094e2a9407a8545044a18fc13d8a4321aa02040f286ff007a00e40af85bf0ae205fa011c4a7094a125400c8009044a19ac9a892b300e20a740ad82cd07f5006602580270a3e00242ae85450a7a08945c780190082125425380f101ea2a9472d80230cbe15dc2bc92b301062cdc14e80e325b9008e70b827b148643540f381e5188e3d0469a802310f50066004853f003209ec7f08a428033385c0048541044a19a432f866b0aee3ce47a08fff00320a7412181de808300242a283010222447c0f280a3015a02a415d89d114860b9403e866b0af217f45a68d5f1e863cd479684690291005600a8301223e079415d8a45046e00f43954015804e041428f80090a8214fc78a8015047e0284020825c802b))))) (q (q (q (ReplayFast.packedGroup 6 0xca4083926503ca079c5da87e1032223fa009c6d70cd2004a07fd1d90029021e092832900ed013e0e78f3e802b021c00a857b021a000408393110ac6013c194811513fe143c7e780ff0596238a086c015010e041c98884b30d8a0f64309408b920a03fc46f40878116021c4af408b802a1cdc9538087802a041c287808b0bc61cdc1ec81e10012021c525812b06563eec0e4903f022e322430d89088117267400a810701164a8c1f583df07ce2b8c194832b023a3f7401480d3076606cc12d40d387ce0fac4ce811d1fba22ca00ac0d31486043400a930d03d20474090832b0652034c3b981eb04921b5c7d9830902ee01ec00041779e7e05dc7568f471ece358c7a682a308d2294a0f5c10d002a07a408e832b04f107a644180d3802a04347f0853f1f86100c7f0853f03c63f0c0f084a106560474069825509361264142827e802b291c0868fb11fc24c3c2f5801483ab061c615410d81e206d40f381e51f6209ec7d98009005604340e5ca0d19e9071e2878346821b043437241c18382071c4a68cd8838f077411e41c19e7e3b7c0e88cf2837f0f940da41af838e3ac20d6ccc503aa3aca0d0c1d31539060e768918919c5043e1958ae2818f0ee4919408f86522b8a045c08f16a9020e084808a80db490c0b28233021d019e0048ad080ab4a9c4af87370216028c02a91e516e6008408391592086060c01e8039018e15dc5a6825d055a0ae4033865d041a101c0cf802918ba145c4ed4067a54e257c821803d00da0e94169806702fa020a063c95f0bc6008430340a392be178c01082a480db06b479a405592be178c01082a512be07dc0fc92a7004219dc8ac80c701460084953895f03f219dc8ac81f70c7e17c402a8edb237a37fc779806d185e15b40178da70b0e06ba036c95f03f24a9c5b9863f0be23b6c8de8b711bfe3bcc2b6802f00da161c61781a1035f0e0c92940558396300405b8d1080430084953895f0e6e0fb41f383df0bfa17ec953895f02ce2dcc0cf82b300aa04c63138aaf078e27d2024c131026d0086953895f0e6e0f7c1f6802107ce0fac2fe85fb012e2674085895f02ce4a9c0408079078619642f981c10c4e0f1c02481bf035e3cd470b8c471e5a3d041a58e5a837f3b6c6178dff1dc639241a58ef2835f072c70d8e23062a0ef20cfc619171d01260b3804903f6030a02ac10b0be500868ed828912be041c2fd92a7025e47947fb89a3128a059c04083ed07ce0f7c1f585fd00f2267408e810b0cb217cc3138aaf078e19dc10680710306054402a802122ea131412e8591045209bc55f402182162cdc40b82950512041c2fe85510de201e42708689049e00844f792a721da1cc41f3807108e60f1c0c184ab033d06b63ea8ee2833f24244e486c7101a1f245848904832b315c7af81951ccd05be0b7819f0702307c0dc8c2e833f3b6c0dc8e9e82df3b8c0dc8ea4829b00a415c80d2828f00d4978853d02e504ee0cf8f3c80d701ac940402184a60084953406b80d6072c0e88c90825f13fc199411b88c622bc0b385e3075d0086129895f0bc615dc0e4860707ce0f7c01085490c4e34ec87c4021823a020412980210359028e0b78ed0811f2ccc0df8b8e80cf180c047843713d9017e000805f0036019c7c280a30a4201e40aa850702ae403c29a8293087e087409740678a421424408900f09a6125414988ff028e0c6418f405f80be041c0ab900f0526019c993888280bf006c290806100f2055410b805f262229a42608293113e16ac4b9841c80bf204400d852100f2055410b8f850a0e018426082930b9e16ac7758f5f03b2071c93e8ea9012a055c04b81e103ca0c8c02f8588802b0bd44c980148027004c36b40d99c5a07647b24015805221ba009c2fd00264c3412f801515a20bd404080d90236048c455814c81b3004c986801515a216e42df808100420bd417e825f086a14e412b823902760eba009c015002607a406c8674802707a42df866d035e20d40b9803f04b20ab400940d98cc603620f4c1e9002a0cba0c8c3f30fc20a444a98d571352064465181dd1ccd07a62df827b02e607a401f825883d316fc21a85b902e600fc0f48013047208120f4c09d106906d600081e91d5a0774659401381e2005412c8575002641ac0da918303d60bbc2e641eb813a03c20f4c1c508ed004e0788575098602743c686d90d56004a08bc11717fa07a435e8bf883d3068427b41df83be3d847af86451dd5077e4948ef10c82193c77941db8a8a154c2ff807e8233020408c802918661e02094c129106907262bb8fba8387041c1f385070a6903c60788422837b074467c41b79db6074467741b58a8215242e541b38bfa1aca0d6cb1d10462c0c58581cb1621022629f8b53010e022415984f505ee3c520cfcecf03aa33820cecba91f61065e0e88bcc830f074c0ee8bc282ff39c40e38ec682d72b4441a8fc3261a15fc0b5417982e221dc0e981c70c9a39c20b8c1710ca227f20b8cf2f0c9e3b1a0b5c7ed02d6293c28d887e82d711740e981b91d55057e73881c519710526105847c827717b4411413995fa2dbc2348b5e826f1cdc15c8fda826313cc27384ed09c60adc7ef41278d2228b2015c41507e600aa08bcbfd033e0d5a086c4df0a1e2ed207cc10b0a1e2122078c0f119fe074c67140f183aa074479f40dd82220c0456083d10581) (ReplayFast.packedGroup 6 0x268c953402182ae0054085832b064e257c953819f16e60474473804f020e008409b910904b9013e5518087009e385a043c1a1269101966e28dc91afe37046e88d77031200bc032407b802a01ec00a8005056a023c4af4019802a0ba400a8077003201ee0028331023a13ac0698a85148501de00a80e505d20054002810b0662047400c88e7116600540858005065e0b040f381e10662143c0668ab1030a30cc7ec8077074a435402983a107f2084400a80cd078600ac002808b0ace0364043860d1c56388c321807a810f076422c8f5f1e2e133c7a64077800a01c4140808a808b0014951402b802a476400c8015000a0ba408588e70056009413d402b808a006400a82e90662042c4738005200200ac08e81e104be1f3c30780771fca022a03bc0710501011600a801905d20cc40858045057e239c002802b023a07840f38fe5024208c44cb844d01f600941548185205e097c3e786af121e0dc4367859e808b006400a82e90662042c002802b023a2a12015c8e71486009664486008033476c00a401384f6001600280090032004c1f281a700550016012857502e60064009829b065e001422d930d01e1009600c8013004a011403b91dd010e4a2c002845a80ef47ec14d86d70afe09240b98655038d011600c804500260a6c0128107010e01dc1d681f5065d021e14d81290dae04542bf8a1c80ef041c02280250032004c14d8fb302c601dc29084c10dae1b742bf87a90bd2006c0bb4077932a0dcc0e0404580260a6c38f9308804b0f94009401981220094083857b096605cc0ab801902160052012c1bf002702440ab8045012200940098077005747ec009801501223ecc078832903ca079c8468ba900560fdc5da81ca80ef00540d682ba80b71b2c46f4025804a3f0c2bf801500b64c3401d9311121203340c88077208501ee454891a804b3f0c2a08fb30afe2cdc00a8091023a03a429e930d00764c44012877f2086265c000818100f50096022801500b6024409080cd1f8615fc08e82590a823ecc59b80e902164c34988808d01b6055410b8971032224bc2d582fb1452287c0c8803b004a12840f3881b010d03361768f871faa079c197408d8122054402d804511e6023410a802516e102367e1857f023a09640908015021614fc9869311032213fc17d832f03ce135c25081190016021e4e085ab1e32245c7af405b9f8614fc29e930d00764c4400a804501223ecc19583270482042c84682bf05762ea4378904307de016c21e863d03be002a02dc01501220c9c1208ba9262242347d9803b0576410c1f7841502a2011408582bf0de24c347e1853d0a7e0cac2bf8295049a11e403b8087106e1f143e880db0f7a0a2403885d100b63d8c09386c8810f05540ef82170c7a25cc21e844080ef02440a8808a808b021c0d38015021602440a88077021a0114195824d048204b458b82bb262200ec7e1930d208619c438081f900e2000404581950df2205202dc7f305e501160d38015021a021c0d7805b0012011202dc2e7101e06c40bd4045821a069c00a8087035e05cc2bd809100ee3ecc59b804500b601140d38015264a021c0d781730af602440a8808b1212410c0b5405b8f7a3ecc5028acd011a23fc4828909253e10c49608a5c808b04340d38015010e06bc0b985750af614f414f863f008a016c1d6877f00260854095405ba5e206040b68997159a085407f4045821a069c00a9325010e06bc0b9857b012201dc7d9810b02a2058c32c8045011a085402d408d821604743878b3c80b715d429e92f102da05d47d98b3704b208a402d88f301b62aac1388a3080b714f40c0805b0aea15ec2a08fb302d6142c0fc808d019a2974225833b027213141624045834e00547d98091010e01dc08581630cb204340d781730aea15ec2a0853d166e05441d692a100e20834225834f0c160474022813b042a354c52e8eb8827708541be808d051e2454470838b1231023637c8ec0808b069c043810d035e05cc2bd8575075a01a4022855d1f662cdc31f81b3042a0df437c8ee90276023476041b3842a354c6058a2a821b069c0864077802a048408f801300ee0c9c12c4087834e0054085857f0492094c7e18173010e006408380f081ff03fc1e241af807600fc0098258835b0ca4309407b80f606520d3c1570121045641a8b53065d024604881150b162ab208ac091022a09b40504115834e005404881151b71069e048913481430cc40f1833481233f0c29f8091264e3f8427f850f01420cc20c8c1911041024688b81c5066202440864191834e1dcc0d681ae8123445c0e28331032212840128fc30afe00ec988816300be06cc185812305d202420e2cfc30afe00ec9888163064a093412082bb002a017c18581b39f0a01c417941ad8d82099208acc8303ba07146e781151b19064600d82ed002905de0ef81548277399472c81d31c8d04ae56683c502ee04ec0ee812a8277157c0d68e3f027608b436087670f7e10220bbc50b1d6a3b4c131891c8257330465e86f9196d004e120810d066200541248013048e042c1b28fe5025a143c08390610256267c0ee8d631ece3d34234863482573d0c7968d5f083e0e1a08ad1db23f50436174801481ff06a40ea4013848203fc12082490026005411886d70aea05cc00192fb1f66091c170930b021604b4092801909be)) (q (ReplayFast.packedGroup 6 0x664153410d801203fe09988ee81e71fd40aa842d0a75037e1118b2b067e171a021c043001502d605a817081ab10dc0aa40cf83be19c40054045892a12940cb402d8cf2002a00ac0ff00f20432003c83b002a001c9868004802b001c43785e3014640fa003c2151b32001c6278d79031235a4946818b000e36646bc81891ad2093c6ce8d930df2366a003c18b000e09040d2818f000e062c016805d028e3ecc2d3805902ee0052016c29f1a8e363c067826102c21d947d9824f0e4e365c022802d01bd001e0c781651b26062c0c68051000e09cc13a8d8f0396066c150808d03620b44018811301e6007a003c05116162c349788549026206a411f800701aa166c95e801483532c2c586883b056e0ae4168886f1fb6105a098d2f1034a071c0e282d110de04c481441a59b1e364c046883b054207d46ca418f831609340c680511bbd062e0c5818f1b3236440d481cd17d1063e41c81a5262200120c5c1cf031636a40c78d7a839f36644dc8d90839b0f2441c41a5839e074c6d581a51b8d03f607e81cc839f36940d28db2839b19cc00541cb9342072615d808c838f07d441d419b9b7635bc0cd8d94838b0aec0f082d110de0f9c8ac41c38302002a0dfc87d037e0224019803110ea12a20dfc87d01124a84034840d09d21ca2033c50902e6019a096c50d01ce04b205cc087017214ba0d0c3b5034106f603c800a835b002c0c081ac811b22ec04641b7820a041a0d9c38300b106be004800a835b064c0448196834f4d2c005405f82ee022402f41a1811210320bcc5f102f1031e28780c681070254041419f8222358202fc3a900bd065e1d0805e832b0e8c02f4193888a017a0c8c34d00bd061e1c8805e830b0e3402f41818b8a017a0bfc5bb00bd05f62e0805e82f70dbc02f41778986017a0aac15518a105d627784f10e060b02079c0f3047505ce227805e8173112402f40b581722f2405a8bda817302e405f8c6882e334dc67280b1189105be0b88f3e82bf18240af81d1037232b203ac21d0f61009e985849700ea2d54230840d00be05bc10c81b9004e2e020b7c4ed09d62d745b0837f040105b60b7800082d730641bf8385182d056e7508e9d0702306a087c3a500be056c0b5810f184d05ae1bf83851849056e1d2815b00bd055e00081b70706055a0adcedd18520e0476c41599dd606f479c4157985e07445e8415182a200020aacf5307063d220a8c1d5030e065a094cceb179633c41d28128827b05fc592413b8ec22d0209cc01319da03c209bc60504f504be0048806824b0f9c95d4121a5f2155208dcad10bbe17842a3853f023626dc27a40d7820a020404b86ff060203743ba85ad0572035a08cc07d1741045e1728558821f3b5c1c18edc821347ec30941038ada1d12042cc3d020634ba02cc3a700bd015e225805e800b0494002803325422932002c005024a09341684005800a25ec0fd8d80800b04940028835096648aa002c12501c625ec0768085003a0cb4002824705a1001659680030c5e25ec02b800f001a0424076868d04fa20b440f810f022e1b9c08c86ad00b2130c09085a908ae0012084d1570216042409288cd0a6212cc0b99005106904ae1d2879900bd04a61c1805e824f038c018812481130dac02f4087897e017a033d35500bd010e0218089010e019a002c00507ad009e0028026824300141de4119800a056a08bc0050b9104560028808821f0014974410d800a277204ec0050139041e002815881ff00144eb40fb800a24da074c00513b103960028a1281b7001453b40d9800a24e2069c00512f9033600289348143001449f4091800a24ea047c005128102360028920811700144724089801247e42ba80870012010c0e64087888e021c2b780790c0e187c2488850810f00248fc407d9f660024009407b800a136a03bc3a500bf22ec02f4071859a364a032c17d0015017e002893280b7080c7a2404b85920002022cd9d1136351a015c031006a1a3a012ce310aee0ac493140218a1e04b200dc00511f50066085854a802b001414e401380aa013a002c013002a00140104015803600548aa80050806006c00a810b0032001408385e31f760f0c8c7903f025e15e481281e703c2019200dc0190a1209ac00d81070386160200dc00504f6017c0124019800a004c087895e8027001400d8a43008a00548ed804b0662004c08e8005008a00ac00c85cf130e16747f38351208500660028045002a4764009804b066207847f28167005600648ac828106ce016c484404b800a006c022801523b20ca420140458036001452181570141009603e8c008027004c00dc00500ee011428c810700f2141c025801b0a42055495180791f0a40a481680710bc607240f381e1004a186c1a98117140e22045a789f880970cbc09e922b01123eea022c015008a0ba4198404580ee00ac0028045002a042c083850f025a021c95183290bc63f1c379804b2212095a025c5fd21f2095a022c01523b6005402282ad065e178c03b8005207e442430d8211005601dc00281e11212012c7f981d70c1a378c0c98e26808b011403bc00500ee2b8c03d8015000a2674015810707da047412f92dd0aee117c08591db1a4501ee0ab81c280ef041c00289a30662047403b851914d20954246804880ef001404380090bc6059c083903f00f601da043c32f12be) (ReplayFast.packedGroup 6 0x4240ff81a10129008600480050002119400c80f30bc6052c24e80890092056404a801c8033257c0048001043a00141f5810f00620f7c1f6815b02ce040403d80270242299a004c21d000a0004004806b003248ac0a481010af6191c65f9309017e30b200cc0010a1e00240358439000a05c42f18579016a047c5cc8ba10ef201140198a0b01c2006400780530266021c08340198a1e03b408b4009800a00040594005813a0024002850f0002087400c86810171006610e80011da23b8c21d817e801300140d78001001201e407880c102be291a004c1af000201f40518b99023a4c4430940058012001400c850f037a004c0109311020e04b2010c0130aea01f40008a4707de01e40d5805503fa0672004c019035d00160588005003200040d7807d00f2004c985816d2622025c00080bb023207ec0b58009004102c600c80010192163c061807f0162100406f40b1803203240588575002502c606480c301f1001600c817d016203fc0d780051186037c063813681ff05f405880c9018601fc06f80f980fe04c4063c05502d50066063801901f202740c1930d009d03e600c8183087200041f98191256a027410e800102a202ec05f81ff197a190c65f4019803203fc0da856f027e052c04e81bb108603e200cc019013a4c345684019813a15bc0ad814b01be048c1ef83ed07d610e400080570032059408d886900f605cc98584970329031e000821d013a2d8c5b080c7099a04f40b18575027e052c07c40c7813a00040c180c70381060e2b78170818f000404e930d008d021e0438196817b18fc4a440b58c7e031a035c63f00d5023605e808c801702d400541818c7e165a013c63f004d017e02f800a81ff18fc07f4015802a002a0bec17d0015046608c800a80cf019c005417f853e27fa097c12f001503e607c808c82eb430c04641398272002a06bc0d7011901f603e800a8027004c0054173855e0232051c0a3001505c631f8fba81bb0374046416b833e0232057c0af0015008e011800a82d33f1c046415382a6002a080c63f0201059e31f8fd082cb27440464161853e3df20afc29f1fc1056e31f84d882b321640464157958202320a6c8e70119052e31f9028828f1d04005413f8c7e39ea09bc08d108a002a099c831011904c6541800a825b419c04641238c7e40fa08fc63f0761047614f83d8822718fc8fd4111a376002a086c00b0cb20232085c00b23ca0232084d003011903ce14f873681c70bfc04640e1853e3ec206fc55101190346335800a8193198c00540c38cb6002a060c6210015025e088808c812b18fc31e40798cea002a02bc10b0119015611c808c800b0c040464001813a00040788005013a000408492a6800b0f8404e800100ae17f4333805502b24c240ab4001800202741f3800500ae01e2002c87d000901e6005821d0bea3bc2002c3e7000a027402740058216025c04a809d07ce01fc1ed80790a3e02f418080050182296409f8465029a037a03cc0d1261a0f9c04e8fc30a7a14fc06780df012e025404e83e700fe0f6c0ff81f901860324070863d00f2041a070c43f020d037e1f3809d148d0346986809d07c6034402b85a7000e086400d40d18016087404e8d9e8003051c00040c98a3a1bc401440c7a07e43d403b403f8002043c0dc803e80d701ac8fd815e817b0c040888207073102d633c928d002502ce1f98fb301bd0106020808c816305fc005401d8cee0072042c57908be0d7c04240a590a606dc096408588be489c43a40838326002a01fc03f00ed006600c808c80db05cc005403f82d6056a00ec6530015002608280830296047c00e816701c203d407b80d10936147c1bd89b105c90016036808d003a059c07084a7094a126c24a8005007e0022002c06d011a00740b380e1094e129424d8495000a00260d8839c800b00740b380830b5a00cc05e8009000a038425281e722f604da004c083003a059c2d6800501c203d40044083815a0012036c005015a0a7c036801d02ce16b4041868f048e00e2041c01d03ce001407084a5003a059c07a8f8f05c900260428009017901b600e81670b5a001407080f5094a02b40368083017a0216019912103260eaa041c0e1094a001400e80ad00da059c2d691fb254d01b60f38f8f07b100e60c180b3054204c200ec00501c203d408985ad014a0b92002c0050012020c01c85d908aa086c00e80e101ea04146ef813300da052c04280b50fca047c151808d233a05d40718f95022d01b60a08dc48073007408e85ad02d2072a002c01d0106038424d81050a3e001408e80390b5a048c03685530aae4674817820903b618ac37b4005803a48ac41a857b0106038424d81050a3e001408f8fcc803b038407a801d02ce068c2d6808301c203d406380090161016607980588163086c22a8cf51a7a02c46ef8c50818f04e430280f08107038407a80f701a2126c28f810d02d203240a082e5018e0dec041415583620232086c0e101ea044c000810d05ca06c40a3c2cb011904c66038ce88167349475b80b3198d043609881c881ff058c26c8a4481c33db44d280e301c2043407080e31eda04744d280ff134a07940a389a5148a1364477414782c623ba02fc1810326017a099c21b08aa3142098c1310331044e0b48167233a0234153811302630a8c1508e7c822705a40b3919d011a))) (q (q (ReplayFast.packedGroup 5 0x254200dc001003e001c082801b059e053c04d85290f9a1ccc06580c50432024c066401b8032007c41b87c1204e43ca00cc0070042023c0888001004e0084047801f019a10c40168689166e3ed41a08019003500b600080210142007c97280cc804f000400f8021019a13ec21880a1096a14943e192bf01b10086010801f0cfe000447f40218002001c010895b0222000400f89590b4a2c22010c67f003f005445d80908037124c0844019896e288200bc017059e053200bc001035e002c009803b257602640aa8a46800f00540838017035e001a00bc015020e06bc10c8070800f001c00d4015800214840a98509002a441400b811500ca216c03384211e6a0b2408540178002142400a910502a6010c29088eb10be254200ac1530086148400f8065002a006447589650632005c4b14019800200540218950802b00040a9801511d2005400f806d02a6008447987a311da12e459d80e7262e31d400c4021802a054c00f8065002e23d200ac06d06c6007c03284150a42027c00a873506321e9c3a187330e7e48a41158021002e242a010c97901c6247200ac001003e0194036802112b600540d389128043000400f8065002e256a00fc001019a010c07d815300da007c8d6808a803f1e843cb80a68033012c020401580020d8c19082d701de0e244ac400b800204e4309400982ee06b2002c87d00d205ec0cb4001813a00040048005005a002403e80050002002c087928d0012004a005c0090016058c009400b8432143c004807d037a0014000800b00ee04ac01f81d10596015c0868015003210dc21080da8033000400280d702510056004807d0a1e0004002800b02560b2c02b810d00ee086410a83c301d2005406984210031002e0008009000a002a00cc1351b890026000821d0032002421c85f51dbd00260008019003e00247d980468013001400c8009003e19347d9815c801300840008005003203f4004808102c2007c01e805703fe06840fe81f907ba0fa403f816f043a2dac76f8b691c8a3b4c0ba84f5084e3ad40c0826901520b3407240218032007c7d98ad0803f00040028019043a007c0bc8ef0803f0064000821d000a043c897806f01fa01fc004808103fe05840fe808d0042055c00f4021800200140878053010e041c7758ef10c9a371200cc009043a0014000814b07d60f7c087801901e6008402980ab004e065c2498653021202f2013c001043a001400483eb021e0084028804d0032044c21c80751bf23b5c69084c71c8200bc08192d680430024000821d000a0fac0878031003202040ad801f224200642f1800901e60fac0a58005000200840cb84930ca6) (ReplayFast.packedGroup 4 0x49416d80990bbe0efc0148804801f125c55f8b9d03662eaa005c0d106be002a006c001020a147c22f850d1f92018a002c0010efe0014004c0d100150016000809d003a177495d80128007006400f802710fa05dc0e1800300d200dc01a8009004200140068197001e1aa436e8297035e017426388f6801f007c013887d000601a401b8009004211d403081c3001a011400d400d800a009c0018069006200cc43a9179024e21f40e18177000e147c0c384a9028605040d786dd0daa091401c8168800b007c013800300d211d443e80370012008403084a70d46006a001c00108ea009c43e81770032007c003851f0006003c00880f5009a2694167800501061adc0df860b0d461c3441587c90fee0b8a002c001000e03d4013804d134a0b3c23a8019003e008429487c1204e001435190f2800b000400f8021004e014c00380f5000611d443e81c302ee147c254800d000a2e0444287e70d362222006c001000e03d4013887d02ee014c28f84a9009a11d402881c30d7e228401781af001a2dc409d8b9d15ee2d045d588ff12060d14486400d80020034001824d013221d2017c02710fa05dc0e186dc804f22ec000801f019a1fdc3e18797004e017c016c0a701f5009e000801f019a1fdc3e18797086211d406c834307a900860008431084a)) (q (ReplayFast.packedGroup 3 0xe540c2800909fa028493984b50d4a247a004c01f000e06bc011802118a23cd402d8ee3016e051469e4005800a002498b8fb50d3206bc03f80ae8017000400a80030f7a1df400f40098002000c00c80150f7a007c4cd8005000e04140d7812f019e008430585250f82409c004800b001a0164252814f03fe291a006c00120c2013a005c0070032000c0d780cf0c160024015800b01ee489438386e10dd60372005c1af020a053c0a38a4680130b3c07540058002000c00f8007020a147c0028009001602142bc80250c0e3ed42f1906106be4a8a005c0d500ed00260008005000e0034005800f01a2147c00480130076) (q (ReplayFast.packedGroup 2 0x24066843114ae0b3c0a7926b0f861e5c056802c8013007c27e80030032001c0828b7d002e148a001c0010006007c050867f12b1001600480050b42006400180150f7a002c3e287d111760364050869123a1002600080050b42000c00c801f000e041400a850d2016029498b8fb51686496434492ab00e6) (ReplayFast.packedGroup 1 0x2001c002809d1de100060008a350005001e10e8002800b17d4001c001000a125400381050032000c352801f0956)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29541 : (runProg 6 (evenMask 217) (s29541,get4 s29541 0) p29541).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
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
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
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
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h22 h62 h64 h76 h78 h84 h87 h90 h94 h126 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s29541 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3849,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 Z1191 87),(R Z5409 u84 84),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2018,(R (R Z6792 u64 64) u128 128),Z2018,Z2018⟩,⟨(R (R Z2782 u86 86) u126 126),(R Z7444 u94 94),(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨(R u65 Z226 65),Z4224,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1409,Z5782,Z1409,Z1409⟩,⟨(R u43 Z2216 43),(R Z6928 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u113 Z2924 113),Z7591,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u45 Z633 45),(R (R (R Z4945 u12 12) u76 76) u84 84),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u87 Z1612 87),Z6218,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z7036 u64 64) u128 128),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨(R (R u62 Z3182 62) u64 64),(R Z7734 u94 94),(R (R u62 Z3182 62) u64 64),(R (R u62 Z3182 62) u64 64)⟩⟩,⟨⟨(R Z986 u84 84),(R Z5200 u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1850,(R Z6578 u94 94),Z1850,Z1850⟩,⟨(R u113 Z2558 113),(R Z7320 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3880,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u8 Z1220 8),Z5687,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u8 Z2056 8),Z6819,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R u87 Z2817 87),Z7475,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R Z326 u23 23),Z4524,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨Z1467,Z5843,Z1467,Z1467⟩,⟨(R u107 Z2237 107),Z6955,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z2993 u126 126),Z7618,(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R u78 Z712 78),(R (R Z5002 u12 12) u76 76),(R u78 Z712 78),(R u78 Z712 78)⟩,⟨(R (R Z1650 u16 16) u64 64),Z6300,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨Z2435,Z7112,Z2435,Z2435⟩,⟨Z3322,(R Z7771 u94 94),Z3322,Z3322⟩⟩,⟨⟨Z1005,Z5262,Z1005,Z1005⟩,⟨Z1884,Z6666,Z1884,Z1884⟩,⟨Z2628,(R Z7349 u16 16),Z2628,Z2628⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4078 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u90 Z1335 90),Z5724,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2078,(R Z6852 u94 94),Z2078,Z2078⟩,⟨Z2841,Z7506,Z2841,Z2841⟩⟩,⟨⟨(R u8 Z369 8),Z4612,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R Z1516 u94 94),(R (R Z6028 u64 64) u128 128),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2274 107),Z6980,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3067,Z7650,Z3067,Z3067⟩⟩,⟨⟨Z755,(R (R Z5020 u12 12) u76 76),Z755,Z755⟩,⟨Z1731,(R (R Z6398 u64 64) u128 128),Z1731,Z1731⟩,⟨(R u113 Z2508 113),Z7165,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3465,(R (R (R Z7795 u64 64) u94 94) u128 128),Z3465,Z3465⟩⟩,⟨⟨(R u22 Z1101 22),Z5307,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1939,Z6716,Z1939,Z1939⟩,⟨Z2666,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2666,Z2666⟩,Z3758⟩⟩,⟨⟨⟨Z141,(R (R Z4104 u12 12) u76 76),Z141,Z141⟩,⟨Z1360,Z5753,Z1360,Z1360⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6888,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2872,(R (R Z7556 u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (R Z4925 u12 12) u76 76),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1588,(R (R Z6100 u64 64) u128 128),Z1588,Z1588⟩,⟨(R u109 Z2316 109),(R Z7007 u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3105,Z7675,Z3105,Z3105⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5038 u12 12) u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1784,Z6470,Z1784,Z1784⟩,⟨(R u49 Z2524 49),(R (R Z7277 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3557,(R (R Z7847 u64 64) u128 128),Z3557,Z3557⟩⟩,⟨⟨(R u87 Z1175 87),(R Z5379 u84 84),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1981,(R Z6755 u94 94),Z1981,Z1981⟩,⟨(R u113 Z2713 113),Z7407,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3860,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u87 Z1196 87),Z5653,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2032,(R Z6797 u94 94),Z2032,Z2032⟩,⟨(R (R Z2786 u86 86) u126 126),(R (R Z7452 u64 64) u128 128),(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩⟩,⟨⟨(R u65 Z239 65),Z4244,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1413,Z5793,Z1413,Z1413⟩,⟨(R u43 Z2224 43),Z6934,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2946,(R Z7597 u94 94),Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R (R Z4949 u12 12) u76 76) u84 84),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u87 Z1616 87),(R Z6244 u16 16),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R Z3234 u64 64),(R Z7738 u94 94),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z993,(R Z5205 u84 84),Z993,Z993⟩,⟨Z1859,(R Z6588 u94 94),Z1859,Z1859⟩,⟨(R u49 Z2578 49),(R Z7328 u16 16),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3884,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1254,Z5693,Z1254,Z1254⟩,⟨Z2060,Z6824,Z2060,Z2060⟩,⟨Z2821,Z7483,Z2821,Z2821⟩⟩,⟨⟨(R u87 Z343 87),Z4556,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1489,Z5863,Z1489,Z1489⟩,⟨(R u107 Z2241 107),(R Z6962 u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u43 Z3018 43),(R (R Z7626 u64 64) u128 128),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R (R u78 Z720 78) u94 94),(R (R Z5006 u12 12) u76 76),(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨Z1659,(R Z6316 u94 94),Z1659,Z1659⟩,⟨(R (R Z2459 u16 16) u64 64),Z7133,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3327,(R Z7776 u94 94),Z3327,Z3327⟩⟩,⟨⟨Z1009,Z5276,Z1009,Z1009⟩,⟨Z1888,Z6682,Z1888,Z1888⟩,⟨Z2645,(R Z7357 u16 16),Z2645,Z2645⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4084 u12 12) u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u90 Z1342 90),Z5733,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2086,Z6857,Z2086,Z2086⟩,⟨Z2847,(R (R Z7511 u64 64) u128 128),Z2847,Z2847⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z4640,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R u62 Z1523 62),Z6044,(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u45 Z2300 45),(R Z6992 u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3077 u64 64),(R Z7655 u94 94),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z773,(R (R Z5024 u12 12) u76 76),Z773,Z773⟩,⟨Z1755,(R Z6416 u94 94),Z1755,Z1755⟩,⟨(R u113 Z2512 113),(R Z7184 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3496,(R (R Z7822 u64 64) u128 128),Z3496,Z3496⟩⟩,⟨⟨(R u22 Z1105 22),(R Z5362 u84 84),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1955,Z6723,Z1955,Z1955⟩,⟨(R Z2676 u84 84),(R (R (R Z7391 u16 16) u64 64) u128 128),(R Z2676 u84 84),(R Z2676 u84 84)⟩,Z3762⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R Z4108 u12 12) u76 76),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1371,Z5757,Z1371,Z1371⟩,⟨Z2175,Z6893,Z2175,Z2175⟩,⟨Z2879,(R (R Z7566 u64 64) u128 128),Z2879,Z2879⟩⟩,⟨⟨Z512,(R (R Z4929 u12 12) u76 76),Z512,Z512⟩,⟨(R u87 Z1600 87),Z6120,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2322 109),(R (R Z7015 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u62 (R u45 Z3115 45) 62),Z7680,(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5043 u12 12) u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1807,Z6478,Z1807,Z1807⟩,⟨(R u49 Z2529 49),(R Z7295 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3572,(R (R Z7852 u64 64) u128 128),Z3572,Z3572⟩⟩,⟨⟨(R u87 Z1179 87),(R Z5385 u84 84),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1987,(R Z6767 u16 16),Z1987,Z1987⟩,⟨(R u113 Z2720 113),(R Z7414 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3868,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1201,Z5662,Z1201,Z1201⟩,⟨Z2047,Z6806,Z2047,Z2047⟩,⟨Z2795,(R Z7456 u94 94),Z2795,Z2795⟩⟩,⟨⟨(R u8 Z260 8),(R Z4300 u84 84),(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1431,Z5807,Z1431,Z1431⟩,⟨(R u107 Z2228 107),Z6940,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u62 Z2958 62),(R Z7601 u94 94),(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4993 u12 12) u76 76),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1625,(R (R Z6258 u16 16) u94 94),Z1625,Z1625⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7081 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3252,(R (R Z7758 u64 64) u128 128),Z3252,Z3252⟩⟩,⟨⟨Z997,Z5249,Z997,Z997⟩,⟨Z1870,(R (R (R Z6599 u64 64) u94 94) u128 128),Z1870,Z1870⟩,⟨(R u113 Z2603 113),(R Z7333 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4056 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u90 Z1281 90),Z5699,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u8 Z2064 8),(R Z6839 u94 94),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R u87 Z2828 87),Z7489,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u8 Z354 8),Z4576,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1505,Z5976,Z1505,Z1505⟩,⟨(R u43 Z2245 43),Z6967,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u107 Z3035 107),(R (R Z7632 u64 64) u128 128),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z724,(R (R Z5011 u12 12) u76 76),Z724,Z724⟩,⟨(R (R Z1674 u94 94) u128 128),Z6336,(R (R Z1674 u94 94) u128 128),(R (R Z1674 u94 94) u128 128)⟩,⟨Z2483,(R Z7140 u94 94),Z2483,Z2483⟩,⟨Z3393,(R Z7783 u94 94),Z3393,Z3393⟩⟩,⟨⟨(R u87 Z1082 87),Z5281,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u45 Z1904 45),Z6694,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2649,(R (R Z7364 u16 16) u94 94),Z2649,Z2649⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4090 u12 12) u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u90 Z1349 90),Z5739,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R Z2097 u72 72),(R (R Z6873 u64 64) u128 128),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2856,Z7527,Z2856,Z2856⟩⟩,⟨⟨(R u65 Z434 65),Z4684,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1573,Z6056,Z1573,Z1573⟩,⟨(R u45 Z2308 45),Z6997,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3093,(R (R (R Z7659 u64 64) u94 94) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R u78 Z806 78),(R (R Z5029 u12 12) u76 76),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1772,Z6436,Z1772,Z1772⟩,⟨(R u113 Z2516 113),(R Z7218 u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3503,Z7834,Z3503,Z3503⟩⟩,⟨⟨(R u22 Z1109 22),(R Z5367 u84 84),(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨Z1964,(R (R Z6730 u64 64) u128 128),Z1964,Z1964⟩,⟨(R Z2680 u84 84),(R (R (R Z7396 u16 16) u64 64) u128 128),(R Z2680 u84 84),(R Z2680 u84 84)⟩,Z3767⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R (R Z4112 u12 12) u76 76),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1386,Z5763,Z1386,Z1386⟩,⟨Z2202,(R Z6908 u94 94),Z2202,Z2202⟩,⟨(R Z2888 u128 128),Z7572,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4933 u12 12) u76 76),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1604,Z6154,Z1604,Z1604⟩,⟨(R u109 Z2326 109),Z7022,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 Z3147 109),(R (R Z7684 u64 64) u128 128),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u90 Z929 90),(R (R Z5048 u12 12) u76 76),(R u90 Z929 90),(R u90 Z929 90)⟩,⟨(R u107 Z1827 107),(R (R Z6490 u64 64) u128 128),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2550 113),(R Z7301 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3589⟩,⟨⟨(R u87 Z1183 87),(R Z5394 u84 84),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1991,(R (R (R Z6778 u16 16) u64 64) u128 128),Z1991,Z1991⟩,⟨Z2734,Z7419,Z2734,Z2734⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3876,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u22 (R u8 Z1215 8) 22),Z5672,(R u22 (R u8 Z1215 8) 22),(R u22 (R u8 Z1215 8) 22)⟩,⟨Z2051,Z6812,Z2051,Z2051⟩,⟨(R Z2810 u23 23),Z7464,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z4496,(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨Z1446,Z5819,Z1446,Z1446⟩,⟨(R u107 Z2233 107),(R (R Z6945 u64 64) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u90 Z2982 90),(R (R Z7611 u64 64) u128 128),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u78 Z699 78),(R (R Z4997 u12 12) u76 76),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1636,(R (R (R Z6289 u16 16) u64 64) u128 128),Z1636,Z1636⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7101,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3262 u128 128),(R (R Z7767 u64 64) u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z1001,Z5254,Z1001,Z1001⟩,⟨Z1879,(R (R Z6628 u64 64) u128 128),Z1879,Z1879⟩,⟨(R u113 Z2614 113),(R Z7338 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4074 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u90 Z1287 90),Z5710,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u8 Z2068 8),(R Z6848 u94 94),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R u87 Z2832 87),(R (R Z7500 u64 64) u128 128),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u8 Z360 8),Z4592,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1510,Z6012,Z1510,Z1510⟩,⟨(R u107 Z2269 107),Z6976,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u107 Z3044 107),(R Z7643 u94 94),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z5015 u12 12) u76 76),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z6366 u94 94),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2491 49),(R (R Z7151 u64 64) u128 128),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3460,(R (R (R Z7790 u64 64) u94 94) u128 128),Z3460,Z3460⟩⟩,⟨⟨(R u22 Z1097 22),Z5297,(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨(R u109 Z1925 109),(R (R Z6710 u64 64) u128 128),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2659,(R (R (R (R Z7369 u16 16) u64 64) u94 94) u128 128),Z2659,Z2659⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4095 u12 12) u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R u90 Z1356 90) u94 94),Z5746,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R Z2101 u72 72),(R (R Z6882 u64 64) u128 128),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨(R Z2866 u64 64),(R Z7537 u94 94),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z459,Z4708,Z459,Z459⟩,⟨Z1579,(R Z6068 u94 94),Z1579,Z1579⟩,⟨(R u45 Z2312 45),(R Z7003 u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3101 u128 128),Z7668,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R (R Z828 u72 72) u76 76),(R (R Z5033 u12 12) u76 76),(R (R Z828 u72 72) u76 76),(R (R Z828 u72 72) u76 76)⟩,⟨Z1779,(R Z6458 u94 94),Z1779,Z1779⟩,⟨(R u113 Z2520 113),(R Z7257 u94 94),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3521,(R (R Z7841 u64 64) u128 128),Z3521,Z3521⟩⟩,⟨⟨(R u22 Z1113 22),(R Z5375 u84 84),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1969,(R Z6739 u94 94),Z1969,Z1969⟩,⟨(R u49 Z2693 49),Z7401,(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4120 u12 12) u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1393,Z5770,Z1393,Z1393⟩,⟨Z2206,(R Z6922 u16 16),Z2206,Z2206⟩,⟨(R Z2892 u128 128),(R (R Z7577 u64 64) u128 128),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u107 Z558 107),(R (R (R Z4941 u12 12) u76 76) u84 84),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1608,(R (R Z6168 u64 64) u128 128),Z1608,Z1608⟩,⟨(R u45 Z2330 45),(R (R Z7030 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u62 Z3176 62),(R (R (R Z7704 u64 64) u94 94) u128 128),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨(R Z962 u23 23),(R (R Z5055 u12 12) u76 76),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1837,(R Z6534 u94 94),Z1837,Z1837⟩,⟨(R u113 Z2554 113),(R Z7308 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3615⟩,⟨⟨(R u87 Z1187 87),(R Z5400 u84 84),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1995,Z6783,Z1995,Z1995⟩,⟨(R u62 (R u22 Z2754 22) 62),Z7428,(R u62 (R u22 Z2754 22) 62),(R u62 (R u22 Z2754 22) 62)⟩,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u87 Z1192 87),(R Z5411 u84 84),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2020,Z6793,Z2020,Z2020⟩,⟨(R Z2783 u86 86),Z7447,(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R u65 Z227 65),Z4232,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1410,Z5789,Z1410,Z1410⟩,⟨(R u43 Z2218 43),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u113 Z2928 113),Z7592,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u45 Z634 45),(R (R (R Z4946 u12 12) u76 76) u84 84),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u87 Z1613 87),(R Z6234 u16 16),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z7056 u16 16),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨(R (R u62 Z3184 62) u64 64),(R Z7735 u94 94),(R (R u62 Z3184 62) u64 64),(R (R u62 Z3184 62) u64 64)⟩⟩,⟨⟨Z990,(R Z5201 u84 84),Z990,Z990⟩,⟨Z1853,(R Z6582 u94 94),Z1853,Z1853⟩,⟨Z2574,(R (R Z7323 u16 16) u94 94),Z2574,Z2574⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3881,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u8 Z1221 8),Z5688,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2057,(R Z6820 u94 94),Z2057,Z2057⟩,⟨Z2818,(R (R Z7478 u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R u87 Z340 87),Z4540,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1468,Z5846,Z1468,Z1468⟩,⟨(R u107 Z2238 107),(R (R Z6958 u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2999,Z7619,Z2999,Z2999⟩⟩,⟨⟨(R u78 Z715 78),(R (R Z5003 u12 12) u76 76),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R (R Z1651 u16 16) u64 64),Z6302,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R Z2456 u64 64),(R (R Z7117 u64 64) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3324,(R Z7772 u94 94),Z3324,Z3324⟩⟩,⟨⟨Z1006,Z5263,Z1006,Z1006⟩,⟨Z1885,(R (R Z6672 u64 64) u128 128),Z1885,Z1885⟩,⟨Z2633,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2633,Z2633⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4079 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u90 Z1336 90),Z5727,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2080,(R Z6853 u94 94),Z2080,Z2080⟩,⟨Z2843,Z7507,Z2843,Z2843⟩⟩,⟨⟨(R u8 Z372 8),Z4628,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R Z1517 u94 94),Z6032,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2276 107),(R (R Z6981 u64 64) u128 128),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R Z3073 u64 64),(R Z7652 u94 94),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z756,(R (R Z5021 u12 12) u76 76),Z756,Z756⟩,⟨Z1742,(R (R Z6400 u64 64) u128 128),Z1742,Z1742⟩,⟨(R u113 Z2509 113),(R (R Z7169 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3467,(R (R (R Z7796 u64 64) u94 94) u128 128),Z3467,Z3467⟩⟩,⟨⟨(R u22 Z1102 22),(R Z5356 u84 84),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1943,Z6719,Z1943,Z1943⟩,⟨Z2668,(R Z7384 u16 16),Z2668,Z2668⟩,Z3759⟩⟩,⟨⟨⟨(R u8 Z148 8),(R (R Z4105 u12 12) u76 76),(R u8 Z148 8),(R u8 Z148 8)⟩,⟨Z1361,Z5754,Z1361,Z1361⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6889,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2873,Z7557,Z2873,Z2873⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R (R Z4926 u12 12) u76 76),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1591,(R Z6108 u16 16),Z1591,Z1591⟩,⟨(R u109 Z2317 109),(R (R (R Z7008 u64 64) u94 94) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u62 (R u45 Z3108 45) 62),(R (R Z7677 u64 64) u128 128),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5039 u12 12) u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u43 Z1789 43),Z6472,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2525 49),(R (R Z7289 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3559,(R (R Z7848 u64 64) u128 128),Z3559,Z3559⟩⟩,⟨⟨(R u87 Z1176 87),(R Z5381 u84 84),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1982,(R (R Z6763 u64 64) u128 128),Z1982,Z1982⟩,⟨(R u113 Z2714 113),(R (R Z7410 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3861,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u87 Z1197 87),Z5656,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2043,Z6801,Z2043,Z2043⟩,⟨Z2787,(R Z7453 u94 94),Z2787,Z2787⟩⟩,⟨⟨Z244,Z4252,Z244,Z244⟩,⟨Z1418,Z5798,Z1418,Z1418⟩,⟨(R u43 Z2225 43),Z6936,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u62 Z2947 62),(R Z7598 u94 94),(R u62 Z2947 62),(R u62 Z2947 62)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R (R Z4951 u12 12) u76 76) u84 84),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1617,(R Z6246 u16 16),Z1617,Z1617⟩,⟨(R u109 Z2360 109),Z7069,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3235 u64 64),(R (R (R Z7740 u64 64) u94 94) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z994,(R Z5207 u84 84),Z994,Z994⟩,⟨Z1862,(R Z6594 u94 94),Z1862,Z1862⟩,⟨(R u49 Z2579 49),(R Z7330 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3885,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1275 u26 26),Z5695,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2061,Z6825,Z2061,Z2061⟩,⟨(R u87 Z2822 87),(R (R Z7485 u64 64) u128 128),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u87 Z345 87),Z4560,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1491,Z5867,Z1491,Z1491⟩,⟨Z2242,Z6963,Z2242,Z2242⟩,⟨(R u107 Z3028 107),Z7628,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R (R u78 Z721 78) u94 94),(R (R Z5007 u12 12) u76 76),(R (R u78 Z721 78) u94 94),(R (R u78 Z721 78) u94 94)⟩,⟨Z1668,Z6330,Z1668,Z1668⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7136 u64 64) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3328,(R Z7777 u94 94),Z3328,Z3328⟩⟩,⟨⟨Z1042,Z5277,Z1042,Z1042⟩,⟨Z1889,(R (R Z6686 u64 64) u128 128),Z1889,Z1889⟩,⟨Z2646,(R Z7358 u16 16),Z2646,Z2646⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4085 u12 12) u76 76),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u90 Z1343 90),Z5734,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2087,Z6859,Z2087,Z2087⟩,⟨Z2850,(R Z7522 u94 94),Z2850,Z2850⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4648,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u62 (R u22 Z1528 22) 62),Z6046,(R u62 (R u22 Z1528 22) 62),(R u62 (R u22 Z1528 22) 62)⟩,⟨(R u45 Z2301 45),Z6994,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3078 u64 64),(R Z7656 u94 94),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z774,(R (R Z5025 u12 12) u76 76),Z774,Z774⟩,⟨Z1756,Z6428,Z1756,Z1756⟩,⟨(R u113 Z2513 113),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3498,Z7827,Z3498,Z3498⟩⟩,⟨⟨(R u22 Z1106 22),(R Z5363 u84 84),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z1956,Z6725,Z1956,Z1956⟩,⟨(R Z2677 u84 84),(R Z7392 u16 16),(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3763⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (R Z4109 u12 12) u76 76),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1377,Z5758,Z1377,Z1377⟩,⟨Z2176,Z6895,Z2176,Z2176⟩,⟨Z2882,Z7568,Z2882,Z2882⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4930 u12 12) u76 76),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1601,Z6132,Z1601,Z1601⟩,⟨(R u109 Z2323 109),Z7016,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 Z3121 45),(R (R Z7681 u64 64) u128 128),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z883,(R (R Z5044 u12 12) u76 76),Z883,Z883⟩,⟨(R u107 Z1815 107),Z6480,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2530 49),(R Z7297 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3575⟩,⟨⟨(R u87 Z1180 87),(R Z5389 u84 84),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1988,(R Z6769 u16 16),Z1988,Z1988⟩,⟨(R u113 Z2725 113),Z7415,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3873,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u22 Z1212 22),Z5665,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2048,Z6808,Z2048,Z2048⟩,⟨Z2804,(R Z7457 u94 94),Z2804,Z2804⟩⟩,⟨⟨(R u22 (R u8 Z263 8) 22),(R Z4304 u84 84),(R u22 (R u8 Z263 8) 22),(R u22 (R u8 Z263 8) 22)⟩,⟨(R (R Z1434 u12 12) u26 26),Z5808,(R (R Z1434 u12 12) u26 26),(R (R Z1434 u12 12) u26 26)⟩,⟨(R u107 Z2229 107),Z6941,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u62 Z2963 62),(R Z7603 u94 94),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4994 u12 12) u76 76),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1626,(R (R Z6260 u16 16) u94 94),Z1626,Z1626⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7086 u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3258 u128 128),(R (R Z7762 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z998,Z5251,Z998,Z998⟩,⟨Z1873,(R (R (R Z6600 u64 64) u94 94) u128 128),Z1873,Z1873⟩,⟨(R u113 Z2604 113),(R (R Z7334 u16 16) u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4058 u12 12) u76 76) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u90 Z1283 90),Z5701,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u8 Z2065 8),Z6843,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨(R u87 Z2829 87),(R Z7492 u94 94),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u8 Z356 8),Z4580,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1506,Z5980,Z1506,Z1506⟩,⟨(R u43 Z2247 43),(R (R Z6970 u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u107 Z3037 107),(R Z7634 u94 94),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z736,(R (R Z5012 u12 12) u76 76),Z736,Z736⟩,⟨(R (R Z1675 u94 94) u128 128),(R (R Z6346 u64 64) u128 128),(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨(R Z2484 u128 128),(R Z7141 u94 94),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3399,(R Z7785 u94 94),Z3399,Z3399⟩⟩,⟨⟨(R u87 Z1083 87),Z5282,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u45 Z1905 45),(R (R Z6698 u64 64) u128 128),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2650,(R (R Z7365 u16 16) u94 94),Z2650,Z2650⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4092 u12 12) u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u90 Z1353 90),Z5740,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R Z2098 u72 72),Z6874,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2859,(R (R Z7530 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z440 65),Z4692,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1575,Z6058,Z1575,Z1575⟩,⟨(R u45 Z2309 45),(R (R Z7000 u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3098,Z7663,Z3098,Z3098⟩⟩,⟨⟨(R u78 Z807 78),(R (R Z5030 u12 12) u76 76),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1774,Z6440,Z1774,Z1774⟩,⟨(R u113 Z2517 113),(R Z7229 u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3505,(R (R Z7836 u64 64) u128 128),Z3505,Z3505⟩⟩,⟨⟨(R u22 Z1110 22),(R Z5372 u84 84),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z1965,(R Z6732 u16 16),Z1965,Z1965⟩,⟨Z2681,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2681,Z2681⟩,Z3769⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R (R Z4117 u12 12) u76 76),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1388,Z5765,Z1388,Z1388⟩,⟨Z2203,(R Z6917 u16 16),Z2203,Z2203⟩,⟨Z2889,Z7573,Z2889,Z2889⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4934 u12 12) u76 76),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1605,Z6156,Z1605,Z1605⟩,⟨(R u109 Z2327 109),Z7023,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u109 Z3150 109),(R (R Z7686 u64 64) u128 128),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R (R Z5050 u12 12) u76 76),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨(R u107 Z1828 107),(R (R Z6492 u64 64) u128 128),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2551 113),(R Z7302 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3609⟩,⟨⟨(R u87 Z1184 87),(R Z5396 u84 84),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1992,Z6779,Z1992,Z1992⟩,⟨(R u62 Z2748 62),(R (R Z7422 u64 64) u128 128),(R u62 Z2748 62),(R u62 Z2748 62)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3877,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u22 Z1216 22),Z5676,(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨(R u8 Z2053 8),Z6813,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R Z2813 u23 23),(R (R Z7467 u64 64) u128 128),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨Z300,Z4500,Z300,Z300⟩,⟨(R u90 Z1452 90),Z5828,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u107 Z2234 107),Z6946,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u90 Z2987 90),Z7612,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u78 Z702 78),(R (R Z4998 u12 12) u76 76),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R Z1647 u64 64),(R (R (R Z6292 u16 16) u64 64) u128 128),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7102,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3263,(R (R Z7768 u64 64) u128 128),Z3263,Z3263⟩⟩,⟨⟨Z1002,Z5257,Z1002,Z1002⟩,⟨Z1881,Z6638,Z1881,Z1881⟩,⟨(R u113 Z2616 113),(R Z7339 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4075 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1292,Z5712,Z1292,Z1292⟩,⟨(R u8 Z2069 8),(R Z6849 u94 94),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R u87 Z2833 87),Z7501,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u8 Z363 8),Z4600,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R Z1513 u94 94),Z6014,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2270 107),Z6977,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u107 Z3045 107),Z7646,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z5016 u12 12) u76 76),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6368 u94 94),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2505 49),Z7159,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3462,(R Z7791 u94 94),Z3462,Z3462⟩⟩,⟨⟨(R u22 Z1098 22),Z5302,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨(R u109 Z1930 109),(R (R Z6712 u64 64) u128 128),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2660,(R Z7372 u16 16),Z2660,Z2660⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4096 u12 12) u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u90 Z1357 90),Z5747,(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6883 u64 64) u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2867,(R (R (R Z7538 u64 64) u94 94) u128 128),Z2867,Z2867⟩⟩,⟨⟨(R (R (R Z480 u12 12) u14 14) u26 26),Z4712,(R (R (R Z480 u12 12) u14 14) u26 26),(R (R (R Z480 u12 12) u14 14) u26 26)⟩,⟨Z1582,Z6086,Z1582,Z1582⟩,⟨(R u109 Z2313 109),(R Z7004 u94 94),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3102,(R (R Z7672 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5035 u12 12) u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1780,(R Z6460 u94 94),Z1780,Z1780⟩,⟨(R u113 Z2521 113),(R Z7258 u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3522,Z7843,Z3522,Z3522⟩⟩,⟨⟨(R u22 Z1114 22),(R Z5376 u84 84),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1973,Z6740,Z1973,Z1973⟩,⟨(R u49 Z2694 49),(R Z7402 u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4212,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1395,Z5771,Z1395,Z1395⟩,⟨(R u43 Z2212 43),(R (R Z6923 u16 16) u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2893,Z7584,Z2893,Z2893⟩⟩,⟨⟨(R Z559 u76 76),(R (R (R Z4942 u12 12) u76 76) u84 84),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u87 Z1609 87),Z6186,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u45 Z2331 45),Z7031,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R u62 Z3179 62) u64 64),Z7708,(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩,⟨⟨(R u87 Z979 87),(R Z5197 u84 84),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1838,Z6554,Z1838,Z1838⟩,⟨(R u113 Z2555 113),(R Z7310 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3616⟩,⟨⟨(R u87 Z1188 87),(R Z5402 u84 84),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1996,(R Z6784 u94 94),Z1996,Z1996⟩,⟨Z2763,Z7429,Z2763,Z2763⟩,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3858,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u87 Z1194 87),(R Z5412 u84 84),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2021,Z6794,Z2021,Z2021⟩,⟨(R (R Z2784 u86 86) u126 126),Z7448,(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩⟩,⟨⟨(R u65 Z232 65),Z4236,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1411,Z5791,Z1411,Z1411⟩,⟨(R u43 Z2222 43),Z6932,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u113 Z2937 113),Z7593,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R (R Z4947 u12 12) u76 76) u84 84),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1614,(R Z6236 u16 16),Z1614,Z1614⟩,⟨(R u109 Z2356 109),(R Z7062 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3211,(R Z7736 u94 94),Z3211,Z3211⟩⟩,⟨⟨Z991,(R Z5203 u84 84),Z991,Z991⟩,⟨Z1856,(R Z6584 u94 94),Z1856,Z1856⟩,⟨Z2575,(R Z7326 u16 16),Z2575,Z2575⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3882,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u87 Z1236 87),Z5689,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u8 Z2058 8),Z6822,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2819,Z7479,Z2819,Z2819⟩⟩,⟨⟨Z341,Z4544,Z341,Z341⟩,⟨Z1471,Z5851,Z1471,Z1471⟩,⟨(R u107 Z2239 107),Z6959,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u43 Z3005 43),(R (R Z7622 u64 64) u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R (R u78 Z718 78) u94 94),(R (R Z5004 u12 12) u76 76),(R (R u78 Z718 78) u94 94),(R (R u78 Z718 78) u94 94)⟩,⟨Z1656,Z6304,Z1656,Z1656⟩,⟨(R Z2457 u16 16),(R (R Z7127 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3325,(R Z7774 u94 94),Z3325,Z3325⟩⟩,⟨⟨Z1007,Z5267,Z1007,Z1007⟩,⟨Z1886,Z6674,Z1886,Z1886⟩,⟨Z2639,(R (R Z7353 u16 16) u94 94),Z2639,Z2639⟩,Z3684⟩⟩,⟨⟨⟨Z88,(R (R Z4080 u12 12) u76 76),Z88,Z88⟩,⟨(R u90 Z1337 90),Z5728,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2081,(R Z6854 u94 94),Z2081,Z2081⟩,⟨Z2844,Z7508,Z2844,Z2844⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4632,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1518,(R Z6040 u16 16),Z1518,Z1518⟩,⟨(R Z2294 u76 76),(R Z6983 u94 94),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R Z3074 u64 64),(R Z7653 u94 94),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z758,(R (R Z5022 u12 12) u76 76),Z758,Z758⟩,⟨Z1748,Z6404,Z1748,Z1748⟩,⟨(R u113 Z2510 113),(R (R Z7172 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3488,(R (R Z7807 u64 64) u128 128),Z3488,Z3488⟩⟩,⟨⟨(R u22 Z1103 22),(R Z5358 u84 84),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z1946,Z6721,Z1946,Z1946⟩,⟨Z2671,(R (R (R Z7387 u16 16) u64 64) u128 128),Z2671,Z2671⟩,Z3760⟩⟩,⟨⟨⟨(R u8 Z154 8),(R (R Z4106 u12 12) u76 76),(R u8 Z154 8),(R u8 Z154 8)⟩,⟨Z1362,Z5755,Z1362,Z1362⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6891,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2876,Z7562,Z2876,Z2876⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z4927 u12 12) u76 76),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R Z1594 u23 23),Z6112,(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u109 Z2320 109),Z7010,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u62 (R u45 Z3111 45) 62),Z7678,(R u62 (R u45 Z3111 45) 62),(R u62 (R u45 Z3111 45) 62)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5041 u12 12) u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u43 Z1801 43),Z6474,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2526 49),(R Z7293 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3560,(R (R Z7850 u64 64) u128 128),Z3560,Z3560⟩⟩,⟨⟨(R u87 Z1177 87),(R Z5382 u84 84),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1984,(R Z6764 u16 16),Z1984,Z1984⟩,⟨(R u113 Z2718 113),Z7411,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3863,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u87 Z1199 87),Z5658,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2044,Z6802,Z2044,Z2044⟩,⟨Z2790,(R Z7454 u94 94),Z2790,Z2790⟩⟩,⟨⟨Z247,(R Z4268 u84 84),Z247,Z247⟩,⟨Z1420,Z5801,Z1420,Z1420⟩,⟨(R u107 Z2226 107),(R Z6937 u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u62 Z2952 62),(R Z7599 u94 94),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4991 u12 12) u76 76),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u87 Z1618 87),(R Z6248 u16 16),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z7073 u94 94),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R Z3236 u64 64),(R (R Z7753 u64 64) u128 128),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z995,Z5247,Z995,Z995⟩,⟨Z1866,(R (R (R Z6597 u64 64) u94 94) u128 128),Z1866,Z1866⟩,⟨(R u49 Z2588 49),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3886,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1276 u26 26),Z5697,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u8 Z2062 8),Z6826,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R u87 Z2823 87),(R (R Z7487 u64 64) u128 128),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u87 Z346 87),Z4568,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1503,Z5870,Z1503,Z1503⟩,⟨(R u43 Z2243 43),Z6965,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u107 Z3031 107),(R (R Z7629 u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R (R u78 Z722 78) u94 94),(R (R Z5008 u12 12) u76 76),(R (R u78 Z722 78) u94 94),(R (R u78 Z722 78) u94 94)⟩,⟨(R Z1672 u94 94),Z6332,(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨Z2479,(R Z7138 u94 94),Z2479,Z2479⟩,⟨Z3388,(R (R (R Z7781 u64 64) u94 94) u128 128),Z3388,Z3388⟩⟩,⟨⟨(R u22 Z1050 22),Z5278,(R u22 Z1050 22),(R u22 Z1050 22)⟩,⟨Z1890,(R (R Z6688 u64 64) u128 128),Z1890,Z1890⟩,⟨Z2647,(R (R (R Z7361 u16 16) u64 64) u128 128),Z2647,Z2647⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4087 u12 12) u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u90 Z1347 90),Z5735,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2089,(R (R Z6868 u64 64) u128 128),Z2089,Z2089⟩,⟨Z2852,Z7525,Z2852,Z2852⟩⟩,⟨⟨Z406,Z4676,Z406,Z406⟩,⟨(R u62 (R u22 Z1534 22) 62),Z6052,(R u62 (R u22 Z1534 22) 62),(R u62 (R u22 Z1534 22) 62)⟩,⟨(R u45 Z2306 45),Z6995,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3087,(R Z7657 u94 94),Z3087,Z3087⟩⟩,⟨⟨Z775,(R (R Z5026 u12 12) u76 76),Z775,Z775⟩,⟨Z1768,Z6432,Z1768,Z1768⟩,⟨(R u113 Z2514 113),(R Z7193 u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3500,(R (R Z7829 u64 64) u128 128),Z3500,Z3500⟩⟩,⟨⟨(R u22 Z1107 22),(R Z5364 u84 84),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z1959,Z6727,Z1959,Z1959⟩,⟨(R Z2678 u84 84),(R Z7393 u16 16),(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z3764⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z4110 u12 12) u76 76),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1378,Z5760,Z1378,Z1378⟩,⟨Z2178,Z6897,Z2178,Z2178⟩,⟨Z2885,(R Z7569 u94 94),Z2885,Z2885⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4931 u12 12) u76 76),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1602,(R Z6134 u94 94),Z1602,Z1602⟩,⟨(R u109 Z2324 109),Z7018,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 Z3143 109),Z7682,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u22 Z895 22),(R (R Z5046 u12 12) u76 76),(R u22 Z895 22),(R u22 Z895 22)⟩,⟨(R u107 Z1818 107),Z6486,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2532 49),(R (R Z7298 u16 16) u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3578⟩,⟨⟨(R u87 Z1181 87),(R Z5392 u84 84),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1989,(R Z6771 u16 16),Z1989,Z1989⟩,⟨(R u113 Z2726 113),Z7417,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3874,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u22 (R u8 Z1213 8) 22),Z5667,(R u22 (R u8 Z1213 8) 22),(R u22 (R u8 Z1213 8) 22)⟩,⟨Z2049,(R Z6809 u94 94),Z2049,Z2049⟩,⟨Z2808,(R Z7458 u94 94),Z2808,Z2808⟩⟩,⟨⟨(R u78 Z282 78),Z4484,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u90 Z1440 90),Z5815,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u107 Z2230 107),Z6942,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z2970 u26 26),(R (R (R Z7604 u64 64) u94 94) u128 128),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4995 u12 12) u76 76),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1627,(R Z6278 u16 16),Z1627,Z1627⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7091,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3260 u128 128),Z7764,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z999,Z5252,Z999,Z999⟩,⟨Z1875,Z6614,Z1875,Z1875⟩,⟨(R u113 Z2605 113),(R Z7335 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4060 u12 12) u76 76) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u90 Z1284 90),Z5704,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2066,Z6844,Z2066,Z2066⟩,⟨Z2830,Z7496,Z2830,Z2830⟩⟩,⟨⟨(R u8 Z357 8),Z4588,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1507,(R Z5994 u94 94),Z1507,Z1507⟩,⟨(R u43 Z2248 43),Z6972,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u107 Z3041 107),Z7639,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z741,(R (R Z5013 u12 12) u76 76),Z741,Z741⟩,⟨(R (R Z1677 u94 94) u128 128),(R (R Z6348 u64 64) u128 128),(R (R Z1677 u94 94) u128 128),(R (R Z1677 u94 94) u128 128)⟩,⟨(R Z2485 u128 128),(R (R (R Z7144 u64 64) u94 94) u128 128),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3412,(R (R (R Z7786 u64 64) u94 94) u128 128),Z3412,Z3412⟩⟩,⟨⟨(R Z1093 u86 86),Z5284,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨(R u109 Z1918 109),(R (R Z6700 u64 64) u128 128),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2651,(R (R Z7366 u16 16) u94 94),Z2651,Z2651⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4093 u12 12) u76 76),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R u90 Z1354 90) u94 94),Z5743,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R Z2099 u72 72),(R (R Z6877 u64 64) u128 128),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨(R Z2864 u64 64),(R Z7531 u94 94),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u65 Z446 65),Z4696,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1576,Z6062,Z1576,Z1576⟩,⟨(R u45 Z2310 45),(R Z7001 u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3099 u128 128),(R (R Z7666 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z813,(R (R Z5031 u12 12) u76 76),Z813,Z813⟩,⟨Z1775,(R (R Z6446 u64 64) u128 128),Z1775,Z1775⟩,⟨(R u113 Z2518 113),Z7233,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3506,Z7837,Z3506,Z3506⟩⟩,⟨⟨(R u22 Z1111 22),(R Z5373 u84 84),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z1966,Z6735,Z1966,Z1966⟩,⟨(R u49 Z2682 49),Z7398,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3773⟩⟩,⟨⟨⟨Z194,(R (R Z4118 u12 12) u76 76),Z194,Z194⟩,⟨Z1391,Z5767,Z1391,Z1391⟩,⟨Z2204,(R Z6919 u16 16),Z2204,Z2204⟩,⟨(R Z2890 u128 128),Z7574,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4936 u12 12) u76 76),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u87 Z1606 87),Z6160,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2328 109),(R (R Z7026 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 Z3151 109),(R (R Z7687 u64 64) u128 128),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z936,(R (R Z5051 u12 12) u76 76),Z936,Z936⟩,⟨(R u107 Z1830 107),(R Z6498 u94 94),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2552 113),(R Z7303 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3613⟩,⟨⟨(R u87 Z1185 87),(R Z5398 u84 84),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1993,Z6780,Z1993,Z1993⟩,⟨(R u62 (R u22 Z2749 22) 62),(R Z7425 u94 94),(R u62 (R u22 Z2749 22) 62),(R u62 (R u22 Z2749 22) 62)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3878,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u22 (R u8 Z1217 8) 22),Z5677,(R u22 (R u8 Z1217 8) 22),(R u22 (R u8 Z1217 8) 22)⟩,⟨Z2054,Z6814,Z2054,Z2054⟩,⟨Z2815,(R (R Z7473 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R u8 Z305 8),Z4504,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R (R Z1464 u76 76) u84 84),Z5831,(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u107 Z2235 107),Z6949,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u90 Z2988 90),Z7613,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u78 Z708 78),(R (R Z4999 u12 12) u76 76),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R (R Z1648 u16 16) u64 64),Z6296,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7103,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3317,(R Z7769 u94 94),Z3317,Z3317⟩⟩,⟨⟨Z1003,Z5258,Z1003,Z1003⟩,⟨Z1882,(R (R Z6650 u64 64) u128 128),Z1882,Z1882⟩,⟨(R u113 Z2617 113),(R Z7341 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4076 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1293,Z5716,Z1293,Z1293⟩,⟨Z2076,(R Z6850 u94 94),Z2076,Z2076⟩,⟨Z2834,Z7502,Z2834,Z2834⟩⟩,⟨⟨(R u8 Z365 8),Z4604,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R Z1514 u94 94),(R (R Z6025 u64 64) u128 128),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2271 107),Z6978,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3047,Z7647,Z3047,Z3047⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z5017 u12 12) u76 76),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6384,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2506 113),(R (R Z7162 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3463,(R Z7792 u94 94),Z3463,Z3463⟩⟩,⟨⟨(R u22 Z1099 22),Z5303,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨(R u109 Z1931 109),Z6713,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2662,(R Z7373 u16 16),Z2662,Z2662⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4100 u12 12) u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u90 Z1358 90) u94 94),Z5749,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6885 u16 16),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2869,Z7552,Z2869,Z2869⟩⟩,⟨⟨(R (R (R Z482 u12 12) u14 14) u26 26),Z4720,(R (R (R Z482 u12 12) u14 14) u26 26),(R (R (R Z482 u12 12) u14 14) u26 26)⟩,⟨Z1584,Z6094,Z1584,Z1584⟩,⟨(R u109 Z2314 109),(R Z7005 u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3103 u128 128),Z7673,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5036 u12 12) u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1781,Z6466,Z1781,Z1781⟩,⟨Z2522,(R Z7259 u94 94),Z2522,Z2522⟩,⟨Z3528,Z7844,Z3528,Z3528⟩⟩,⟨⟨(R u22 Z1115 22),(R Z5377 u84 84),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z1976,Z6744,Z1976,Z1976⟩,⟨(R u113 Z2708 113),Z7405,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4216,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1407,Z5773,Z1407,Z1407⟩,⟨(R u43 Z2213 43),(R Z6924 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u49 Z2902 49),(R (R Z7587 u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z618,(R (R (R Z4943 u12 12) u76 76) u84 84),Z618,Z618⟩,⟨Z1610,Z6188,Z1610,Z1610⟩,⟨(R u62 (R u45 Z2332 45) 62),Z7032,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨(R (R u62 Z3180 62) u64 64),(R (R Z7711 u64 64) u128 128),(R (R u62 Z3180 62) u64 64),(R (R u62 Z3180 62) u64 64)⟩⟩,⟨⟨(R u87 Z980 87),(R Z5198 u84 84),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1840,(R (R Z6568 u64 64) u128 128),Z1840,Z1840⟩,⟨(R u113 Z2556 113),(R Z7315 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3618⟩,⟨⟨(R u87 Z1189 87),(R Z5404 u84 84),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2006,Z6788,Z2006,Z2006⟩,⟨Z2772,Z7430,Z2772,Z2772⟩,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3859,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 Z1195 87),(R Z5416 u84 84),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2026,Z6796,Z2026,Z2026⟩,⟨(R (R Z2785 u86 86) u126 126),Z7449,(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨(R u65 Z237 65),Z4240,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1412,Z5792,Z1412,Z1412⟩,⟨(R u43 Z2223 43),Z6933,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2942,(R (R Z7596 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R (R Z4948 u12 12) u76 76) u84 84),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u87 Z1615 87),(R Z6240 u16 16),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 Z2357 109),(R Z7064 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3232 u64 64),(R Z7737 u94 94),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z992,(R Z5204 u84 84),Z992,Z992⟩,⟨Z1858,(R Z6586 u94 94),Z1858,Z1858⟩,⟨(R u49 Z2576 49),(R Z7327 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3883,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u86 86),Z5692,(R (R (R Z1253 u72 72) u84 84) u86 86),(R (R (R Z1253 u72 72) u84 84) u86 86)⟩,⟨(R u8 Z2059 8),Z6823,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨(R u87 Z2820 87),(R (R Z7482 u64 64) u128 128),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u87 Z342 87),Z4552,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1477,Z5859,Z1477,Z1477⟩,⟨(R u107 Z2240 107),Z6961,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u43 Z3009 43),Z7623,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u78 Z719 78),(R (R Z5005 u12 12) u76 76),(R u78 Z719 78),(R u78 Z719 78)⟩,⟨Z1657,(R Z6314 u94 94),Z1657,Z1657⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7128 u94 94),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3326,(R (R (R Z7775 u64 64) u94 94) u128 128),Z3326,Z3326⟩⟩,⟨⟨Z1008,Z5269,Z1008,Z1008⟩,⟨Z1887,Z6676,Z1887,Z1887⟩,⟨Z2642,(R Z7354 u16 16),Z2642,Z2642⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4082 u12 12) u76 76),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u90 Z1341 90),Z5731,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2083,(R (R (R Z6855 u64 64) u94 94) u128 128),Z2083,Z2083⟩,⟨Z2846,Z7510,Z2846,Z2846⟩⟩,⟨⟨(R u8 Z376 8),Z4636,(R u8 Z376 8),(R u8 Z376 8)⟩,⟨(R u22 Z1521 22),Z6042,(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u45 Z2299 45),(R (R Z6991 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3075 u64 64),(R Z7654 u94 94),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z772,(R (R Z5023 u12 12) u76 76),Z772,Z772⟩,⟨Z1754,Z6412,Z1754,Z1754⟩,⟨(R u113 Z2511 113),(R Z7176 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3489,(R (R Z7814 u64 64) u128 128),Z3489,Z3489⟩⟩,⟨⟨(R u22 Z1104 22),(R Z5360 u84 84),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1949,(R Z6722 u94 94),Z1949,Z1949⟩,⟨Z2675,(R Z7388 u16 16),Z2675,Z2675⟩,Z3761⟩⟩,⟨⟨⟨(R u8 Z160 8),(R (R Z4107 u12 12) u76 76),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1365,Z5756,Z1365,Z1365⟩,⟨Z2155,(R Z6892 u94 94),Z2155,Z2155⟩,⟨Z2878,(R (R Z7563 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (R Z4928 u12 12) u76 76),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1599,Z6116,Z1599,Z1599⟩,⟨(R u109 Z2321 109),Z7012,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u62 (R u45 Z3113 45) 62),Z7679,(R u62 (R u45 Z3113 45) 62),(R u62 (R u45 Z3113 45) 62)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5042 u12 12) u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u43 Z1802 43),Z6476,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2528 49),(R Z7294 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3561,(R (R Z7851 u64 64) u128 128),Z3561,Z3561⟩⟩,⟨⟨(R u87 Z1178 87),(R Z5384 u84 84),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1985,(R Z6766 u16 16),Z1985,Z1985⟩,⟨(R u113 Z2719 113),Z7413,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3866,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u87 Z1200 87),Z5659,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2046,(R (R Z6805 u64 64) u128 128),Z2046,Z2046⟩,⟨Z2793,(R Z7455 u94 94),Z2793,Z2793⟩⟩,⟨⟨(R u8 Z251 8),(R Z4280 u84 84),(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1422,Z5802,Z1422,Z1422⟩,⟨(R u107 Z2227 107),Z6938,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u62 Z2957 62),(R Z7600 u94 94),(R u62 Z2957 62),(R u62 Z2957 62)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4992 u12 12) u76 76),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1621,(R Z6256 u16 16),Z1621,Z1621⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7078,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3248,Z7755,Z3248,Z3248⟩⟩,⟨⟨Z996,Z5248,Z996,Z996⟩,⟨Z1869,(R (R (R Z6598 u64 64) u94 94) u128 128),Z1869,Z1869⟩,⟨(R u113 Z2602 113),(R Z7332 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4054 u12 12) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1279 u26 26),Z5698,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2063,(R (R Z6828 u64 64) u128 128),Z2063,Z2063⟩,⟨Z2827,(R (R Z7488 u64 64) u128 128),Z2827,Z2827⟩⟩,⟨⟨(R Z348 u72 72),Z4572,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1504,Z5972,Z1504,Z1504⟩,⟨(R u43 Z2244 43),Z6966,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u107 Z3033 107),(R (R Z7631 u64 64) u128 128),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R (R u78 Z723 78) u94 94),(R (R Z5009 u12 12) u76 76),(R (R u78 Z723 78) u94 94),(R (R u78 Z723 78) u94 94)⟩,⟨(R (R Z1673 u94 94) u128 128),Z6334,(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨(R Z2482 u128 128),(R Z7139 u94 94),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3392,(R Z7782 u94 94),Z3392,Z3392⟩⟩,⟨⟨(R Z1068 u23 23),Z5279,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u45 Z1892 45),Z6690,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2648,(R (R Z7362 u16 16) u94 94),Z2648,Z2648⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4088 u12 12) u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u90 Z1348 90),Z5737,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2092,Z6869,Z2092,Z2092⟩,⟨Z2853,Z7526,Z2853,Z2853⟩⟩,⟨⟨(R u1 Z414 1),Z4680,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1572,Z6054,Z1572,Z1572⟩,⟨(R u45 Z2307 45),Z6996,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3092,(R Z7658 u94 94),Z3092,Z3092⟩⟩,⟨⟨Z776,(R (R Z5028 u12 12) u76 76),Z776,Z776⟩,⟨Z1769,Z6434,Z1769,Z1769⟩,⟨(R u113 Z2515 113),(R (R Z7201 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3501,Z7833,Z3501,Z3501⟩⟩,⟨⟨(R u22 Z1108 22),(R Z5366 u84 84),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1962,Z6729,Z1962,Z1962⟩,⟨(R Z2679 u84 84),(R (R (R Z7394 u16 16) u64 64) u128 128),(R Z2679 u84 84),(R Z2679 u84 84)⟩,Z3765⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4111 u12 12) u76 76),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1383,Z5761,Z1383,Z1383⟩,⟨Z2201,(R (R Z6900 u64 64) u128 128),Z2201,Z2201⟩,⟨(R Z2887 u128 128),Z7570,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4932 u12 12) u76 76),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u87 Z1603 87),(R Z6136 u94 94),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 Z2325 109),(R (R Z7021 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 Z3145 109),Z7683,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z907 u26 26),(R (R Z5047 u12 12) u76 76),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u107 Z1819 107),Z6488,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2549 113),(R Z7299 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3582⟩,⟨⟨(R u87 Z1182 87),(R Z5393 u84 84),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1990,(R Z6774 u16 16),Z1990,Z1990⟩,⟨Z2731,Z7418,Z2731,Z2731⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3875,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u22 Z1214 22),Z5671,(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2050,Z6811,Z2050,Z2050⟩,⟨(R Z2809 u23 23),(R (R (R Z7460 u64 64) u94 94) u128 128),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u78 Z291 78),Z4492,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u90 Z1443 90),Z5818,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u107 Z2232 107),Z6943,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u90 Z2976 90),Z7608,(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u78 Z698 78),(R (R Z4996 u12 12) u76 76),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1630,(R Z6280 u16 16),Z1630,Z1630⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7098 u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3261 u128 128),(R (R Z7765 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z1000,Z5253,Z1000,Z1000⟩,⟨Z1876,(R (R Z6626 u64 64) u128 128),Z1876,Z1876⟩,⟨(R u113 Z2612 113),(R Z7336 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4073 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u90 Z1286 90),Z5709,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u8 Z2067 8),(R (R Z6847 u64 64) u128 128),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R u87 Z2831 87),Z7497,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u8 Z359 8),Z4589,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1509,(R Z5996 u94 94),Z1509,Z1509⟩,⟨(R u43 Z2250 43),(R Z6973 u94 94),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u107 Z3042 107),(R (R Z7642 u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z5014 u12 12) u76 76),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6352,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2486 u128 128),Z7146,(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3418,(R Z7787 u94 94),Z3418,Z3418⟩⟩,⟨⟨(R u22 Z1096 22),Z5293,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u109 Z1924 109),(R (R Z6708 u64 64) u128 128),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2652,(R (R Z7368 u16 16) u94 94),Z2652,Z2652⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4094 u12 12) u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u90 Z1355 90) u94 94),Z5744,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R Z2100 u72 72),(R (R Z6880 u64 64) u128 128),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R Z2865 u64 64),(R Z7534 u94 94),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z455,Z4700,Z455,Z455⟩,⟨Z1578,(R Z6066 u94 94),Z1578,Z1578⟩,⟨(R u45 Z2311 45),(R Z7002 u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3100 u128 128),Z7667,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u78 Z819 78),(R (R Z5032 u12 12) u76 76),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1778,(R (R Z6448 u64 64) u128 128),Z1778,Z1778⟩,⟨(R u113 Z2519 113),(R (R Z7256 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3519,(R (R Z7839 u64 64) u128 128),Z3519,Z3519⟩⟩,⟨⟨(R u22 Z1112 22),(R Z5374 u84 84),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z1967,Z6736,Z1967,Z1967⟩,⟨(R u49 Z2688 49),Z7399,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4119 u12 12) u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1392,Z5769,Z1392,Z1392⟩,⟨Z2205,(R Z6920 u16 16),Z2205,Z2205⟩,⟨(R Z2891 u128 128),Z7576,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u107 Z557 107),(R (R (R Z4940 u12 12) u76 76) u84 84),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u87 Z1607 87),(R (R Z6166 u64 64) u128 128),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨Z2329,Z7027,Z2329,Z2329⟩,⟨(R Z3153 u126 126),(R Z7701 u94 94),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R Z959 u23 23),(R (R Z5053 u12 12) u76 76),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1833,Z6518,Z1833,Z1833⟩,⟨(R u113 Z2553 113),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3614⟩,⟨⟨(R u87 Z1186 87),(R Z5399 u84 84),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1994,Z6781,Z1994,Z1994⟩,⟨(R u22 Z2750 22),Z7426,(R u22 Z2750 22),(R u22 Z2750 22)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3879,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u8 Z1218 8),Z5682,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2055,(R (R Z6817 u64 64) u128 128),Z2055,Z2055⟩,⟨Z2816,Z7474,Z2816,Z2816⟩⟩,⟨⟨(R u8 Z309 8),Z4520,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1466,Z5838,Z1466,Z1466⟩,⟨(R u107 Z2236 107),(R Z6950 u94 94),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u90 Z2992 90),(R (R Z7617 u64 64) u128 128),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u78 Z710 78),(R (R Z5001 u12 12) u76 76),(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R (R Z1649 u16 16) u64 64),Z6298,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7106 u64 64) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3319,(R Z7770 u94 94),Z3319,Z3319⟩⟩,⟨⟨Z1004,Z5259,Z1004,Z1004⟩,⟨Z1883,Z6658,Z1883,Z1883⟩,⟨Z2626,(R (R (R Z7342 u16 16) u64 64) u128 128),Z2626,Z2626⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4077 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1306,Z5721,Z1306,Z1306⟩,⟨Z2077,(R Z6851 u94 94),Z2077,Z2077⟩,⟨Z2840,(R Z7503 u94 94),Z2840,Z2840⟩⟩,⟨⟨(R u8 Z366 8),Z4608,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R Z1515 u94 94),(R (R Z6026 u64 64) u128 128),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2273 107),Z6979,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3052,Z7648,Z3052,Z3052⟩⟩,⟨⟨Z750,(R (R Z5018 u12 12) u76 76),Z750,Z750⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6386,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2507 113),Z7163,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3464,(R (R (R Z7793 u64 64) u94 94) u128 128),Z3464,Z3464⟩⟩,⟨⟨(R u22 Z1100 22),Z5306,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R u109 Z1936 109),(R Z6715 u16 16),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2665,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2665,Z2665⟩,Z3756⟩⟩,⟨⟨⟨Z139,(R (R Z4102 u12 12) u76 76),Z139,Z139⟩,⟨(R (R u90 Z1359 90) u94 94),Z5751,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6886,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2870,Z7553,Z2870,Z2870⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R (R Z4921 u12 12) u76 76) u84 84),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1585,(R (R Z6098 u64 64) u128 128),Z1585,Z1585⟩,⟨(R u109 Z2315 109),(R Z7006 u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3104 u128 128),Z7674,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5037 u12 12) u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1782,Z6468,Z1782,Z1782⟩,⟨(R u49 Z2523 49),(R (R (R Z7264 u64 64) u94 94) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3555,(R (R Z7845 u64 64) u128 128),Z3555,Z3555⟩⟩,⟨⟨(R u22 Z1118 22),(R Z5378 u84 84),(R u22 Z1118 22),(R u22 Z1118 22)⟩,⟨Z1979,(R (R Z6747 u64 64) u128 128),Z1979,Z1979⟩,⟨(R u113 Z2712 113),Z7406,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4220,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1408,Z5774,Z1408,Z1408⟩,⟨(R u43 Z2214 43),(R Z6927 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2916,(R Z7588 u94 94),Z2916,Z2916⟩⟩,⟨⟨(R u45 Z631 45),(R (R (R Z4944 u12 12) u76 76) u84 84),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1611,(R Z6198 u94 94),Z1611,Z1611⟩,⟨(R u45 Z2334 45),(R (R Z7033 u64 64) u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R u62 Z3181 62) u64 64),(R (R Z7729 u64 64) u128 128),(R (R u62 Z3181 62) u64 64),(R (R u62 Z3181 62) u64 64)⟩⟩,⟨⟨(R u87 Z981 87),(R Z5199 u84 84),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1849,(R Z6574 u94 94),Z1849,Z1849⟩,⟨(R u113 Z2557 113),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3619⟩,⟨⟨(R u87 Z1190 87),(R Z5407 u84 84),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2017,Z6789,Z2017,Z2017⟩,⟨(R Z2781 u126 126),(R (R Z7433 u64 64) u128 128),(R Z2781 u126 126),(R Z2781 u126 126)⟩,Z3847⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29541 ok29541)
