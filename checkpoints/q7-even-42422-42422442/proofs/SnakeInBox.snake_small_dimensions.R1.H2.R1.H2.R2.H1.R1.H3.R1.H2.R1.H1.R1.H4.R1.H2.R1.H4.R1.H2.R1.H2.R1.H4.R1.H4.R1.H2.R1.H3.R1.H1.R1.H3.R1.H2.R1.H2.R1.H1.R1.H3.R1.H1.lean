import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s18814 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 86871619387416) (lf 57349) (lf 57349)) (node (lf 125355869642884) (lf 1044923084413141012) (lf 125355869642884) (lf 125355869642884)) (lf 15772262603) (lf 1144045712696983758)) (node (node (lf 7379382255801213173892) (lf 123156845821996) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1417261) (lf 1098982773421408318) (lf 1417261) (lf 1417261)) (lf 102762974726248130400632900) (lf 17249050845)) (node (node (lf 88520417992845) (lf 9372081019704308629600) (lf 88520417992845) (lf 88520417992845)) (node (lf 1107989974287270038) (lf 8707691961886615994416) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 1728667) (lf 3522847)) (node (node (lf 101715094446217) (lf 8560027915313891016712) (lf 101715094446217) (lf 101715094446217)) (lf 175926223028280) (lf 15906676901) (lf 3162467))) (node (node (node (lf 2483134469) (lf 105563317338136) (lf 2483134469) (lf 2483134469)) (node (lf 22542605918217) (lf 792723705108496420) (lf 22542605918217) (lf 22542605918217)) (lf 114912724033677) (lf 1135041812513980628)) (node (node (lf 13624500363) (lf 138550948364346) (lf 13624500363) (lf 13624500363)) (node (lf 11879686309) (lf 8560036937906308562980) (lf 11879686309) (lf 11879686309)) (lf 581655) (lf 141304359002337)) (node (node (lf 7674566190327676371080) (lf 130852622024799) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 11585104751532957909018) (lf 1153049061915164752) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 15101305045) (lf 3244337)) (node (node (lf 12550660251) (lf 8560117987306438590472) (lf 12550660251) (lf 12550660251)) (lf 46734412161093) (lf 1908841) (lf 3375481))) (node (node (node (lf 2617368583) (lf 1294366) (lf 2617368583) (lf 2617368583)) (node (lf 57727649128457) (lf 1062940782262845478) (lf 57727649128457) (lf 57727649128457)) (lf 131405532717199) (lf 1693418338862825560)) (node (node (lf 918813498284261508) (lf 116562057658446) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16040386703) (lf 7010591500505180471332) (lf 16040386703) (lf 16040386703)) (lf 6510288981) (lf 3211529)) (node (node (lf 117108257235077) (lf 1062965521945559082) (lf 117108257235077) (lf 117108257235077)) (lf 16913006778) (lf 1585320401457348696) (lf 3547567)) (node (node (lf 8191075032088930599054) (lf 1071944681640542220) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 1630279) (lf 16846266603) (lf 3408255))) (node (node (node (lf 79791760605869319544422404) (lf 123156577386536) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 128104984289417) (lf 936845490254381104) (lf 128104984289417) (lf 128104984289417)) (lf 123709085573325) (lf 17114816747)) (node (node (lf 7600770206283894702214) (lf 112162668904506) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12953460905) (lf 8707655929791062081578) (lf 12953460905) (lf 12953460905)) (lf 761931) (lf 3227925)) (node (node (lf 1253527) (lf 720654014831771656) (lf 1253527) (lf 1253527)) (lf 17114341567) (lf 133056612319460) (lf 3244369)) (node (node (lf 1008894837821472912) (lf 8707655913298387664908) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 99135754527527676485877768) (lf 1135037413930598604) (lf 109960827043856)))) (node (node (node (node (lf 1138821) (lf 94568200896536) (lf 1138821) (lf 1138821)) (node (lf 1324114368224616454) (lf 140748226986004) (lf 1324114368224616454) (lf 1324114368224616454)) (lf 59928551710733) (lf 16443662515)) (node (node (lf 1138699) (lf 7527172396562072010796) (lf 1138699) (lf 1138699)) (node (lf 24741897609229) (lf 1098986071956291652) (lf 24741897609229) (lf 24741897609229)) (lf 9003002018649834406084) (lf 9445872513900345131228)) (node (node (lf 114909770817679) (lf 950360685840629772) (lf 114909770817679) (lf 114909770817679)) (node (lf 1515577) (lf 1153029268558086192) (lf 1515577) (lf 1515577)) (lf 9224371956932425629850) (lf 3309861)) (node (node (lf 6789122479188201341064) (lf 6789149491433807593480) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12953575609) (lf 7449944167) (lf 3211625))) (node (node (node (lf 10000343173) (lf 139648178307096) (lf 10000343173) (lf 10000343173)) (node (lf 57727649128487) (lf 882795697656070180) (lf 57727649128487) (lf 57727649128487)) (lf 130305886822541) (lf 1135041812513980628)) (node (node (lf 1140957189) (lf 1572928) (lf 1140957189) (lf 1140957189)) (node (lf 130303739076749) (lf 6789167521225479897124) (lf 130303739076749) (lf 130303739076749)) (lf 1827033) (lf 141304291885280)) (node (node (lf 3422724115) (lf 950363985986175012) (lf 3422724115) (lf 3422724115)) (lf 12819325099) (lf 16980353237) (lf 3277113)) (node (node (lf 156132396138508) (lf 720657313635139596) (lf 156132396138508) (lf 156132396138508)) (lf 11953940565911115702276) (lf 13282128667113555558440) (lf 3473785))) (node (node (node (lf 13355786375) (lf 9371783745845017919518) (lf 13355786375) (lf 13355786375)) (node (lf 101716705222823) (lf 801734202898137130) (lf 101716705222823) (lf 101716705222823)) (lf 1712209) (lf 1693417238545760312)) (node (node (lf 1171471) (lf 123159530176596) (lf 1171471) (lf 1171471)) (node (lf 1071961176731369614) (lf 1153049058962374692) (lf 1071961176731369614) (lf 1071961176731369614)) (lf 6510288969) (lf 3178765)) (node (node (lf 954846693886673028) (lf 950363986791481392) (lf 954846693886673028) (lf 954846693886673028)) (lf 35738356244511) (lf 9445746397716005191888) (lf 3260741)) (node (node (lf 8191210140077751713934) (lf 6493992581253686394892) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 15503794375) (lf 16040943819) (lf 3539327))) (node (node (node (lf 110510650499207) (lf 102265856147496) (lf 110510650499207) (lf 110510650499207)) (node (lf 8560118009301034123400) (lf 1098975076840013872) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 123709085556881) (lf 9372081034555501134010)) (node (node (lf 26939175854089) (lf 123157785346106) (lf 26939175854089) (lf 26939175854089)) (node (lf 864788446778294416) (lf 8707691958588081111082) (lf 864788446778294416) (lf 864788446778294416)) (lf 679963) (lf 3490073)) (node (node (lf 1302679) (lf 765699906710355976) (lf 1302679) (lf 1302679)) (lf 1564859) (lf 7852630117) (lf 3490133)) (node (node (lf 1351717) (lf 8560172032700990390284) (lf 1351717) (lf 1351717)) (lf 114912455614601) (lf 9298226494919463764140) (lf 1179664)))) (node (node (node (node (lf 1204363) (lf 105563317338136) (lf 1204363) (lf 1204363)) (node (lf 11342766215) (lf 8707655917696434176020) (lf 11342766215) (lf 11342766215)) (lf 59928551661581) (lf 8389566579)) (node (node (lf 9597722763) (lf 123156845821996) (lf 9597722763) (lf 9597722763)) (node (lf 59926672416805) (lf 140753058922600) (lf 59926672416805) (lf 59926672416805)) (lf 9003002017000365523092) (lf 14093884496544365527102)) (node (node (lf 97317584773261) (lf 116009483894820) (lf 97317584773261) (lf 97317584773261)) (node (lf 1405158271937216536) (lf 1153051258790969392) (lf 1405158271937216536) (lf 1405158271937216536)) (lf 8389402717) (lf 3227943)) (node (node (lf 7969822190145161576584) (lf 6789167505832317108232) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12953526433) (lf 16040927463) (lf 3309933))) (node (node (node (lf 11074117765) (lf 7527046288075924013086) (lf 11074117765) (lf 11074117765)) (node (lf 31339370061861) (lf 1071946882005975076) (lf 31339370061861) (lf 31339370061861)) (lf 8707854109071898132620) (lf 1040503)) (node (node (lf 5167751181) (lf 123158724870216) (lf 5167751181) (lf 5167751181)) (node (lf 16040468651) (lf 6567833613938326896676) (lf 16040468651) (lf 16040468651)) (lf 1728711) (lf 141304157438144)) (node (node (lf 7748434236364146507923) (lf 950352991003951142) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12550758555) (lf 1040479) (lf 3162431)) (node (node (lf 156136825323532) (lf 765699906978791436) (lf 156136825323532) (lf 156136825323532)) (lf 117111478853765) (lf 1049465172316979368) (lf 3219847))) (node (node (node (lf 1122313) (lf 9298167906335885885470) (lf 1122313) (lf 1122313)) (node (lf 101716705222821) (lf 1044928582776586282) (lf 101716705222821) (lf 101716705222821)) (lf 53331750412361) (lf 8389615723)) (node (node (lf 9731956871) (lf 1835104) (lf 9731956871) (lf 9731956871)) (node (lf 26941055115281) (lf 8560081975002093977638) (lf 26941055115281) (lf 26941055115281)) (lf 5973286937) (lf 3293455)) (node (node (lf 1677910035) (lf 140751649833016) (lf 1677910035) (lf 1677910035)) (lf 1432179870104240158) (lf 942183) (lf 3457353)) (node (node (lf 106113677910161) (lf 1153011673955860492) (lf 106113677910161) (lf 106113677910161)) (lf 1646665) (lf 9224444023324234301610) (lf 86871082516496))) (node (node (node (lf 92919001325701) (lf 113260972589096) (lf 92919001325701) (lf 92919001325701)) (node (lf 1342130966025822218) (lf 1044936279357980728) (lf 1342130966025822218) (lf 1342130966025822218)) (lf 1008921229322158224) (lf 1711436586065756252)) (node (node (lf 44533509398537) (lf 7822338331533634011208) (lf 44533509398537) (lf 44533509398537)) (node (lf 1378164162030886930) (lf 9003056036550084984874) (lf 1378164162030886930) (lf 1378164162030886930)) (lf 104576584825608356753915930) (lf 3473693)) (node (node (lf 31337759285257) (lf 1044923083607834632) (lf 31337759285257) (lf 31337759285257)) (lf 17114325179) (lf 7852564517) (lf 3473755)) (node (node (lf 1315106069458231300) (lf 738678309348737038) (lf 1315106069458231300) (lf 1315106069458231300)) (lf 128106595131529) (lf 69826438291535) (lf 7822320286348798918672)))) (node (node (node (node (lf 1409359877) (lf 123155503644696) (lf 1409359877) (lf 1409359877)) (node (lf 15503515783) (lf 1153049057888632852) (lf 15503515783) (lf 15503515783)) (lf 114912724082885) (lf 7852564565)) (node (node (lf 10403045515) (lf 113262180548666) (lf 10403045515) (lf 10403045515)) (node (lf 11611234469) (lf 140753461575790) (lf 11611234469) (lf 11611234469)) (lf 974931) (lf 9445881521099733975230)) (node (node (lf 114909770817673) (lf 116010289201200) (lf 114909770817673) (lf 114909770817673)) (node (lf 106115288604825) (lf 1153035866164822072) (lf 106115288604825) (lf 106115288604825)) (lf 761941) (lf 3244331)) (node (node (lf 483355) (lf 7231916385199915925512) (lf 483355) (lf 483355)) (lf 17248559265) (lf 16040911047) (lf 3342703))) (node (node (node (lf 13221798021) (lf 105563719991326) (lf 13221798021) (lf 13221798021)) (node (lf 57728185999397) (lf 792724804620124198) (lf 57728185999397) (lf 57728185999397)) (lf 100948774286038799349235726) (lf 17114783975)) (node (node (lf 112711552835723) (lf 123158993305676) (lf 112711552835723) (lf 112711552835723)) (node (lf 16040468623) (lf 8707655926492527198244) (lf 16040468623) (lf 16040468623)) (lf 1630359) (lf 3252619)) (node (node (lf 5704458261) (lf 950363986388828202) (lf 5704458261) (lf 5704458261)) (lf 16980123835) (lf 2089183) (lf 3408193)) (node (node (lf 10551960982613777399822) (lf 882793497290637324) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 954875284611965060) (lf 7315742795) (lf 3506557))) (node (node (node (lf 40134926082057) (lf 102265856147496) (lf 40134926082057) (lf 40134926082057)) (node (lf 128105521160357) (lf 140748898172970) (lf 128105521160357) (lf 128105521160357)) (lf 44535388905489) (lf 16980599027)) (node (node (lf 10671480971) (lf 2080894) (lf 10671480971) (lf 10671480971)) (node (lf 1369121227708629008) (lf 6567833617236861780010) (lf 1369121227708629008) (lf 1369121227708629008)) (lf 14564368537) (lf 3440913)) (node (node (lf 2080563207) (lf 6051162634893771505672) (lf 2080563207) (lf 2080563207)) (lf 106115691405471) (lf 1990885) (lf 3408207)) (node (node (lf 123705863905425) (lf 8707628891700623392780) (lf 123705863905425) (lf 123705863905425)) (lf 57729259970569) (lf 13429720636300764741676) (lf 94567664025616))) (node (node (node (lf 110511187435657) (lf 102266124582956) (lf 110511187435657) (lf 110511187435657)) (node (lf 15772000427) (lf 140749837697080) (lf 15772000427) (lf 15772000427)) (lf 1990867) (lf 16980599029)) (node (node (lf 10035389090457605750796) (lf 139651399532616) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 133053390676114) (lf 7010591507102250238000) (lf 133053390676114) (lf 133053390676114)) (lf 2056413) (lf 3408159)) (node (node (lf 10330573028832560988168) (lf 6125057697579801018376) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 17114325151) (lf 15638241477) (lf 3440993)) (node (node (lf 94569275629700) (lf 747685509006147604) (lf 94569275629700) (lf 94569275629700)) (lf 8560262138234951729288) (lf 17114718443) (lf 116557896908816))))) (node (node (node (node (node (lf 90119) (lf 92369177608216) (lf 90119) (lf 90119)) (node (lf 1368103) (lf 1062937482922655764) (lf 1368103) (lf 1368103)) (lf 13758980235) (lf 1990771)) (node (node (lf 7379454313395251101828) (lf 1409068) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 26941055131685) (lf 140750240350270) (lf 26941055131685) (lf 26941055131685)) (lf 102762089264516544363790356) (lf 16980549869)) (node (node (lf 97316511015053) (lf 139654889193596) (lf 97316511015053) (lf 97316511015053)) (node (lf 1107986675349635222) (lf 1153022671488221232) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 2056395) (lf 3178789)) (node (node (lf 119307280490633) (lf 8707601867903835865096) (lf 119307280490633) (lf 119307280490633)) (lf 175926223028272) (lf 16443547845) (lf 3228003))) (node (node (node (lf 2483200005) (lf 7822320290746845429784) (lf 2483200005) (lf 2483200005)) (node (lf 57727112241189) (lf 801730904363253796) (lf 57727112241189) (lf 57727112241189)) (lf 121510062301325) (lf 138554908754148)) (node (node (lf 7453250302387237781643) (lf 139650460008506) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11879686285) (lf 1153012775078117412) (lf 11879686285) (lf 11879686285)) (lf 974871) (lf 141304359002305)) (node (node (lf 7674638247921714299016) (lf 134154579869812) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 11585104751532957843482) (lf 1153051260938453072) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 15101305037) (lf 3162419)) (node (node (lf 12550627475) (lf 1153022668803866632) (lf 12550627475) (lf 12550627475)) (lf 11953940565911115726917) (lf 7047274569) (lf 3408249))) (node (node (node (lf 9597689991) (lf 138549069316126) (lf 9597689991) (lf 9597689991)) (node (lf 97318121824421) (lf 1071947981517602854) (lf 97318121824421) (lf 97318121824421)) (lf 8191291231262545068174) (lf 1693418338862825528)) (node (node (lf 918828891648401546) (lf 1687630) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16040583311) (lf 8560118002699601379364) (lf 16040583311) (lf 16040583311)) (lf 5973385289) (lf 3227913)) (node (node (lf 83572884127876) (lf 1071972721200316458) (lf 83572884127876) (lf 83572884127876)) (lf 16912957612) (lf 1585320401457348688) (lf 3178821)) (node (node (lf 8191210140627843104918) (lf 1098966279404814348) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 5302198343) (lf 15906726091) (lf 3441023))) (node (node (node (lf 79791760605869320014209030) (lf 1376296) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 6789194545579406164104) (lf 1044931881311469616) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 123709085573321) (lf 17114816699)) (node (node (lf 1187857) (lf 9298077849736501100602) (lf 1187857) (lf 1187857)) (node (lf 11879653521) (lf 9002803834970951778346) (lf 11879653521) (lf 11879653521)) (lf 1007709) (lf 3375385)) (node (node (lf 10671546515) (lf 6493920521460625080328) (lf 10671546515) (lf 10671546515)) (lf 12953575583) (lf 7315726437) (lf 3375445)) (node (node (lf 1008911880453079192) (lf 1153018271025725452) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 99135754527527676485861384) (lf 1135037413930598572) (lf 112159850332176)))) (node (node (node (node (lf 1204357) (lf 7379472332187444281368) (lf 1204357) (lf 1204357)) (node (lf 1324114368224616454) (lf 6789167512429386874900) (lf 1324114368224616454) (lf 1324114368224616454)) (lf 59928820162629) (lf 16846315699)) (node (node (lf 1006739467) (lf 109962706092076) (lf 1006739467) (lf 1006739467)) (node (lf 59926403964965) (lf 1098992669026058320) (lf 59926403964965) (lf 59926403964965)) (lf 8117540287063797563540) (lf 2089087)) (node (node (lf 88520417976457) (lf 1004403881369075724) (lf 88520417976457) (lf 88520417976457)) (node (lf 4362543145) (lf 9003056039848619868208) (lf 4362543145) (lf 4362543145)) (lf 1810525) (lf 3326245)) (node (node (lf 7969714099905612644488) (lf 8560036922513145774088) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12953575585) (lf 7047274535) (lf 3309929))) (node (node (node (lf 11074084997) (lf 92369580261406) (lf 11074084997) (lf 11074084997)) (node (lf 31338833174537) (lf 936838893184614436) (lf 31338833174537) (lf 31338833174537)) (lf 130306960629901) (lf 138554908639444)) (node (node (lf 3020038157) (lf 112163608428616) (lf 3020038157) (lf 3020038157)) (node (lf 15906218125) (lf 7010528450110397169700) (lf 15906218125) (lf 15906218125)) (lf 1777863) (lf 141304291885248)) (node (node (lf 10403094675) (lf 1004407181514620964) (lf 10403094675) (lf 10403094675)) (lf 12550824107) (lf 16980353229) (lf 3359035)) (node (node (lf 1279072873453092876) (lf 1153002877862707212) (lf 1279072873453092876) (lf 1279072873453092876)) (lf 117111747322053) (lf 128108541542600) (lf 3506553))) (node (node (node (lf 11208351879) (lf 105563719991326) (lf 11208351879) (lf 11208351879)) (node (lf 97318121824393) (lf 828755800662409258) (lf 97318121824393) (lf 97318121824393)) (lf 44535523156041) (lf 2056315)) (node (node (lf 43432789811215) (lf 1736788) (lf 43432789811215) (lf 43432789811215)) (node (lf 1071961176731336846) (lf 1153051257985663012) (lf 1071961176731336846) (lf 1071961176731336846)) (lf 794713) (lf 3244301)) (node (node (lf 116558232961156) (lf 1004407182319927344) (lf 116558232961156) (lf 116558232961156)) (lf 69823350956091) (lf 8302034753247350751392) (lf 3293509)) (node (node (lf 88521357598865) (lf 6789140486433576091660) (lf 88521357598865) (lf 88521357598865)) (lf 13490512007) (lf 16040943787) (lf 83572547584016))) (node (node (node (lf 92919001325703) (lf 7600959370658021179432) (lf 92919001325703) (lf 92919001325703)) (node (lf 8560118009301034107016) (lf 140749300826160) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 123709085524113) (lf 2072701)) (node (node (lf 44531361898505) (lf 9298167921729048674362) (lf 44531361898505) (lf 44531361898505)) (node (lf 1466419) (lf 1153022671085568042) (lf 1466419) (lf 1466419)) (lf 1007691) (lf 3375389)) (node (node (lf 1237127) (lf 792721504474628104) (lf 1237127) (lf 1237127)) (lf 12819325087) (lf 7315693637) (lf 3424599)) (node (node (lf 24741763391493) (lf 1153029266142167052) (lf 24741763391493) (lf 24741763391493)) (lf 128107132035269) (lf 1135037413527748780) (lf 138548129792016)))) (node (node (node (node (lf 80273610948740) (lf 109961363914776) (lf 80273610948740) (lf 80273610948740)) (node (lf 15503532199) (lf 1153018271562596372) (lf 15503532199) (lf 15503532199)) (lf 100344827939109294114947140) (lf 7852679253)) (node (node (lf 10403029131) (lf 138550008840236) (lf 10403029131) (lf 10403029131)) (node (lf 59926672416781) (lf 1071986464424575084) (lf 59926672416781) (lf 59926672416781)) (lf 974937) (lf 14093884494345342271550)) (node (node (lf 114909770817677) (lf 122606553661476) (lf 114909770817677) (lf 114909770817677)) (node (lf 12953526441) (lf 1153055656837546032) (lf 12953526441) (lf 12953526441)) (lf 794717) (lf 3326247)) (node (node (lf 7969822190145161560200) (lf 6567833598545164107784) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 17248559289) (lf 16577798375) (lf 3342701))) (node (node (node (lf 13221601413) (lf 8264916051025648255006) (lf 13221601413) (lf 13221601413)) (node (lf 26940786647049) (lf 1098968479770247204) (lf 26940786647049) (lf 26940786647049)) (lf 8707854107422429315212) (lf 974951)) (node (node (lf 81000834017446539126980612) (lf 1638472) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819243175) (lf 6789194542823244169252) (lf 12819243175) (lf 12819243175)) (lf 2023635) (lf 3187075)) (node (node (lf 1220629) (lf 950356289807319082) (lf 1220629) (lf 1220629)) (lf 16845856939) (lf 778271) (lf 3326271)) (node (node (lf 1302559) (lf 792721504743063564) (lf 1302559) (lf 1302559)) (lf 125908377247941) (lf 128108541313192) (lf 3375485))) (node (node (node (lf 22541666230281) (lf 138549069316126) (lf 22541666230281) (lf 22541666230281)) (node (lf 97318121808009) (lf 1062942981286101034) (lf 97318121808009) (lf 97318121808009)) (lf 44535523123217) (lf 8389615675)) (node (node (lf 113809185431687) (lf 138553498501216) (lf 113809185431687) (lf 113809185431687)) (node (lf 35737416605713) (lf 1153018272770555942) (lf 35737416605713) (lf 35737416605713)) (lf 729113) (lf 3326223)) (node (node (lf 2080579607) (lf 140752455139384) (lf 2080579607) (lf 2080579607)) (lf 1432213955031851038) (lf 1594336947366314084) (lf 3391821)) (node (node (lf 123705863954577) (lf 6494019602851450667020) (lf 123705863954577) (lf 123705863954577)) (lf 57729259986953) (lf 1941613) (lf 92368640737296))) (node (node (node (lf 110511187370117) (lf 116559507521576) (lf 110511187370117) (lf 110511187370117)) (node (lf 1342130966965346314) (lf 1062950677867495480) (lf 1342130966965346314) (lf 1342130966965346314)) (lf 1008921229187940496) (lf 1711436586065690716)) (node (node (lf 10035244958226898321416) (lf 112163608428616) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 12550824083) (lf 9003074050948594499626) (lf 12550824083) (lf 12550824083)) (lf 1827037) (lf 3490077)) (node (node (lf 10330428896601853558792) (lf 1062937482117349384) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 140200551866527) (lf 6778560549) (lf 3318163)) (node (node (lf 1315106069726666756) (lf 765699907113009166) (lf 1315106069726666756) (lf 1315106069726666756)) (lf 128107132035209) (lf 1648386740300103782) (lf 109960827043856)))) (node (node (node (node (lf 2483101701) (lf 1245208) (lf 2483101701) (lf 2483101701)) (node (lf 1384489) (lf 1153055654958497812) (lf 1384489) (lf 1384489)) (lf 114912724082829) (lf 13724936101522781798484)) (node (node (lf 11476787339) (lf 116560715481146) (lf 11476787339) (lf 11476787339)) (node (lf 11611234445) (lf 140753864228980) (lf 11611234445) (lf 11611234445)) (lf 679959) (lf 9445881521099197104318)) (node (node (lf 114910844559497) (lf 122607358967856) (lf 114910844559497) (lf 114910844559497)) (node (lf 105565532782744) (lf 1153051259327840312) (lf 105565532782744) (lf 105565532782744)) (lf 8389369933) (lf 3309867)) (node (node (lf 3959676955) (lf 8560081958509419560968) (lf 3959676955) (lf 3959676955)) (lf 106115288670369) (lf 16040911015) (lf 3482023))) (node (node (node (lf 7231862348606289805445) (lf 109961766567966) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57727112224777) (lf 828753601639153702) (lf 57727112224777) (lf 57727112224777)) (lf 100949364644900102929465358) (lf 2089207)) (node (node (lf 112709673787525) (lf 1671244) (lf 112709673787525) (lf 112709673787525)) (node (lf 11476983951) (lf 1153018272636338212) (lf 11476983951) (lf 11476983951)) (lf 2023575) (lf 3326211)) (node (node (lf 5704425477) (lf 950367284923760682) (lf 5704425477) (lf 5704425477)) (lf 16980074669) (lf 1826975) (lf 3440961)) (node (node (lf 10551960982613777367054) (lf 936836692819181580) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 1026932878649892996) (lf 7315742763) (lf 3539325))) (node (node (node (lf 79790579942186610048679940) (lf 112161460944936) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128104447385737) (lf 828759099197292592) (lf 128104447385737) (lf 128104447385737)) (lf 53331750395921) (lf 16980599019)) (node (node (lf 10671480967) (lf 139654889193596) (lf 10671480967) (lf 10671480967)) (node (lf 11879686313) (lf 6789194546121779052586) (lf 11879686313) (lf 11879686313)) (lf 15101272265) (lf 3457297)) (node (node (lf 10268893331) (lf 7674476113383164837896) (lf 10268893331) (lf 10268893331)) (lf 140200686117051) (lf 1925351) (lf 3440975)) (node (node (lf 123708011454617) (lf 1153014972490792972) (lf 123708011454617) (lf 123708011454617)) (lf 57729796874249) (lf 130307900154029) (lf 7379472327789397770256))) (node (node (node (lf 110512261177481) (lf 112161729380396) (lf 110512261177481) (lf 110512261177481)) (node (lf 12550758539) (lf 1044939577892864062) (lf 12550758539) (lf 12550758539)) (lf 1728659) (lf 16980599021)) (node (node (lf 10035389090457605750792) (lf 116561923440716) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 12416606375) (lf 7231952435987167510576) (lf 12416606375) (lf 12416606375)) (lf 1810587) (lf 3440927)) (node (node (lf 10330573028832560971784) (lf 6493992579054663139336) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 17114325151) (lf 15638241445) (lf 3490145)) (node (node (lf 125355869667493) (lf 765699907515662356) (lf 125355869667493) (lf 125355869667493)) (lf 8560262142083443753096) (lf 140203773452495) (lf 138548129792016))))) (node (node (node (node (node (lf 1161938600137375748) (lf 7822176175558769311768) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 161630893957126) (lf 1071944682177413140) (lf 161630893957126) (lf 161630893957126)) (lf 1053955576194228362) (lf 7852679219)) (node (node (lf 7379454317793767399558) (lf 139649520484396) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 26941055131661) (lf 1044942876427747396) (lf 26941055131661) (lf 26941055131661)) (lf 102762974726248130400632852) (lf 16980549853)) (node (node (lf 88520417992841) (lf 950352988990685192) (lf 88520417992841) (lf 88520417992841)) (node (lf 1107989974287171734) (lf 8707718983484380266544) (lf 1107989974287171734) (lf 1107989974287171734)) (lf 1663131) (lf 3195173)) (node (node (lf 101715631349897) (lf 1153011673687425032) (lf 101715631349897) (lf 101715631349897)) (lf 1441187619047669808) (lf 16443547813) (lf 3309923))) (node (node (node (lf 4630683653) (lf 123155503644696) (lf 4630683653) (lf 4630683653)) (node (lf 31339370061863) (lf 828752502127525924) (lf 31339370061863) (lf 31339370061863)) (lf 130306155323533) (lf 138554908754132)) (node (node (lf 1155085) (lf 116561118134336) (lf 1155085) (lf 1155085)) (node (lf 15906250925) (lf 6494019616045590200356) (lf 15906250925) (lf 15906250925)) (lf 103367511432038938879508502) (lf 141304358772929)) (node (node (lf 1204243) (lf 134155385176180) (lf 1204243) (lf 1204243)) (node (lf 11585104749883086422042) (lf 9003074085033454960744) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 16980386013) (lf 3195187)) (node (node (lf 12550627467) (lf 8707718961494147710984) (lf 12550627467) (lf 12550627467)) (lf 11953940561512800755716) (lf 7047258185) (lf 3424633))) (node (node (node (lf 10134560903) (lf 139648580960286) (lf 10134560903) (lf 10134560903)) (node (lf 101716168335525) (lf 1098969579281874982) (lf 101716168335525) (lf 101716168335525)) (lf 8781650092566125297806) (lf 1693418338862694456)) (node (node (lf 918828891447050372) (lf 138552290541646) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 855780697633505422) (lf 1153022670682914852) (lf 855780697633505422) (lf 855780697633505422)) (lf 729173) (lf 3293449)) (node (node (lf 954846693886673028) (lf 1098994318964588586) (lf 954846693886673028) (lf 954846693886673028)) (lf 16913006764) (lf 1585320401457315920) (lf 3195205)) (node (node (lf 8191210140627843104910) (lf 140748226920460) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 6912811079) (lf 15906726059) (lf 3473791))) (node (node (node (lf 79791760605869320014209028) (lf 138549740404776) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 8560118009301034123428) (lf 1062946279820984368) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 123709085573265) (lf 16846315707)) (node (node (lf 9346855575561) (lf 113262180548666) (lf 9346855575561) (lf 9346855575561)) (node (lf 12953460881) (lf 1153018273038991402) (lf 12953460881) (lf 12953460881)) (lf 761883) (lf 3408153)) (node (node (lf 1237139) (lf 738678308946083848) (lf 1237139) (lf 1237139)) (lf 17114341567) (lf 7047258181) (lf 3391829)) (node (node (lf 1008911880453079184) (lf 8707691942095406694412) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 128106595147973) (lf 1067481769849749676) (lf 113259361976336)))) (node (node (node (node (lf 1138823) (lf 8264916047727113371672) (lf 1138823) (lf 1138823)) (node (lf 161635054706694) (lf 6789194534027151147028) (lf 161635054706694) (lf 161635054706694)) (lf 44535388872717) (lf 9224480056519836713138)) (node (node (lf 2885787659) (lf 7822338316140471222316) (lf 2885787659) (lf 2885787659)) (node (lf 59926403964941) (lf 1062977066146562152) (lf 59926403964941) (lf 59926403964941)) (lf 9003002018649834406036) (lf 14093884496544902529118)) (node (node (lf 97316510998665) (lf 950352989393338382) (lf 97316510998665) (lf 97316510998665)) (node (lf 4362543129) (lf 1153049059767681072) (lf 4362543129) (lf 4362543129)) (lf 6510321749) (lf 3162407)) (node (node (lf 7969822190145161576596) (lf 1153012773199069192) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 17248559295) (lf 7449927719) (lf 3342697))) (node (node (node (lf 13221568645) (lf 92369580261406) (lf 13221568645) (lf 13221568645)) (node (lf 57728185999399) (lf 1044925284241702948) (lf 57728185999399) (lf 57728185999399)) (lf 8707854109071898132676) (lf 2023543)) (node (node (lf 5167521805) (lf 113263120072776) (lf 5167521805) (lf 5167521805)) (node (lf 8707655931444491223180) (lf 8707628904894762926116) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 2023641) (lf 1157564759124213952)) (node (node (lf 12013707411) (lf 140751649669156) (lf 12013707411) (lf 12013707411)) (lf 12550824091) (lf 794719) (lf 3391803)) (node (node (lf 156136825372692) (lf 738678309214519308) (lf 156136825372692) (lf 156136825372692)) (lf 112713432342661) (lf 128108541542568) (lf 3539321))) (node (node (node (lf 13355835527) (lf 109961766567966) (lf 13355835527) (lf 13355835527)) (node (lf 128104984289447) (lf 882798996190953514) (lf 128104984289447) (lf 128104984289447)) (lf 53331750412365) (lf 8523849851)) (node (node (lf 9961593089371192508422) (lf 138552693194836) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1450033) (lf 6789194543922755797030) (lf 1450033) (lf 1450033)) (lf 6510288921) (lf 3293453)) (node (node (lf 116558434312324) (lf 140751649767472) (lf 116558434312324) (lf 116558434312324)) (lf 69823350956063) (lf 9445746397716005191840) (lf 3342661)) (node (node (lf 106113677910169) (lf 7010501415318493364236) (lf 106113677910169) (lf 106113677910169)) (lf 13893165191) (lf 16846250155) (lf 7526956208386795044880))) (node (node (node (lf 84122371432581) (lf 7822320299542938452008) (lf 84122371432581) (lf 84122371432581)) (node (lf 1400875) (lf 1044932980823097394) (lf 1400875) (lf 1400875)) (lf 941365585509941392) (lf 68727732084845)) (node (node (lf 26939175837705) (lf 138550948364346) (lf 26939175837705) (lf 26939175837705)) (node (lf 168229171781650) (lf 8707718980185845383210) (lf 168229171781650) (lf 168229171781650)) (lf 614427) (lf 3391773)) (node (node (lf 1253401) (lf 828750301493657608) (lf 1253401) (lf 1253401)) (lf 17114325179) (lf 7315693605) (lf 3359067)) (node (node (lf 1315075283132653572) (lf 1153035863212032012) (lf 1315075283132653572) (lf 1315075283132653572)) (lf 114912455598217) (lf 1957999) (lf 139647641436176)))) (node (node (node (node (lf 1089541) (lf 113259898847256) (lf 1089541) (lf 1089541)) (node (lf 1368199) (lf 8707691946493453205524) (lf 1368199) (lf 1368199)) (lf 100344237589254090412032012) (lf 8389566565)) (node (node (lf 11476770955) (lf 109963645616186) (lf 11476770955) (lf 11476770955)) (node (lf 59926403915789) (lf 1099008062188847212) (lf 59926403915789) (lf 59926403915789)) (lf 729111) (lf 115457101795695841518534718)) (node (node (lf 114910844559501) (lf 116009886548010) (lf 114910844559501) (lf 114910844559501)) (node (lf 12953526425) (lf 1153051258925187122) (lf 12953526425) (lf 12953526425)) (lf 6241820749) (lf 3162411)) (node (node (lf 1269787) (lf 6789194527430081380360) (lf 1269787) (lf 1269787)) (lf 12953460897) (lf 15638257863) (lf 3162479))) (node (node (node (lf 11074183301) (lf 94568603549726) (lf 11074183301) (lf 11074183301)) (node (lf 57727649128485) (lf 140748495519780) (lf 57727649128485) (lf 57727649128485)) (lf 61028331806735) (lf 17114783987)) (node (node (lf 95117487743115) (lf 138551887888456) (lf 95117487743115) (lf 95117487743115)) (node (lf 11879637135) (lf 7010555471708161441828) (lf 11879637135) (lf 11879637135)) (lf 1728663) (lf 3195139)) (node (node (lf 1677893651) (lf 950360687853895722) (lf 1677893651) (lf 1677893651)) (lf 9224227823600260169882) (lf 1843423) (lf 3350935)) (node (node (lf 10551960965571011592206) (lf 828750301762093068) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 117111747289221) (lf 128108407095464) (lf 3391869))) (node (node (node (lf 40133852274697) (lf 139648580960286) (lf 40133852274697) (lf 40133852274697)) (node (lf 128104984289445) (lf 1071950180540858410) (lf 128104984289445) (lf 128104984289445)) (lf 53331750412305) (lf 8523833403)) (node (node (lf 10671497359) (lf 139653010145376) (lf 10671497359) (lf 10671497359)) (node (lf 35737416572945) (lf 8560118003799113007142) (lf 35737416572945) (lf 35737416572945)) (lf 15101272277) (lf 3375377)) (node (node (lf 1677910023) (lf 1062972120357503038) (lf 1677910023) (lf 1677910023)) (lf 12953575611) (lf 1892581) (lf 3457357)) (node (node (lf 123708011454623) (lf 6789167508031340363788) (lf 123708011454623) (lf 123708011454623)) (lf 57729796874309) (lf 68726792233005) (lf 7822176171160722800656))) (node (node (node (lf 110512261111941) (lf 123156577386536) (lf 110512261111941) (lf 110512261111941)) (node (lf 12550774955) (lf 1071957877122252856) (lf 12550774955) (lf 12550774955)) (lf 696403) (lf 1711436585663037532)) (node (node (lf 10035389073414974177288) (lf 9371873840927309676616) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 16308986035) (lf 8707664940288851722288) (lf 16308986035) (lf 16308986035)) (lf 1810643) (lf 3522845)) (node (node (lf 10330573011789929414664) (lf 1098966279136378888) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 1564831) (lf 15906709733) (lf 3375457)) (node (node (lf 95119098552453) (lf 792721504877281294) (lf 95119098552453) (lf 95119098552453)) (lf 7969930299079227113608) (lf 1648378493627318350) (lf 112159850332176)))) (node (node (node (node (lf 4630585349) (lf 138548666662936) (lf 4630585349) (lf 4630585349)) (node (lf 26940786663461) (lf 747687708834709540) (lf 26940786663461) (lf 26940786663461)) (lf 112713566560397) (lf 139104664576213)) (node (node (lf 13624270987) (lf 123157785346106) (lf 13624270987) (lf 13624270987)) (node (lf 15906218155) (lf 6494001601647080685604) (lf 15906218155) (lf 15906218155)) (lf 778263) (lf 9445881518900173848766)) (node (node (lf 114910844690577) (lf 129756533358700) (lf 114910844690577) (lf 114910844690577)) (node (lf 1531963) (lf 1153035866970128452) (lf 1531963) (lf 1531963)) (lf 761933) (lf 3326251)) (node (node (lf 10671579283) (lf 8707655911099364409352) (lf 10671579283) (lf 10671579283)) (lf 9445602264933327044768) (lf 16577781927) (lf 3277173))) (node (node (node (lf 1006706695) (lf 116558836432926) (lf 1006706695) (lf 1006706695)) (node (lf 31339370061833) (lf 882796797167697958) (lf 31339370061833) (lf 31339370061833)) (lf 100949364644900102929432590) (lf 2023655)) (node (node (lf 112711552868493) (lf 138552156323916) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040419495) (lf 8707664933691781955620) (lf 16040419495) (lf 16040419495)) (lf 9076798002143725928598) (lf 3350935)) (node (node (lf 10182981044251920580612) (lf 950373881993625642) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 16980123821) (lf 1843297) (lf 3506497)) (node (node (lf 88521357615247) (lf 1044923083876270092) (lf 88521357615247) (lf 88521357615247)) (lf 1026937276696404100) (lf 7449960491) (lf 3359103))) (node (node (node (lf 79791760533807327459983364) (lf 113260972589096) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 101716705222793) (lf 855780696961564720) (lf 101716705222793) (lf 101716705222793)) (lf 53331750363153) (lf 16980598971)) (node (node (lf 13892706439) (lf 109963645616186) (lf 13892706439) (lf 13892706439)) (node (lf 12953460909) (lf 7010555475006696325162) (lf 12953460909) (lf 12953460909)) (lf 15101272217) (lf 3522833)) (node (node (lf 10671562903) (lf 8707493781512778776584) (lf 10671562903) (lf 10671562903)) (lf 1581247) (lf 1990887) (lf 3457359)) (node (node (lf 123708011454609) (lf 6789194529629104635916) (lf 123708011454609) (lf 123708011454609)) (lf 99135754527527676485877828) (lf 130307497500845) (lf 7527046280379342618640))) (node (node (node (lf 110512261243017) (lf 113261241024556) (lf 110512261243017) (lf 110512261243017)) (node (lf 15772115115) (lf 1062953976402378814) (lf 15772115115) (lf 15772115115)) (lf 1744981) (lf 17249050869)) (node (node (lf 10035389090457605734408) (lf 139651667968076) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 855785096216887446) (lf 7674674293757002055728) (lf 855785096216887446) (lf 855785096216887446)) (lf 1728715) (lf 3473695)) (node (node (lf 88520954912905) (lf 6789140484234552836104) (lf 88520954912905) (lf 88520954912905)) (lf 1581121) (lf 16443613413) (lf 3514795)) (node (node (lf 1026915284316102788) (lf 792721505279934484) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 5302231115) (lf 17114718439) (lf 139647641436176))))) (node (node (node (node (node (lf 1106053) (lf 92369177608216) (lf 1106053) (lf 1106053)) (node (lf 161635054714919) (lf 1098966279941685268) (lf 161635054714919) (lf 161635054714919)) (lf 1679437) (lf 16846332147)) (node (node (lf 7379454317793767399556) (lf 105564659515436) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 59926672416811) (lf 1062957274937262148) (lf 59926672416811) (lf 59926672416811)) (lf 134704470204565) (lf 16980484317)) (node (node (lf 97316511015049) (lf 950352989259120652) (lf 97316511015049) (lf 97316511015049)) (node (lf 1107989973884518550) (lf 8707746005082144538672) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 2056347) (lf 3260709)) (node (node (lf 119309428007049) (lf 6494001586253917896712) (lf 119309428007049) (lf 119309428007049)) (lf 175926222979120) (lf 15369543845) (lf 3342691))) (node (node (node (lf 9463472261) (lf 138548666662936) (lf 9463472261) (lf 9463472261)) (node (lf 26940786663433) (lf 855774099891798052) (lf 26940786663433) (lf 26940786663433)) (lf 121509793800333) (lf 134706416615636)) (node (node (lf 1140957195) (lf 123158187999296) (lf 1140957195) (lf 1140957195)) (node (lf 11611185293) (lf 6567806592340562624548) (lf 11611185293) (lf 11611185293)) (lf 1777875) (lf 141304224555201)) (node (node (lf 1543675923) (lf 17181696160) (lf 1543675923) (lf 1543675923)) (lf 12819325107) (lf 14832804045) (lf 3309875)) (node (node (lf 837756402512576650) (lf 720654015100207116) (lf 837756402512576650) (lf 837756402512576650)) (lf 11953940565910847266820) (lf 7047028777) (lf 3449251))) (node (node (node (lf 11208302727) (lf 102265185058846) (lf 11208302727) (lf 11208302727)) (node (lf 92919941079177) (lf 792727003643379754) (lf 92919941079177) (lf 92919941079177)) (lf 8781650092016033906830) (lf 1693418338057388088)) (node (node (lf 918828891648401540) (lf 139651802185806) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1071961176731369638) (lf 8707718976887310499876) (lf 1071961176731369638) (lf 1071961176731369638)) (lf 5973385241) (lf 3326217)) (node (node (lf 116558434312338) (lf 140751649718314) (lf 116558434312338) (lf 116558434312338)) (lf 1564735) (lf 141302345375905) (lf 3227973)) (node (node (lf 8191210140627843072142) (lf 6272631652368769122316) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 13893181639) (lf 16846282987) (lf 3506559))) (node (node (node (lf 84122371432583) (lf 139649252048936) (lf 84122371432583) (lf 84122371432583)) (node (lf 8560081976655523119240) (lf 1071953479075741744) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 123709085556937) (lf 16846250171)) (node (node (lf 26939175854093) (lf 9298086856935755857978) (lf 26939175854093) (lf 26939175854093)) (node (lf 106114751733905) (lf 8707664936990316838954) (lf 106114751733905) (lf 106114751733905)) (lf 1007699) (lf 3424537)) (node (node (lf 10671546503) (lf 747685508200841224) (lf 10671546503) (lf 10671546503)) (lf 140200686117023) (lf 7047258149) (lf 3424597)) (node (node (lf 1008911880453030032) (lf 8707718963693170966540) (lf 1008911880453030032) (lf 1008911880453030032)) (lf 110514274869385) (lf 1135037413930401964) (lf 123154966773776)))) (node (node (node (node (lf 1204359) (lf 102264782405656) (lf 1204359) (lf 1204359)) (node (lf 1384615) (lf 7010555462912068419604) (lf 1384615) (lf 1384615)) (lf 59928820162573) (lf 2007157)) (node (node (lf 2885804043) (lf 116559775957036) (lf 2885804043) (lf 2885804043)) (node (lf 26941055082509) (lf 1099005863165591656) (lf 26941055082509) (lf 26941055082509)) (lf 9002984002601856041108) (lf 14093884496544902398014)) (node (node (lf 114908697043081) (lf 950352989795991572) (lf 114908697043081) (lf 114908697043081)) (node (lf 3825541145) (lf 9003074054247129382960) (lf 3825541145) (lf 3825541145)) (lf 6510321741) (lf 3211559)) (node (node (lf 7969822186296669536392) (lf 6494019600652427411464) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12953526449) (lf 6912794663) (lf 3178861))) (node (node (node (lf 10000375941) (lf 94568603549726) (lf 10000375941) (lf 10000375941)) (node (lf 57727112241161) (lf 1062939682751217700) (lf 57727112241161) (lf 57727112241161)) (lf 8117504253868195217548) (lf 974963)) (node (node (lf 42334217707533) (lf 116561655005256) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879669903) (lf 1153014974101405732) (lf 11879669903) (lf 11879669903)) (lf 1777815) (lf 141304291655872)) (node (node (lf 12013756563) (lf 140752454975524) (lf 12013756563) (lf 12013756563)) (lf 16845856947) (lf 778319) (lf 3506491)) (node (node (lf 156136825372684) (lf 747685508469276684) (lf 156136825372684) (lf 156136825372684)) (lf 125908377215173) (lf 1049465172316979368) (lf 3187075))) (node (node (node (lf 7305658333200028598407) (lf 123155906297886) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128104447402121) (lf 936842191719497770) (lf 128104447402121) (lf 128104447402121)) (lf 44535523155985) (lf 8389615731)) (node (node (lf 9731956875) (lf 139652204838996) (lf 9731956875) (lf 9731956875)) (node (lf 35737416605737) (lf 7010555472807673069606) (lf 35737416605737) (lf 35737416605737)) (lf 729161) (lf 3244303)) (node (node (lf 1237015) (lf 140752455073840) (lf 1237015) (lf 1237015)) (lf 69823216705567) (lf 9445746397716005126304) (lf 3424585)) (node (node (lf 123705863954585) (lf 8707601870102859120652) (lf 123705863954585) (lf 123705863954585)) (lf 1035941177416278150) (lf 15772246187) (lf 7822104113566684741648))) (node (node (node (lf 110510650499205) (lf 112161460944936) (lf 110510650499205) (lf 110510650499205)) (node (lf 32438613270539) (lf 882806692772347960) (lf 32438613270539) (lf 32438613270539)) (lf 1008921229322190992) (lf 1711436586065756268)) (node (node (lf 44533509398541) (lf 139650460008506) (lf 44533509398541) (lf 44533509398541)) (node (lf 168232929878034) (lf 8707746001783609655338) (lf 168232929878034) (lf 168232929878034)) (lf 1007643) (lf 3440925)) (node (node (lf 31337759301641) (lf 936836692550746120) (lf 31337759301641) (lf 31337759301641)) (lf 12819325087) (lf 7852564549) (lf 3391835)) (node (node (lf 10773348923201055662084) (lf 1153051256375050252) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 128107668906181) (lf 69826438324303) (lf 102264245534736)))) (node (node (node (node (lf 872488965) (lf 116558433779736) (lf 872488965) (lf 872488965)) (node (lf 1892519) (lf 8707718968091217477652) (lf 1892519) (lf 1892519)) (lf 100344827939107644646129676) (lf 8389566549)) (node (node (lf 13624254603) (lf 112162668904506) (lf 13624254603) (lf 13624254603)) (node (lf 11879686315) (lf 140753327358060) (lf 11879686315) (lf 11879686315)) (lf 680007) (lf 9445881521099734106334)) (node (node (lf 97317584773257) (lf 122606956314666) (lf 97317584773257) (lf 97317584773257)) (node (lf 12416524441) (lf 8707718987882426777656) (lf 12416524441) (lf 12416524441)) (lf 8389369941) (lf 3195179)) (node (node (lf 253979) (lf 7010555456314998652936) (lf 253979) (lf 253979)) (lf 17248559281) (lf 15638257831) (lf 3285391))) (node (node (node (lf 13221666949) (lf 102265185058846) (lf 13221666949) (lf 13221666949)) (node (lf 31338833158153) (lf 765703206855852070) (lf 31338833158153) (lf 31338833158153)) (lf 100949364644900102929465414) (lf 2023667)) (node (node (lf 112709673787531) (lf 139651399532616) (lf 112709673787531) (lf 112709673787531)) (node (lf 16040468647) (lf 8560081973902582349860) (lf 16040468647) (lf 16040468647)) (lf 2023623) (lf 3227907)) (node (node (lf 1677893637) (lf 1004403883382341674) (lf 1677893637) (lf 1677893637)) (lf 12953542829) (lf 1827023) (lf 3375425)) (node (node (lf 10551960982613777399830) (lf 855771899526365196) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 1026937276964864197) (lf 7449976939) (lf 3416479))) (node (node (node (lf 40134926016521) (lf 94569274638376) (lf 40134926016521) (lf 40134926016521)) (node (lf 101716168319113) (lf 1098971778305130538) (lf 101716168319113) (lf 101716168319113)) (lf 53331750395977) (lf 17114833147)) (node (node (lf 113810124972175) (lf 2064508) (lf 113810124972175) (lf 113810124972175)) (node (lf 1369129474381414440) (lf 1153051258119880742) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 14564368585) (lf 3408145)) (node (node (lf 2080563219) (lf 720652915320127496) (lf 2080563219) (lf 2080563219)) (lf 12953575611) (lf 1925349) (lf 3359055)) (node (node (lf 106113677861009) (lf 7010528436916257636364) (lf 106113677861009) (lf 106113677861009)) (lf 44535120437257) (lf 13429788191944845590604) (lf 92368640737296))) (node (node (node (lf 92919001391241) (lf 139649252048936) (lf 92919001391241) (lf 92919001391241)) (node (lf 11611234443) (lf 1098979474886524984) (lf 11611234443) (lf 11611234443)) (lf 1745107) (lf 17249050875)) (node (node (lf 82209907429028706310520840) (lf 116561655005256) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 16308920467) (lf 1153019372953288752) (lf 16308920467) (lf 16308920467)) (lf 1810635) (lf 3359007)) (node (node (lf 10330573028832560988180) (lf 140748226887688) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 2089151) (lf 16443580645) (lf 3408225)) (node (node (lf 125905692598437) (lf 738678309751390228) (lf 125905692598437) (lf 125905692598437)) (lf 8560226109437932765320) (lf 140203773485263) (lf 9371864802941729341456)))) (node (node (node (node (lf 1409392645) (lf 139648178307096) (lf 1409392645) (lf 1409392645)) (node (lf 31338833174565) (lf 765702107344224292) (lf 31338833174565) (lf 31338833174565)) (lf 130305886871693) (lf 139104664461525)) (node (node (lf 11476885643) (lf 1523770) (lf 11476885643) (lf 11476885643)) (node (lf 130303739125901) (lf 6789149506826970382372) (lf 130303739125901) (lf 130303739125901)) (lf 974919) (lf 9408965512754617893054)) (node (node (lf 6493974569610265067656) (lf 130852622024787) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 34638576115755) (lf 1153051260133146692) (lf 34638576115755) (lf 34638576115755)) (lf 1024093) (lf 3211569)) (node (node (lf 10671579275) (lf 1153018270757289992) (lf 10671579275) (lf 10671579275)) (lf 1613893) (lf 15503777959) (lf 3252619))) (node (node (node (lf 2617319431) (lf 123155906297886) (lf 2617319431) (lf 2617319431)) (node (lf 57728186064937) (lf 1044926383753330726) (lf 57728186064937) (lf 57728186064937)) (lf 131405666967695) (lf 7852597305)) (node (node (lf 774698310208405636) (lf 139651667968076) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16040419471) (lf 1153019372147982372) (lf 16040419471) (lf 16040419471)) (lf 1777753) (lf 3178761)) (node (node (lf 117108257235091) (lf 1044951123436044330) (lf 117108257235091) (lf 117108257235091)) (lf 12886425772) (lf 12986944728738600517712) (lf 3522881)) (node (node (lf 87421577519247) (lf 1062937482385784844) (lf 87421577519247) (lf 87421577519247)) (lf 1026937276964839556) (lf 16040960235) (lf 3383707))) (node (node (node (lf 79791760605864921497911300) (lf 116559507521576) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128105521225897) (lf 882802294725836848) (lf 128105521225897) (lf 128105521225897)) (lf 12396576851988690042896) (lf 17114816755)) (node (node (lf 13892837519) (lf 9298059835337991585850) (lf 13892837519) (lf 13892837519)) (node (lf 11879686289) (lf 7231916403891613597738) (lf 11879686289) (lf 11879686289)) (lf 14564270233) (lf 3178773)) (node (node (lf 10268893319) (lf 1152998479547695112) (lf 10268893319) (lf 10268893319)) (lf 12953575583) (lf 1990891) (lf 3539279)) (node (node (lf 864779649745617040) (lf 7010555458514021908492) (lf 864779649745617040) (lf 864779649745617040)) (lf 99135164195684672269221896) (lf 139104127393965) (lf 102264245534736))) (node (node (node (lf 6198790635083801870468) (lf 116559775957036) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1053944578930204810) (lf 1071961175657136190) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 64327135043605) (lf 17249050861)) (node (node (lf 79724190736521) (lf 139651802185806) (lf 79724190736521) (lf 79724190736521)) (node (lf 1107989974287270054) (lf 8560118009296671146032) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 2056403) (lf 3490079)) (node (node (lf 101715631349909) (lf 7010501413119470108680) (lf 101715631349909) (lf 101715631349909)) (lf 35738356228145) (lf 15906676933) (lf 3539297)) (node (node (lf 125355601207428) (lf 828750302298963988) (lf 125355601207428) (lf 125355601207428)) (lf 13893214411) (lf 17114718415) (lf 86871619387416))))))
set_option maxRecDepth 524288 in
private def p18814 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe16296838489130ebc2444c658e760e1a593c36b02d2068429d8b27184e0722620c4c718810e161c28c3c98c7054c3da4bc5827206b23dac53317890bfe32282ff0f6931865f0873898bf0d3c597c531165d2fc65f8864497cb14c45f24c5d857a0bf2626c4750272313262dc53b02d206840e44c59897212dc1804c57815a06aa5d9c539176531561ff850897670db43588bb2987714b4288864d18750bfe3db87a285fb0bf425d82fe98a71bcc3be87b8965f2cbc0db4c438c76310a628c16109b20632621c5390d46310a627c475189b185c2424c4b86da2eca624c51f09a6185c5ff4c478c620d2c5f24bc397860e0a5fbc133035913ce27d84f317ed311603c8b4497e32d043d1406780da019c0094bd98c622f625e7c52d099614445e7472d8f6e1cb231ac7a30c8917e62fc86350c7215821c2cbf107091cfe3a0873e8ebb1e6c3ae4097812e13b40d74c438cae1a62620c13902ed30fe05689be987b132c289854098771a3c5f7854098731a9c6194c378a760dcc5934c358d4230ce292854c9863165c2d74c2f8126004a5e9c1970c9a0d3c5ddc1ad17762f4a1acc53b06b130b629d835f185a010c0e34c2d8a760d7c5fc8bb7033a004a615c4c908ba14fa1acc359164d30a62898be6984f03540f34c058bda0b2237bc7370e7a1efc3be86f70ef630140db4b9588ee2e52612cbe702a61dfc0db87018e821c02611c52308d2152a610c513099a2f9c0bb8779183f1e9c3734bc5978a06da5e1cbc30f79307629d836f164d2ee61b78bb8983714e41b381c30a0e1a625fdcbfb0ded1986330865f0ac1306601781430022031260bc5390cc60dcc34f448d88ee149c2464c1588ee1232609c3ab0911304623b8488981f1df43bd4c0d833206b2605c1ad177b2f1c3724b33832e054c5de81b6810f2ccc0bb408582a62f7a003c085000e021a604c6f70f7e301e39b8382980b12542a04c038bf217f42b04c0186ee1a625ffc13917a311d45e84bfd8ca619c25fac53117e92fee3df877497a714c45e94bf98a760d7c5fbc16903852fd62a087750f7e2f4e37b87bd17a52f5628f8bd497af131c23a8bd697e70e045f8c77b0efa1cf25f7c77517db1efc3de4beb86d614ec0b48b2697ab0d345ea4be9842e0c1a5f3c4cd0a812f9634787bd0f7e2f8e39b838097c31edc3da4bdf8a660d240cd81b697bb1da43be87b90ce11d9e3d3876697b7146423a84c1090a2d0c2864bd98a6219345df868f0f6a1edc3e04bd7890a05dc3b2c7650f6e1b925eac5310c9a2efc3da87b70df21f045e9c1b709461a3a5e8c4850ece1e9c37781ac979f19c42a08b3d967a1ed25e6c4ef0ce12f2e30786708dff1df437f4bc9967e06b25e3c7b70dd92f161c086f717871efc39b4bc182c218ec1804bbf8c9a19c25dec1ad0dee2eee3df86ea977305745934b558a6a2d525dbc19f03852ed629383ab0915167e18684d302f116762cf859d09792ece3318bb18c761a625d7c55f025e0be25d6c02f01892eae3d586e98efa1ba25d4c095017d2e9e13a8344974b1c8c3814ba3812a0a6c13f4ba1872e1aaa5cfc39706892e7608180be9727157c311429f8b8a025414f827e818f16345c9409f813e1422061c0c30012031a5cdc12d02852e662c18622972f04b45af4b958a4212325c9c21f040d2e463358344971f1424049841d01891d2e3b9874a971b1c34381441f883e10ac2844839869e20e25c5c47f074d1e4e382879305ad2e262ca85ac970f135c25e4b858aea16b25c1c5770b59172601b85c8970306940d1801296ff0c7419f4b7d8b7609c25bdc57b04012de610782688d6b1ad40024b778d0e19ec049479d88520efa3a4c56f08fe0ea2370c03504011b2e370879f0d951b7e36f87238f5e1c8a30dc3a90c361d243cb879c8d6704a430287430d661c8c17742a780620a9c0fc47938f621c7a35ec6bd0f251c363d7870c8f1f16442d647118f1e176235cc6b90e211e1e2a986bd0f0d2dd601882008b8317042e185088433158400982190ac2004c31e8b7382d60c125b8c2f90abe09fa38bc7b10e2d2dbe2c281fa96db04a417646c98e2a1b225b5c0390b0e0eea5b4c58707792d9e2e2827e96cb15ec0fd47158f5e1c52392c7b10e492d8e294834496c312bc18246cd8ee61b323a3c79f0e8d2d7e30482f896bb00e42c381fc96b715b401181f296b3173c050827e96af161430482f9001608023c1c6b90f06154a5aac52109aa152a2f5c2ab0bcf179c2ab85ea841301041044b538f7e1bda426c5790b551ea62bf868887f700fc1fd45b58b6a21323a8c7a90f361d425a8c53509b611ac2a545b58b4e20b22d9c5b50aaa16ca5a7c53508ee135425e4b4d845208744c043ef8a6a11841ff844287cb0fbc1f284bc8ccf199c332856096972cac0e48b49833e004a1fdc58b04150fde1fd84ab07ed17262438583077d171e2e485c70a112d1e26f818e968b137c0c84b438eee2d063db8764967f1bb459ec7b70eed2cee514825114bd2ce64d6825113651276251849d0d1d2cde331869a966b14d423385230a912cce37b87bf0dc52cc6299819b0caa06e4597c68f0dfe1df43e341938b9e14220c4c193095e0622596c331013e09fa2fac5890b7a17d2595c163033a0722594c5770b552c9e0d081c28a1b14b4260850d0a81025e287845b0829024e04980970a11) (ReplayFast.packedGroup 6 0x992692c5bf0ac11db63b68d238e960e92673c0cb19ce10ea690c0cb0369337e0cd8cde9a3f08cc5814d1d8e9a1c2a2fdcb0908fe284a2fbc5fb0bee158268dcc1518221a240a0857f0775344e34b86990bda0d1c689843c9a33065c0db4d17879e12f268ac6530ed5344e3af870103711f0e25287c29a231bac5a9875719d333a40da4d0f812602fa06ec3cd01ba0fba686c5771652342e2ae86229a132cfc2a04d07981e1502682c6070c45340e01e80049a03024405f4cff8cc61a7a2cac595165133f60b08190994301f418b8ca0996b2f1c5f08cb499f712ec0c64cf987862cca67bc1c919eb036406d80128e2318fc53945538aa61c422dcc5b90ed533ce03b818899e301dc0c84cef85ea1832676c587077d33ae25d819099d3128421c4ce789da06d21e3c3c708dd3396023826499c70e7c3078c10990f1a846434ce181961e025f8cbf10909337e1a78c9699bb00cc1dd4cc78f5e09aa297cc1f0a5d0f8e25d81c287bf13443078491073e0f8c66383de99b718ec1bc869e99b303240e44cd78eaa1bc266ac081001e050a669c37b0cc61a62668c4a30c89333e01780be999b13bc2984c018d4230023d3c4d50f4d332e32686310d1933260d081c88eb700440a1452f8df61d6c2974cc7894218fc0bc4cc58c6214c2648c60f1921330e2e38441080930ee3188c3a998300b41dc4cbf8afa178a3cfc16b0f3d32f60a9819703692fbe5f78540997718c465cc64d0a6132de2828446996b31b43384bd78146004a315c5830775189631585590c4918d626386170a2e12145eb8b41094618d2659c4ed087132be1a381c88ecb147409c8c4107421d9264cc51902723262656c63b0d3131f63508c4a987b15e41dd4c2d89ae3052615cc1f0ee6134c63e8c409843147c5fe4bff841e0b2a5b9c20f060908461088b7297a7172c13f4b4d80722d2e2c3820096670ff421b4b318a2632ba209c41309d619ca3dfc03707751ede06a8c5a8ecb1d9424147b1841e0bf2246c13309191ebe014802d091501260b5804909791e9e29085488f4b00d4247479f82ca004a3cdc1690f0914be2978cac80cf1364033479982d230b23cbc51f17a514b62968c208f2b14cc599478d8a322ffa37bc52d0ded186e2b7861a8f0b14ec5a54781869e2cc23bec52d18551a3e2968c3c844f089c5a643fb845e0fea0dcc533037115162968544887314bc21c448588ea1212240c4750901150e29685428a6314c434741b58a6606d20ddc53303751a4629886908d1b14c434646958a621a5221ec52f087910de2978436887714bc21d46f38efa1bca35bc79f0d6d1b0e3cf86c28d6b1ec435a47458f621d12382c7b10e091d563cd87548db71e6c36d44a58f4e12923b9c7a70f491aee3db86ba8ea71edc3a9476b8f7e1daa395c7bf0e551cd639a87988ee31cd43c6474d8e6a1d32368c7730da11b163b986c48e531e5c39445538f5e154a3b7c7af0f291cc63d787308aa71e042a9476d8f0a154a278c77109e11dae3b684f08d771dbc27844a58ed61292002c6bb00091ade35b8004996318c462fc6550336317a0dbc533036d32be266853f8a5a14fa609c4d70a4e304a349c5310d2512262948488984714d46114bb78a762eda61ac539186930e629a8c388e9300943a44b378a722cda306c4790c1904c623d81308a9f14d42a7454d8a6a15322a5c5350a95152629a8548892311dc248448b88ee122a247c477091d110e29b8442888b14dc22244478a6e111a34fc5390d3d1a5e29c86968d3714e434d41c78a76071a0e0c53b0381070e29d81c2838b14ec0e246998a721a6234ec5390d39328e26d8ca298b70dac62d4c4386c2310a59ac4db16692cae29d8b2a839314ec0e443c9879212f2656c1b509da10e2655c3ff086132a608c8006891311dc30f8488994f14dc1e384bc994b1cb437c4067831a064409f8066994714d429184670a9532860b08b46993f147c5f34c8f8a3e30323b4c7690f712f9e0cb81ac8ef7193428f86708dcf14b45f3877b0ef21df43d387ab0dce323a614c52d18513136269851f1899323e269830f00b2169c6474b8987ee0fd42bb8b88993b057461b45418a5a150264dc653179d326660581729757134c18780590b4e05e45d586468c831e8c3204c978a66054c0db4c958a3204e4606488f8272223a63cc45118f1324e3bd877d0e7a0c2c1c34c91826630523a7c7a70e9d1d062f682c68deb1d0437a4c8f98fa05e2623c5310caa311a3dec7bf0a621ef43474c338a6a30ca646c5130caa322e0cc834f17eb2fd424a8493165d322605689ba9803195c29c863b180131fe0ae81cb0a760de463f4c858a763212643c657176314ec1bc8bb0990b0dec0e14c838176004a241c4750905320629d852509ba073c2a64c7f81aa071a635cc6b070d31f6251864698f72f1c39c46d98e9e1e9c36c488b8b4e222a63cc3c307c1315e28e8c5697a314645e84c258a66309263bc15302ed048e052812298eb014c0bc4c4b8a72312a376c7770f6e1bb40d74c7382c22d12638c161097931be0b0818a98cb1e943d38c648ed31df43b446dd8e821b723abc7bf0ead202e0298057101505ee0498027017d05ce0bd849502e52ee629a81cf177131b627784e3035931ae0bb8c1f0e75304e23b8c12976b11dc5da4c698b4e133c02b83c308a60f82633c52b0d11)) (q (ReplayFast.packedGroup 6 0x1a94656c361195929ce6f78a728c43155c2af86209bdf280c0b889729bcb379440c4ded85fa0c140b282f8877f160c01983be8d3b18ec34e44a9895214226f5c6091bb534562be857f092117862ac855f0bc11d4e2998d14889b11343a94de98b0208026f3c58503fd37961878860859309d41644de384ea0b1a6f0c09b0595377e2c38b7499cb33941354ddd967a2ff25b0c4ad16c1339667280809a5f0b2c69782c8878f0fe41e383f69bb716143114dd9861e218a6b3c617119534ee2ab8d668fe7115c3f94c2d862634ea13ec60f1859086613e827b0431375e1898dba99f712b42578dba98c31ebc0c54be398c20e0a592c34d164a2c3e5a98bed161d2e161a687b509de2f92592c30d17c52c3e1a68cc509de325a585cb5317da06e42778cc4960f09fc2ab820095fb2e142ba8dae95e70adc159869e95c72b8c148828315e52b8e587828b15c52bc65858b25050e2bc2577c9dd081a2bf256fcadf05260a145774adf960e0a3456f413182b604c25eec4a7096a0632321c4ad19f515366bc81fb0b0a1a22181c4b308f20be4181406582c22f740c840638d561532000c06300020192249c6430926192268ac19b1a2937560b08077062e06425b9c3770c76058418b8b729ad30dbc6b44d55838a071c27d8d548bf3195c34c85f9095a1ea26e9c1c7038a12bc27d854a9ba305a41ba81c68ea330546de860f073e19243a883dc9b9f11942a584ab095e110c28281c09a9b14546a64c7589a631d26e6c5770f1d2f560cb8bd48f1b160c3c64d878a46361a6c4c15d1b112af60158abc990b05a4642435982ba0d626dec4d51b79361626e8d8486cf07541b3448989ae12226e2c655069633126c7c31502c2363a5fac64d069a2fd2190c3210e5e1cb437f87c11b89372e60481b89b93076c0d84359839a0d625c3c477170d330e284809d1985371e0d0853b0cba14ac2844dbf8d4e06c25eec4ad0605262e2608bdc848313542908c1083fb094c0fe4227848236fc1138aa10466262a6e2c19b1b870d3c2988dc1894606da638c63b18e127964ee89e5050e27526dfc24113362adc1108ad09b6709546d94177861a05da6dec521091536ee107836906091e3624383bc8ceb131c3c6466f8cde138c33a4db989ba30d25fdc54317f606e2612c4e309de30923cec0330afe1e726dbc20f060517462e885609b6b0434174491b9226246c14189169b6715ec01881fc85e318141784db1846a0a3c42b4ba5974a07c212dc57b04b600ac0fe4daf8ab61792697c2771a5d36b6302812905dd36ae01480829b5300f402f40e581ca00f402d4da785ae1c8435c82069917147c3298c8a9b4b00fc1054da38e061c3410342718b7a09c26d0c5910a6e14e42df86009b3f176c2b0487188aa21c26cec6ed0a85366e2d487138ee21c4a6ccc02103d9365e26e854c9b2b0d8c6ae8d8900fd07be01081ee9b27017c3a686c69abb0d8c6ae4c2389ba07646114d918786114421c4d8f89ba076c0c64d5d83a2357255fc0df18b5261e1f88579005a0ef204cc12b0132004a036c4d900da05040c5497b8a262fcc2a043bb805a15e41f883ba92f314a429583be848325ec11a8229048225e24bdc97b0476088c4c3497b957e25ea445c88b10ad36360d385089b171b743bf4d89839a070a07ec0ad01f9361e23085489b0b076c61c4d83806207e26c0c5cb174535fe0498cce8f5314a430f87a918212b2e55d89d105262b2a6beca97051a296258acb590b962cb4284406b80e201ac0094af785c20e72573c28b14052afe1178a9c957b094c0fc4ab195ee2afc1488b14954f2a9c5588af505062af2558c28705162ac256cc01102952a9e5738ad905222a9a6bdc0931ad602fa6bcc58103f506c629084d50a9906a60d484e5036135de26585408ea7143c29f40978eee1d4c5e38513012d35d601a84909ae700d401c848a9ae3065c64b417789a605da6b7c57d0c45289e6088a27182935261c88d489adb149c2484a7d982a30440968a27806e050a154c9b7144e0aa453e4bb589ae2ed26b5c02f0066122a5a4c163038e07140b38b4881a3033c0688012855300c4154469b8cc217e634c85f90d350f8e0e883e29ad306840e243cd895e12e41fc40d3879a034c2214d678abe189a652cca50641058e0ce81630385347668e83a49a7302a469c4d658eee30a221dc3fd0875357606a81c49837148c6ae43678d4a0d9a1f1c36301aa071a1b3c3670a9a12b42578c1a86cf13ec27c836707c60d9c34c4d6386c6071a6b0c1391411357e3b986469abb11a42a74d5b815a14740d74d59880a14226abc62515352f7628b861717ba12126aac4af0a99354e30b88c89aa300d46a7c5850401021e0a98087192d05360a6853e8553160415482009a9b0e842414d4b8ed22efa6a4c3930a99351e26d854c9a8b066428f81ae9a87144c684c4cb1a112f9e2898be69a67144c699868e98e701f418b8c729a8306640d74c5f8c62054c62f414d8f7a1dd20a3c14d0016051a296c1390a5934fe28c8d330a19313630b8670968714345a18c4c9a7b06646244d3b85c22de269cc0ad014e0e9469bc74d000934d66478b3f185134ce3bb8bc717cd2f265e48c2898eb0c3c63a488988b611744444d3189760722108c20f04220bf417980129a5f08540094d2d86ba2dca695c6310c8934a61708d27841e) (ReplayFast.packedGroup 6 0x123a1fbc3af07ed2e562ad85e2966717145964a8b8bda332a540c0d1023d27fe2e989e5051a0a4c56d497b876a10ba492c617193523de1c18c7b035d231600d81f0917b2f0c6e2487389c206ba3d6c46916a91e8e28e80b1035d1d661a4897a8d97141c3ac413d827a1b2c059432183360c823afc5170c2e2ff221dc7730c1e10ea3acc63b06ee35c23a8c3b309211b7e16983828d5b02ac0d7451586921452278cd6b018100ee1d887af1ad635cc01d41b7981206da225c44b19f1105609e86df05dd0ff66018ccc87cf083c31d8377060901b61fe8cd7082901261f3804900da234c46d8c8d11ee2282272c4cb069a18c40a98b0f184a1dd42728b2e80db01b41f388bd00920df429184f10ea22072278c3e706fa012470388cd11b60c340a98b0f0dc631021f3c04906fa1d6470487c7181e1d7c35687ab07ce189467643e79c121f1c60787ab09e220643e08bc707ce0c243d18c508f57132c327475f8eb21d7c26e8e090f822f1c1f3830902c206343d1c133193d1dae28b8c4e8ebf01241be8e070ebe185c5ea475f89e2205a3acc04911b106d60d781b5070e029470647518d56365a024c04911ad1ba62ff88c48cdb04cc69945158ca62f8c33840498eca012428a452f88c2152a1e0c46b16a90126024836d0dd10126024836d150218945aa84491a1618ec67f85ff0cda328c2348b2914f622cc2d3852f0781012628a834700921ba6331860f0c7633bc67f806d1176183c6b38c030c930ecc120404980920c2c18683c190c62dcc40d40498a3e065c03686e9068e18ec67f88bb099e0f442ff83c10c4a012440d83e99892232a024c19709ba2dcc02483e902662f421e0c19716aa112423483c1103614be3f4852f11850f0631d816116e62d3c1e086490e43169c43146e98cda328c459466d80da22ea272c4e50a81193e288854089271cec3b984928a5f054c29744998c7637e2231c4691be510ee24a8cd080db01b43b24413861a31da16cc4a31abd01ee2458b99182901b6036837d00f6381c35688d7032e146c16c8bf511b10b6643988d480db235c03d8515032e146c2998b5509aa1124036860f172a0904099839f035a1bac37886f50eaa1eec16c866d06da18ec67f85ed0ed637dc46142d98a36104a036cb5508921354036830b061a126416c84630875169662981ae8877146c1b6863b19fe17b421d42d9880e0b6224cc751103501b65aa84490a36101c036836d0c7633fc2f682d908c610ee0cb88c308761fa216ccdf708d901b60cb806d18c60d1c5aa846b08ca038c22481970a3614cc31d8cff0bda01b40a984d305b2124c3d087a30f561eb45a98bc70dd21cfc0da81af0b3e383c1c342d98a3622cc46185a70b4a168c1e184991666194432787590ebe1e0c5e3873f0e4206bc1c380b105b101b65aa846b09aa146c203892509261e8c5e381ad026637f440d816100d92496459881b0b4e1d466ea88628c93133c29084d50c921d4245ac0cb07fa34440d7443b815a032c0d788b50875248e13a82ac8ea31d443778bf6916b1bd43af407b80f61d961be834080f701ec701807b0a7a0df43b288b491ef0df445ac6ad11b621ce1a6836915051d9629e851586fa2eca03dc07b11950fa62d98a8f11ee169c439407b80f6189428a81470eca185c1f44765898a22d440e830d02a61d9228ac4c500f6189446b86171536065c5ea8bd10266386c26e851500932494491816106da18ec0c58cff097a01242cc85ff079d145620388b7074205845448cc1031501ee03d88ca8557302c0bb407b8556051c03d86170c4a0fa650381218272206a03dc51506fa234c40e8139032e0c340a9817713fe1b8c372831b16a62f1c0da8c57035603243f580a508d601ec09042ab8556232a1f3c631069a19345f242ab91ae189430b8923124a2a6c26284df06fa0584355863b097a065c5e883450266062c1f483e715162a24205840d152a0aac4e14e1b86fa386a701c50f099615043ba8bed1c1218941be853d1c3e2ecc7014e1f86fa14f470d8a9a9c3b0c2c4324e1b97661ab270cc2bb055937de31d836d1bed0f2e0af83ca879318f41e44e178c7638561b68cfe9c27058418b818e9c1b03247064b79862e2de2708c31719e5173e26d84630a9110162e784049c130d3465d44179c12105a707c0c9014a0144706c2cd023d382e26a8b949acf359c46b44a587a61292671c4d51ad637f2324c7730e9e192467183dc999b18ec1bb869e8a5f015406583c30a5e167a4afc30d09a618c41a68ccc8d2f18ec34b495b92b6257c2a3895681a711940694e09873e183c1204e078d5606c2702c5750b5535c635886988a63187c60a44f18c620d3432685310f8e1bfc6b8449f86d20b2a24cc3fd0ed61e84322849f093210dc3ae84f08ed70ff43ab876b092e2cca685c5551a15380e30b88ce97e313145f84d5382c20c12676cd531535201618282fd0c6e0be23e7c80500ae1f3a1dcc03919d90ede1dc83b716d600b42bc826a83ff00d40ff4ccd8c8a1e845a98bed199a325a700c12d05f137fe5b582409bfb13545ca862b1b792e1e3cf84bc87970f2c5c34dfb96b2142261ec26b04c6165c59443eb87d630f26fcc215060d313e2628c4e9bef17fc67f4df5895a12bc1804df388ca10125c9c557172510e606584388bc317846b74df18c0e19a42ab8d049bdf))) (q (q (ReplayFast.packedGroup 6 0x105e37886f50eaa1eec339866f09d6105a68cc133035106ae28c813903550f7e0ea8c3882df0f7c099817302ea18fc0b74c5398a61dea21cc43909d63312668c15d06de332265cc197069a06bc3758b5317da34642518cb899270b941ce48b599261a3a2a1ccd10a8503ee1c380fb061229ea227c197015a113c45a4df98eee1a3a659c0d51ad1325e0ae8cb283ff16140ff45658aca325a6fbc527075610b2281c37b01be1a7c2818507088e12e40e44bd98d4217e228bc5170c2e2f626f9c17f1c15027e5ac85c5013e09fa5f9cbf3185137860998e0a9bbb11e417c45eb8bd6210a6e7c74d0d8e0172638c53918e132fe65f8a20954b0a345524b958aaa2e5265fca47051226ca310c621197d37166e287f8918b15c446245eb8c2e20f2212c4250bd51e360ad878c9b8b185c3f543e58b260f942d94dbb8c2e30843b4c7690ed5345612a8b6499bb09446dd42a185422af20f7c56d052a07ba297c5230a5d30ee2658c3a85bf0b7c1c144618c1e1dea222c461088932ce0e784dd1966010c0e14bef89962fbc6e24c27861a311a603c34d0d22301a411c5210f5e37f23f8c1690f9f070c61381c8885334542488c150852135c66e45d188f213f427f85d084f71f3c13d805900a61fc23e7c7cf10450ef62bc83bc9b87102c1eb83a488bf10d422f4dc1822a030a6ddc2a103f536e62cb85ac9b170e4c5354d7b854a0ba2041c00d0012020a6b8c00d001201fa302c60505dd1c6e2b8802303e11b4606686d10e35358e2b381f09abf087c0f84d4d88d6136c2a44d3383b6365a036c51d1c160904099839f00da06a206bc46501ad186e23f86050c3534c609581a6988b05840eb8c4497f7065c5fd4b5183a62d42668cd8b01f12f2e5e58e0a9983330466845518e1a1c8c6d2855105dd026659f8c8e808706440c680430052026268dc47b08ee052a688c3630739341e43185a7116533e615a839c98c305740e68d6289a313640a08c60830b09740c2807e8943330c69843e19bc209fa0b7c4d1094205bc1f0403b89ae00ea349c225040d17362e6827e836f19341a68197036e0e0c251869299df134c186864499db147c5e38be1191e31245fe4ceb8dd61ecc6478c21189304cc6244ce98d4a06c2673c29906562dc417c8011160d335e04580b284532acc5618229153d33465108a25047e28b2660ccc1046a08c45384cc194c608e452d4bf5946627dc23f8a2891d3167468b46298eae2d4c474450f8a1e116c2a144f78256050a221c47708f218a20e0c63b0d3d035e06b8bf503a613dc27d844309720702622c315188932ce0ae81cf038d2dc6005800906560a645b84c9f802e158c2088c9787b20e9262bc139010d31560eb8dd4989f07340b08315168a01cc3cc4c3f8a261502617c0c3187d19860cd834903710ff633083fc97eb074c6e74131834604c25f4c63719dd130e2618d4c84230da410848ef88ee35ea436c5291a351f562888ddd0c9d1ef62888b0e8ea3066c5f68b530caa370a0ddc0cb08aa06ec2a183470eea1a7c5a987570bda23ba0ddc4550a8606ec3ba46938f7a1cda348cb5317da1a4434984ef1b8109ee3ea805510d909a66a78751040108663268672814709ec05141bb8eae2d4c06581bb0372128465940d186d20b8c10780d104c60bf413482c505ea15ec10c48c1819623025f2c511177d2cf618b8dba82630bcc098444587fe11120bbc15302ed2c3e59e867295030b4c16a885694f701440c745378a6e3152245c3b5091523f601a826291df23bc22a8ce691df128421e48e9819633a23dac2e315011e861bb8af306091e3625a815f185d1cf62568cea8e430da45f4407980f222a237dcc150922135c5b543d38bda1a5a158c01b0ada07c203cc2b100f2375470884dd026634cc468417997ca315c1c0407989d205e403c881b07a6236224fc20f093d05e65fa8c0102f113a6186881a894b00dc3c643d382a6133c2998631069a2c3c25287a10dc613a427783d30c8d18ae14a8a6487a7167c66283d30f850ac6158886285b3122c3158c14856301e426785a70616065c16c834d17ea0ac403c85a707a216cc54886af0a4a1c8426e854b18461bec4748a63022a26f462780b111f91bee1a68349056223ba164c36905910b6616c838085bf341c39e42d98f6a0b6439d42b180f2169c1e88bf50b662a4432b863b0df60db434f88e914c60b7c158888314a219fc546828d051626f41538a2c91d30b3c63d46fb8e4201e42d383d117ea16cc6dc86fb14f60d2447446fb8616133c3ac889e89cf00d40fc44a5861a054c26785330c622c3c1a68b2f0f421b8c64b84e70c8e167c25286fa8e4301e41e8831b193e16cc3908a7094f70ddc53d4c9f86160c34401407980f22fd42928b51116531ee19d888280f301e44684c4f85be220a03ccc4f00f222ca631c4df028200ea62bc739178e31b203cc07909be0584336818a98a30ae46664c4f82f22fd42928b51102605e45fa852516a2300459288b69893183c70544998c3a33ba0dacb2511a905e64688179103505ae0b5849882f31a3c18684cb02a61dd43bb87790efe2d4c5e38c1f0e7e05e402881970a2606d2612c61d07f9303e5e38be6981315e42d64bf78c760db467f8307057a0cd22bfc57f0afa30425fac04911512f8e6478bbd18ed2f0e28f85d50f46314c3394b998c1e) (ReplayFast.packedGroup 6 0x353c52b83b904ae383207fc0ff1a010ee6140832f805607e2058c083017d02be140829105160a5452389b1015e25a408680b105e30e3c12e82e883fb19e43428d0e816307a43b885d30ada0a2c1488a47052a26c4057896905e202c40868027122e17a414080c3017e07f4213809308be19dc52c41fd85160a544d882810522291c0578969021a030c01380bf0806174c216852b08bd02c60fe810d004e245c2f481e9050202c438880c3017e101c21084230022024c1dc87490d66182c52440b1821a009c0fe8023122e17a414080c3017e108c04986070cf20d0c311831d065e15dc52480b104722e945b642f185220a2c5238295136202bc4b4810d004e245c2e985e90502030c05f80110296050c29384d901260bc42108c110cf2117e1a2839714b10bc61458295136202bc4b4802705020a44523810d0ba602fc0618527080610b46fb848701061c441308976815f0a2c14a89b10522291c2b685d303d20a04028801b05e20ee40578771046e24744fd845f149e370c3a5870903e1117e0178115017e00440a5814309b233f220ec24d186102be148828b148e174c1c781e905e20ee414a89b1050202bc12f82e9083a04541eb8a4e883b006c2b682e901c6040c08a84a513e6293c1108dc3081628dc3a382b70ec2117c52a40af8ba607a417883b900360a2c14a89b10522291c2b680b104760f6420e8711094a172420380ae8b930f6411d801b0ada0e943a58709118912960718103022a27cc527803d1b26370a20ec2910516291c1c782810b910bc614085d305220a2c2528a73148e10740fe817114960e3c2e482f10e2118166d68a4885e31c6c381872305160a544d88033122e174c2f48281068a0cfc18e865d05e229241968a590d022e3a178c12905e117264788344883b0a042e985e905220a2c14a89b1094a29cc019801b00a2291c48b856d03e21c0c2e4841d14ad1726391816d0286049409686051491129610d823b0442294451b85791b71107601985c9090e1294213841d0296051c0ad812b168a14241c78679068929ce145829513620a44523856d0066006c14081f10e121b14539805b01c600cc0618d01084227cc0758a4e94e700f44f9809181222e7248ec1e9123926d60308001007a038c68089f292ef18fc0584973880e370248ec77102e204cc0288189103523c633e8a5887730ee45144771944a0a2c52546bf8cfa28d22c0c28116de35442c28d4f16ea086c00a803900561dc443985811a2a090c12888f11c422a345398a410b1600fc03086bf0e1a3692478c28d13f629345288a4b146e0f6464f8171007e1f363a686c700c11dc610d828113521b544df89b912ae345412182510ad626f44d789b507b2162c01f817100c21b1c3b885a88e23295c1458a948bd32454145891c87732a1c1458a4c83fb2b9c4fd40b194a20a2c54640af815e0a04058828b0502030c4df87cd138902c606189b0815f0a0405783b9051202c2057c0af0fc60a040fe8abd0b0325cc146896883fb02bc3f182810b0207f43e6897683fb00ac0fe43b9943e0a0414685e8815f0a0405783b9051a0a242f4ca2f0f9a28d21dcc0af0502287c058c29514a61f3452c40af85021f8c0578a770b022e7c1dc85e901622a245428cdd0c7e29ba058c7e3015e2e7c3888281016223c253bc25515f923c650487cd8cfe179a058c58100a2383c66e818914ee05c405880ab0f9902be3f18b9f1afa01441408d151bae161c3888e0904a20e3c18d8c6f09be02bc14689fb14ae2944526847f08220f6447840af952a2a1c7108a0308fe23c405787f89baf0a0468a8cdd1c1135f6312867d1af92e7e3f182811bae17a46be867d173d17a62c282810bd1388654683d9150d375e3f18dd70e230a0471080350dc215ec2c081f904a21c42710c03505020a3452b86e10af607e452882511c19375e3f182810df614a46eb8b9f1af93826388828d1c12295a706c63f14951c4654a87111519375e6eb86fa95372a6c548863f14f1375e29485e68fc738347088e231c4200ac6eb828512d203b43f14e099c3e292a3f1c0b10fc5375e7068e111c4638242c082811bae17a44e14dd79c1a38447118e21007226e41408e090b021b844d4847f119635e430785810dc200e4642848f0d0e0d141a184ad095e375a711ce2313620a0c4d64e23851e0a1450f4e21850237a47044e1f8c7e2942708ce0d1c120a045238e110d0e179a70dc63f14b538464d98289144216041408e110bd31a0c311855f0bd1384614085810dc227f46f48a69190a00e452f8e0f88fe02ac3fc4e0d8502030a48cc91905062442704c28110e6030c36a460b865e182c17c487390e60a4c1468a4690e7294c1428a648dab26cc4df8287136118a6065819701560b4c07c86d50dae18a45e388729c0f076403c48e9842a23a26cec1d30a7d1e1667a87848c6b04e431a4d7596ba123a66dc2d5116933260e5853e998b074c5f54b3d82c22cf2348c34d0d211d8e28981990156367224ec7c10df2195424e8bde89871d8c2614c85807235d23e2cc850a0e336a29fc0d51ba1138e0f381e502ba3322270c3150c760c1221ec3c308a610f20a6c4cb08a205346c887570eba1dd43e2853f09c633120a6c4cb0c6213ac270814c8a87144c05582d30a85380e09c84828ec71d8c3ab844a8eab054c0cb834d165d)) (q (ReplayFast.packedGroup 6 0x5c414689ad050e288400e856b073e00fc115808914560f5c3e68dc2811327dc0b8891312220a0408a8089144602c45fa8269102d02c62bb80c30c12106c21186230cf207f4284800b065a2d7a044c22b025200fc102870f0e4a1ad413782ec80bb02bc0328255051a26b41438a2101060a04017809113e200f40588913003a15ac1cf85bb011205b40a5847d09b203fc3a1874d0e2a1b1c0928529182219e447780e3022a01741eb8a2a824b27c40478253068503fe00e856b1b860ea44b98a2a816300742b58011024a02fc081811513e228ac047803d1a6e370a044c02f003a051c60c814308fa101c0088125075202fc3a6810313e2023c681406581060074028800d0ad6095414682870502022453189bd006202c43708559054e086c1218a3f01fe29b403281471832050c23e8407024a0ea42a8874280cb014403240ff825a38040a183270e7a354a058c2810062353c5478a7100a20e7c500818902e211fc40b8a9b09220e5c5b1408984aa0a342e982810112345436a408985021292041c00d04aa0a341438281010602244b589571b6625c2044c28104b60a845314083815e2594057800d145a0a0412a828714420a344d68261021a009612282e8801b0e7c12a828d0b760a1c0578281004a0f441ec83d5001a08340418089054e07e401589568113094412b896a810728844d6896501fe097401380b0801b0e8c4888913144226b44b28a2b01fe00bc06180bf1a02108c00680110112020c4f880810436121c02081830b16082c387871704e60c741d281fd06850e96608814a874700d46a883a3136625ac530810f018602fc211800d002202040a5818318210e8e6a880350542255c4b780ff018602fc21180110296050c17dc4d918210836057820d0ee20bec0578255050e28841cf86bf0c4a28d46de83970d61083601283d904aa0a1c2e98581041a386c10682a10c7e25b2134c4910a4e030a106ca69054225d207fc10d022a25ba012c255051a0a1c05780ff004a288415389b2804b03fc01282a704aa03fc012856b051a16ec2e982810b0207e415089c3006a255c4d483b90e861c3438a876f07f626bc15982b7056a26dc4e089a71ba216242f9808f138a09cc1cb834b1071009612a828d015e0a044d6820d143a00941d182b7146209a42058dc1145509a62b5826907490e8e00e8965021a030a012c0af0502095414689ad041a28742b58407056e28c413483a50746005400e802508fa25944fb810d15b202fa17dc63f146509a62c485bb0e861d2c3b787910be6175c51a868b0cd62e82129c31d04e509161cb8a34841b02bc1068965045e09a2106c2450b1602bc12a828d135a15ac140810d08be27c4061840700820e943a1870d041909162c580af04aa0a344d680ff0ad60a0400a801d004a25944fb810d018602fc6808407002235c44f881810ee208b417d40ff8ad6095414680af0502086c07f8015003a009412284870b16094c4d6896513ee043406180bf1a02101c00889f105f708243878745074611f40a54253848a0a0412882531a9e25b431f8974848b0a1c1408a2112d6353c12b860481ff09541468287015e0a0407f858b048a03fc2c58255051a0a042b280af01fe162c2c485c881ff09541468287015e0a0417d80ff048a0bec07f8255051a0a042b280af05f603fc4f886b3856a287217dc21b05f615ac12a828d015e0a0410486b30f121e2c3a286c5074a101c3888487007a017c07187230486030c4d64723818626ba388c21b04aa0a1c0578a211472384412380e31b5225aa359c21b0ad616a2122ca21136628e401882451a9e181652d863f14d1172650e82b7146115961288243147626bc31f80311a9e2912243c48712ce090c4b244878496094c50e42fb8ad6366a07fc21b04d209541468287015e0a0417d80ff04a626b44f8845f804e043468040ff850228844d989f5005603fa17dc28112ca25ac4ab896100620242134c58b07b215ac12ccd9b07f509562e48a4b04d229342b58255015e287c2e982810b020bec12b825104b225a44398a5108be1b542b2848685f7295c2b583d103f20a9c0fd8035005626c42bd89fb12d21044528847f07721d0c3918a570d6608bc51b82fb0c091ace42d8c1310bd17a60b888028b9302bc50f85d3050217242c08d151c3e295a2b2c78913f600c42b245c9815e287c2e9828110e61b540188d4f14ae2dd42bd8e1e877300945c54269815e287c01cc03905022d2a12ac269015e287c1dc825514a209442e98a4b0b0218fc52b45658e8a15921dcc269015e287c14083b91a2a29421dcc0af143e0a0427383b912d202bc50f828116ba29341ec89fb1b0626c420881f916de295c23f88af1156149c6424269815e287c2e9828110e61b5401881f9050202bc50f85d310e61b540188d4f14ae15a41dc896904d21b842bd858714a229342b2874b0f16121c7064565803a0f641d3856508fa101c0a58011175909a614080af143e174c43986d500620ee44b489fb08be29345b58b69084e09a222fc01904360a040578a1f0ba621cc36a80311a9e295c2b4845f0e961d343c586c7090e292c0b889b507b22944252c57b16e9121e10d824504b228dc528858b07b216a222fc019050202bc50f85d310e61b540188d4f14ae15a45c583d916f629421dcc0af143e0a04015825b14a2) (q (ReplayFast.packedGroup 6 0x31c081836305d9040e1148075045a02240df821b018e34441c68311052e09fc2ab855b0b8a01cc0618103143a28e41188a3a8207040c51082251449040e00a80890436088410e821f02062c044ee802d000e15b414a8afb07a20fcc0f98aef1a3908b61578dd0845301d410d80c702cd06fe11781be811302241398229044a08b455b4089847e0224118823915a108fe54f8a9d047e2a82139c21d044609ca0dfc1bf06c60a5e0b183110026036c5a441bf885a01d410d80c716b200242e6827f06c6155c2ad85c50b960eec219829716ba00b40df81c7055e16bc113442d818e01d410d8b59012a2e8c2e685570ab6172c1b182ed017e009c01883bb037e071c157822b8b5a089a0dfc363037e0b2c1cb822b1476268c1108ac4845708ac10f8237131908ae551822b13090eee29d8509096a070a1d6c52b06850d4e69d827e8623002404d8b4882cf07ec0fc8557001209fa03ac0c706c6059c157809b02c6036c009827f0aae156c2af886306260c44673807486230d8c431831305f901d6131826500ea16aa14dc3130739067e22a876280e7057403985b083170c540c6407389be01cc0c5416786c6058c0638b590a7607140e384fb0a02141c0cf8b33165a12e40b38b150aae156c223801305960b941cb82e11aaa0a6c0618033004e10b423885ad07990a6e5ac84b9088e0a6c23787d710ea21bc4388c88853710c42388297875a10ca0f7cb210c7e2c62063c0c7057e37420f6c1691009031e14b829d05320a6c14081b305ae0d8c0f68a6713fa28845328b5b0e061c340638d8b14b507b61be81ed1242247c53f8a93146228145ad821d0e061c1c38687310e522a641c98a750d2608141a88353062218cc2c781550caa1a3426987c283db0df41dd821d03da26a4501879303dd0eee2c6837d1b4e08945128393146907b62c6821d0046368c0f642d786fa290c51c89f9135e28745208b5b0b6e15b438587050d7a1c7c2ec82d7080e104411a8233147a28fc1dd89668ba7144c5fd45c9986e12ec60b45038bfe140a2d4c5ff02ba0dec06f8503039212dc65b415f83a611a46e940678296004c0af80668b170b3c45a45878c5231ea07ac05101e9160630b866e8acb19345e740918632024217fc63105fe1dea2b1c19703711076264844b0eae1072271c4e31ad115460998a7a8a7f01544ad44a583ba06c224ac1dd1835121e2898bc488bf1f1416081c688af04cc307851f191e1bd43dd8bfc889f074c3d6444d9b7a35441204435827226aa213c67117c21902211c1990a262cc4210c0ab0dd910763ba844c87ab0f5455a8aab050a273220dc3631b110236329851f1a8a323c339801f011a02cc3648b7c87d7185c5df43e583a214fa1edc4c918f10f561ea828f05122b721eac9df0506275a1dcc19519b10ea62948c10874b148c2a443a386720cdc2f3434b8a4a1522193c29906562c1a178c9dd13960a0c4ea42ed83a203546598d5d05ca0b14165819f17a50ae62f680c908890a861b88bd884e7087c57f426f86ea325a134c37902d21b2c3e742618c6e0bd418041838306143a12dc0ad0a1e2cfc0d44259862a33f212bc63b0f41072e0ae81cb183909562a0849517bd094e1a588bc84a32e341fd4245861a18d2117c4fb17f108361bc869c8417331c67242099ae6353a032c30d00c907f60718c2e832722243ee84570fb5060e59f8d5a8293064c19a412586ba0e72081c995131208744be40ff8aba18f417c8300816300a466a40af992a2ef4620409183ae33c2047c3610609022656a82351599020e014814880cb065c2638c5680bb202c4b8403983aa2faa00cc51d089d003614080af04aa0a1c01c8a21001a006200ec42107d500661228344801b02bc12a8039050e288412280af04aa0a3401c89ad001a28a400e8771050e28841408033122624442dd809100ba0cfc4f880e3021a045418e865d12ca28ac01e80891462020c00c80650d0228d2032c033171d00664f8831d007a023c0d182730e321ae43618205143a019402f8001003205b40a189f6810708ac0414089811e10d4368827280cb0f441ed8a2d0af2107201cc01d001a09541468287050200e452f89b914de00c46a78a891b6618fc5424025822a022200ec00d04aa0a3414380af0502007401289b916722d72012cb75054e161c59d401d803a28844d68a2900ca009451580898842030a012c065004a0bc44b240258ac60f6c01289f101120ad450e80b1057228c2058c58904b1022611786b2804b0144064808f007a03ac01240658ac6038c0868103022a25944f88a2b011e00f4012c025146210d42fa8065019900964b289f107b60094041c2b7143900962c5822f0b521c4c104401d803a26b451680251451019639a86d280bb00cc061833f068a02fc213865d0125009651089131222009412f838f0af200cc19f83450cba25e42d6878d07c9009612f838f0635007602e8a5f1bbe26ca006c255051a0a1c0578281001a020c012801d00ba26cc2528a6280bb094468a82a71379007600e856b0b7628844d68a2d071e097c02e8a2b1b861d0c38a82e9020627c40478b7f04e5017608a82e8804b020c028800d04aa0a3414380af0502019451089ad0ee228b402e89f7031205c40448a1d049a0ad44f880b11456045401240b1807a00742b583d71b8603ac6e7408993ee) (ReplayFast.packedGroup 6 0x195c358405f80be1a3a075c663113d02e61898d2881670c4c1f340898d4a34ca041c5790aee3042037cd67140d01a632b88d680c3073c6cb405f8eee1364020405b89aa01ea020c51f0c9613e45e38be1035a3244338403f9a9a077a01ec17f00f500b632b86630681009623d8ddc804701dc171826a80430dbc67b401b84ca022442b40158b7a09c42c4871d0e6a17ca001c5910005000625884a7002a009401680010436006c482823b044224fc49885b30b2e0ba42358c0907e9006e000821b005a009400a82e909ea129c08b811b0a95000600089350042006c011890500b6243a010c025068a00b44a38025002a000449a88830082241c01e82e904ba241412f8021127d00f627a84a7022a04442a54021804a00842b88015000224d4174824900be24c2016c001126a005401f82491262097c49f803d120a00842b8801b005a017e12881f0807f251c016803d120a006c01280210ae200540f887030e121c34362803f126213fc2598af30d5d00fe01f83fb127e16cc17483d101c6017a01ec02d007a251c0128015000224d412e8857008236d44834041852a19fc4a0402d805a086c4a38025002a140427f84fd08f612cc2d986af05d22bcc4988221120a01a4083810d00de2f5a016c03d128e19fc4a08021000224d427e847709ea24fc111823b1262241402d890f0082009c0168907127610cc14a847f08222232020c001126a011c020801480b711dc23d8181010501060c28914807b00943588946804b0054000893507362452010c945000224d400a838f00420d1200ec1391195005623b801500b6251200ac93311060a3c14889071282000449a80150722245200acb9108ee1e7449d8145121e11fc08488cc800711e42ba8d24800300544988003121e00044828061122a00744998231016624fc0128003121e008c0308915003a24cc11881e9002a24c40008905016624fc6b187090e96159c01e816d008e0c2423b847b0082250414880eb004e042c0098ce5111e0f4405c8139077e0e9c49d40eb80820ab410140b388ee093c09c885e80c300044828003121e0054498830908f211dc40d8bdd003a24cc1188061049e261c42f893b08fe0c444a24061927e00944a384770cfa189201ec01d126608c4431401d80022414001890f002a24c41848477022e0e5400e803d00b7008431240258c7e251200ec24b056e140427f8477096a165c4c382b51af6095c49d85d1056615dc49c81c9128a11fc452883d069a233a000c003121e0054498830908f211dc25a84a700a208dc0b8818f1006205c01289450e3611fc384893b0d8a00f42cb824d0af224cc00e856100b6241c076828f000220241e885db076d016e49981e912820a441568808803b11dc01983bd003a0f4449e80f1000100f64a2863f127d00962538003061212d4028818f121e05c411b88030046005449881e90082250415887090d8a02cc483814b121a00f4030805b01d603a449e893305460934012893f07b224ea0a5c051056a11e423b831104d502ce11b804112820ac438486c50006243c0b880a5002e243405985830886008633e8946800711dc23d8145120e00840a58147005200dc0b68905127608dc2b981f10e121b1400b890d000602ce49d8907002a24c40f484fd09ea25042198295082221ec15a82ac800711dc0a3816d061212d4253847b029600a40c88905046e00dc49d8573028a241c01081f101661c2436286cd00060d14084c67f128d02ce1cc89468007005c486847705020a9449980ed00b6000400183d7016624f41d08108840701044a0890709fa13d44a3867d0886160c49d8433082221ea0a2c02f1a3501063418404802b0054381870d0406087c10382050b1a01044a182c31219042608487f8802b005410f84770289080e1018309096612d418241458ae615b42b8893b128225143ce89071b320a043418620802b357c00a801b00462414487891508ee11ec0be814488b3129c254444793fe27941428ae8885b27fc580440d881a0a3c14982851559103620689cf05062762206c2870522271a0ffcb6b03fe3042202c57d08850eee22e88f2865b0cb44f58b1d081e2c7a196c32d164610344f7432d881610444f64327917622cc22c87e8862315dc31343038f7a1512178c2f106062acc1428aa886070a3c1448ada81cb388c65f4017802e039214cc29902cd0bb628f821885af058427042af898e380a14ec4d51045061608b8184847311ec11c429796e20c9a117c665045d0126335804882d70ddc0b5427f853a2cca050c0a1080909ce3318bf6847f13644364239896a0c0a117c637093108b631e8720845714846714229806a050a113c1970d59085e10b8304844b009c680421d8caa06641c581d7072a07343f3883f01560d3c0d786eb16a61cac5f681b906461a54064826d180907ce09c881e837f19945f4418b852a0a24570418796de35d2097c32d025e2d7a081c291052626b2063c527091501d62fd8b1280e7031c03a821b02060e3c1c48311052e09fc2ab855b02ce01cc013822a80e7031c081838906220e3c13f85cb0b8a156c2ab82ed052e0e4c03a8073030e287456b8ad305220b5a0c3c393002a0e3c10d8a3504420874532856d13c6284c4cf8295005a001c5ad8b0907a21c242088d2280e70e3c10d815d00e6089c0c3818a8207))))) (q (q (q (ReplayFast.packedGroup 6 0x2b9414489e280ff01fc062c94d129e027a03fc231051e242c484809e80830e541c8839906720cf4020807f069e0d6c062810f105607340e881d510061f4c43084230892116c22a885b10ba0eb4655410f84622c44078c29513c503161cc8391072a010403f835b069e0314431823703d603c4085899e81e301fc1ca839906720cf433580c3080e319c32c865b17462b8c07880bf00220be4553831f15c903c6005802f004e00cc17c899312c6186c4cc40c5846220ac0e882d680ff0e541c8838b07320cf408780c518ce03c403f80c303ae042c60c812f052208c44d285e9142d04be4cb8a0f046e17a2078c353052a2c12062c39507160ce419e865b018a0a3c15882b7012a1732062cb05052a0a2c03f8ba315b901061ca839107160cf434286790742031417580f1074e01040978231046e25245828997052a01fc0bdc10b02f504be415812f03ba3234430412f905606643e980ab00fe04bc42f8519035e1d44375412f91de135426c81e080ff0adc4ef40418c1e06cc0e681d1008208c410f8237160a2b3c4cb8295008e01fc01389de81e30bac0cc86790d0a183c1c8838b06720cf41a7831f008208c411b812f01e20294161853b072a0e441c581a702d2024c18080bf095a009c6b5898f1a76081a161c30f0ffe36140c5c83f0a2605c668481ae81e3183c1a7833d07160e443428679008204bc11880f0825f075c0e8830f0ffd03c619e838b0722183c3428679069e01041ca8399025e03c43e8412f839a0c3c3e580f18156278a020c199105614ec0e681d103aa05a440187d310c20c0433a842308aa116c256885f0892217442d88ef0081031619e8339074219e43428655072a0e2c1cc839b156204bc5af800f0022002c0b283b7069e0314118882b039a07440ea8d9510061f4c05f8861058603c421140c5872a2d7c005801107420e64062818b077a0a2c508821b017e075c0e8810b0ffe05c44ce40c596b2253c06243bd93a602fc0e8810b105608dc4c743b7874e03145ac82b1160a0a2c56e42b185220ac21d3c9550522252a1cdc395067204cc5cb8aa704da0e6a1d0c39507220e641ad439b83320c9439786f303520a3c14a8af48623274455d8285155d080e33d8339067a2ddc1018311083d0ba61ca839107320ce419e8951158a2c0c4a9828305d22bac1b3c6870cf6027a1b2c17d0052050a062c02501890d6e1748b0286a70a3c1498ac686970e541cc8aba862335fc0e88d3085d32c6c1488ac485630a0c576426b8b0a2dd20d3c4b509660c02087caf9162e0a4456040c5825e1422040ca0d142a0a1c50540459b0a0ce43538525008a136c59a8d4d0b9e0f7c6218081021d01166c28339008a0f7c62180c4821f1f2c3ef87d118be1fb2062c81b113e2104034cc5f11b1011625684af008a0b5c1898d2c808b129c02283390d4e149429a81dd00d20ac419c82810cf6027c71140698a4a1a9c0ee854f183612bc2538045067214d4140810f05d219ec0348b771c0a0314135800b034e1702174c33905631a2432d82b0808b0ce435385250a6a0a0433c868305d20114188834b094e135469d8207081a024c01380bf092a03121a5c6831b0a0ce4353852505020b3461c8d49069607746548ce50012009c3d7835308190c46353852505022cd46a680c30565020645d88c300322102022cd850d4e011426d83f3069501162bb8b290b2a156c2ae85930c4e12940408045169d0ba6341867906721a9c292853505020b341748d3b062230e46a3854f094e12bc103840d04d616cc1898c3c84d714d40498281059a09ac16b846908c60314284800b034f0f8c0d3426b862609aa188c33d11061a0c35382cd03ba0e4415980c3166a30f416bc2d70fd10ba619e88830d06149433c86a70a6a135425288ef04120aca16bc2d110c50b0e161829105262562161c983051e257215bc9e705222732159c2cd15960a4414789ee85630ac45178283051e294c5d189be856300345d1810281031e9c29084d508ee14d43d7808108ce173c1f68dbd0557045427b8d58854b0a941cc839714c90a9654b839516210a8e1ad85ad0f1e18e467f42718bfa18e470a425f86c20b5a07ec05101f9097631d816908be0c12128c251046e08f455b425195fe08cc561424f8ad2154a035c31900d60622125c5130d5a1b7c2a181950495093632885b90ce5092e0648cae849307743d642238a3e0aaa110c6630669086e2068ab915c20a244f0421385e235e42164207965a37ea102c8730da9080e0498bac83e312cc25041e98a5214c20c8c16906ea33da0c2c51f1969060612087bf1c1505fe1c9839114d503ae530896f01da26ea034c5551b5d017e29584308083149c655402d8d36180200ec05f103601a4075802d00be010400e8185030234d40bf41859b76205a0c0c36506ce197c33184d31a7a20f45f18309061e18ec6f6820f10bd0106016836500be03ac034865f0cae198c27c80410302134c468836700b621040998e0117c60c243d8814a8303017c40d404180be206c016806901d6066428f8041095e135c45986e70166218a0bfc8191a7a23220a5cdd91035046e0cc851f0b4a3082044c4d5144d017e03480eb005a13e404488d10332195c02f8d671935045e1098304808301046b2411580121d6a088cddb1bfd04360b088e9060d04262ce8306820f) (ReplayFast.packedGroup 6 0x1a0435386a30cfe0e4c1cb809f02062354008881f1a86144c0cb8be7035e1e8c09980a5015621cc02b8b59169a059c2198cf30fed040e04f86a3008a2112080ccf5169103de10781ec81c305843d8820f100a0c140968642813f011403f86a700e723446468840802301fc0cc8045000200441c686a3072e2364039884080d3003408180f714c90046000806906260e3c008809f001a08140808102813f0044022810500d20e3c189807f0332000419c829900ae029404f8dbf0315027e0b6814701c10046022810502da000419c833d0d0e1a0c33d809f16b22d9c13f8011022a116451380e19ac220f204fc33d00d20c4c6bc867b0d061a1c022810502da0e3c00083391236039452c891916ee027c214879d01c220f2082c06918860e3c1c4807f0332000403988d882070034529410194ca0a9c07bc283145d038609c8bf5050627f204fcd31083e3062039c65519be0d3c37c8a5d0e5a0c8c142828705060aa2034c001008a01a453c830f10560b840924069988601a403f405780ae040c517828f137d015e510862b136501161b180730a4a0cf407080010d4e0e7418983df095e070c283854d0a9e11246aa80df01aa03246a3809f00ae0c4c26a81470d4e00042928d47008a001c4fe896b027209ea02bc8130f96205440180ab05a2015c63486d901ed01ce04f807f000201cc40c8dd107ca037c3e5819f102901ce468807f0332038400083390a2630a43bb8bc7035a06bc099810100e60aec6e8410180020cf4052887301ca19fc14d8d7881c30e3c0008163067207b400082b51ba102fe206812e813f0d8c6c288d100fe000404f876302ba0f8c3f4409f82ba071c0ae83e301be027c3f2845d189e22b204fc45508a2313c3f04081832a2fe203fc339113d01d62948b4d04120ea202cc5290921011e3d8803517350106223842c805b08246084001867a220c016833d00022d341ca839107160e6419c8b6f16ca139c0fd8d7903f20a9c0b38559001600ac17c80410332016403a84af02c20f340c3804680eb35e41538059033231640fc802b16de2d942738b4d060212b40c3818f07f2011e023885f061e205a02cc4470425011e02388031026169c5788a1908fe2b7c4f44047827219d4040863f143101060fd855903f2002c17c802b02ce35e4273885900820c042568187031e226c4078139061e0202020c85903f200ac2738b65169a12bc0b08169079a061c4078837112a226c187819700b23262016c33d00022d34621839107160ce43d88b57005a0104451889d0a2635dc3ba877717da2f1c02384af02ca05840b48229101e20dc2478197090e226a023c38b0722083c3d88631072a0c1440286370016339c10082c7058a15ec2f68c2d0d1a041427786ad0fbd0106020802d867a0ce4000838b07221ec45ab820f04720e541cc85350a4a07740ea80470c16201417c8689095e15642ae855f013e152416382c5087e00b2023c7b1041e003c0088165052e0c1416382c5095a038421f854880830cf419c800107160e443d88b5705d6083c5a68c43073201d446a863100fe2064020883f03a205a40f687e7060a011c09680ab095a123c21a88c880ff0e441c58161043a20142858519025a12444644075867a0ce4000838b07221ec41078b4d072a0e6403a81cd03ae058418288050c6e003c008800b008e339c6f482c7058a0384220843f00be0cb445d4075867a0ce4000838b07221ec45ab82eb041e37e42898199067a00045a6839518860e2c19c8bc70e5a06b43d1868f0eea2fb403a86550c620c94346826d0e8101d609981f3117e233c1d6849080030cf400088828007083c05f400180020e541c8838b067a083c05f807f00020e541c8838b07320ce419e82b30d0e1a0c33d80750006031205fc263017e042c0138ba8818b0a0c14789da8137043c55d407f87160e441ca810100fe1a1c0008c43067a026c1328263058a0b1c05f85750b2216fc2f28601087e110421783f10b55026e107800080ff040433d8687072a0e6419c833d0189000e5b3809b04ca0b2c001807e82030e541cc8b11072a04041cc80f1069504be10d812f052a2a92097c9c90516274a080c101072a0e6455d8ae505160a9205fc263017e0b12080c12f067236040008395071604045ff412f86720cf45d1855f00020e441c5804705f21ec205fc10b044901fe344809f0b8a36841f040418caa066c1a78ca519bd000619c800110b2000419c833d10f201046c281cd03ae227441b87df0a26065c05581708083000419c880f067a010443c4075872a0e6419c833d06220acc496892f06cd0006621800111b1011e008800b017d00061ca839900022aec023807503ba07444308c8d105501d619e82d71105011e19e838b0722000444182d1008e0d3c560823d12fe01d408587e880eb0e2c4958929072a0ce419e89cd07aa0d9c1a94047867a220c16880470fa2075c02087fe808f07340e887cb00830c3c1744001867a220c4318041067201fc14f867b0d0e0e4419e804704620a0c1198937000205ec4c84047808201fc17483950732087c11b894f0cf61a0c343839507160e6419e8075008e25240bd8996808f0d3c02340758d0e0514101404788521e7403a8ad3133e20f4023810b004e08943cd407f808219ec343839507220e6419c833d10c601fc1788231021f)) (q (ReplayFast.packedGroup 6 0x16c0078ccd003203662ff88e4801f003c47040a186162dcc431406d8a3e2efc6108848801f11dc26a8c710c760ddc6668b730d3216642ff8547001e2ed41d58c1302fa2e22007c16109aa14d423b88e9021a003c4028b5f1be500f6625854706da18ec70b852109aa14d42ff803d18c60f2c5c0814305ea01ec14c817d01060fda01ec1610a42135429a8477021a23a417a803d060900ee01d876480b733b41a4828680770df402d80e303be00ec46b80a106fa1aac3d3844910360c3426988bb11b202b417f860f157e01b446140a191ae206c0d0830d09a6236417f860f02d2036a02dc03b0fd20df435587a70a4213540e18d4d08ca0474089837d0a42051402d834481232d34226405b8a42135429a847704ea248c0f4811105b2157c33282aa80770df401d81df0a4214d423b805b0342198c62d8cc31c2d016e0ef852109aa14d406c403b83fe024446b881b032e0df40a982230266148402d82f51c16178431d836d1c2e1354331814302d62e043d78d73007605ec050831b05fa2bcc15e81e90689028610782e304cd02460ff80a1012204cc110882708d2054c0bb86e30dca2d4c5e38cbd0192134c1868c6b03520b340914221822a148426a87af06ca13dc3cf82f304e5028628f8197012204cc0d686ef183e05dc40d40918cc602447058d0b01420b0a0ffc1d31081067e350819e82870dc45d3822081b7148426a84770a6a192453e822c81b3316c06d80d9157e06840b4863b0cc6385c138827318a20d1415c82bf05e60bd40ff81e902850b0e31d852109aa14d402d82b90c1205aa108c20f04221ebc6b98262857311dc5da80c7079e2e1a097c51d0676033a069c51f032e0d345ea864d0c1e382c0998bba812311a4290847707fe04bc06981a3012225ec5c042b78a3e2f1c5f08d1917950ac661a86a10386077a0f4cd6b1ae60ab20e8c6570d2e18ec0b084d90f5211dc65385f70c3a07420cfc37b0bf1056e32b852903d2309460a403783ce067c3318bb3040e00dc2e482bf0a5212bc0ad867d14f908b60df8369045a052633381490ac1037606e8b81025d0aa60dd86e8853f183c24641418282031a14dc4e511b50a666018e14852f2f1c5f08bcd1ab50a36287809704b61ddc1cf813317c2118424741838a1e096c0c180970eee04cc277839f17c22e643384097815a025c287428b975e171a144c13f028233d211fc3b1091d07460e8823e850f1ce41c04285969a1e9213fc3af091d09ee5da8457182509b62898bc884cb17042f142558c4a1aac6b38a1a84a315440794249819217b416682cf0592224a11ec32906560c0211cca81070d08de6c885ef0be21db2118c5ef0be21e1a112c841113e19543a883210e6e0bac1c18db703e5087e0a7852c843b0df459340cf832e0d34067888280cf019c441421b81be3342109c3750fe108366a58484840f06841b787ce83a3074419f420396a619820ffc5dd1b3d07ee0e78c9c82030dec0b1810082b70dcc0d08334801f003c0ad8d1683e70b5443141f186f603420f5c8e711be130c47141d18bbe319a046c28d0119070e23483a483630c2413741a7896e0fba0d2cc070572372a083cccd020e08320cfc37309c500fe01f8d4683370b0418d8304830306cc0ef804882e30c545e04167803a32b20afc0cb0786114c6894129803a37ba077c0d502bd03460b18cf5038d033e05582d311ed02d60cc851306921bdc1c180b5035e03bc07385d2816b1bac5e38b530eee0952051c20f19f60b8c3d8807705e6034447e8e12814302dc20181a5019e028a040c001010206b2048c0b71905019e05581a8806f30dc25d8cd28047198c0d0853b06e6334c0f88b368037073c26e82590f3200a46c7400b82521052004c1dd07821354290824902e2059c17281dd078214840b881b1049236fc26a80230f5e35ac08f80090a420e4c00581451c31002e2d985e7057602fc42b888b04a2266c4d082311301002629084d500461ebc0ee8d6b023e002c01b83c102e216cc5aa8465049236fc0d884770a6a0e4c1c680670bce006c05f80a100120cac17e4009801600242e680d51b19019e0d8838d07260cdc5af82fc804707741e082491bfa00dc011852116aa11946df84770a6a02445c98066812307745aa846519d214842ab80370afa15641e082491bfa008c048403789aa148412481dd078206042bf85590aae3044705803700462d542328ce9012336fc23b8535055619a419b888318320ccc05f40679a0a0aaa011c023062a07741e084d50a4209240b38dbf02f6218c1728cc080470b940ee83c11b7e0924290817b09aa024418c807702b6008c0cd87b500ce2dac05a844c833735cc663418b8b4e109a0b8c1dd078236fc124852102f62d5423284d508ee14d46ea8171017105ee29084d51a1a020c0c0417196d635cc0888dbd0482157c30382aa82cf35cc0ff8de70df5019e0488319024a056c0a08066828b13542f0857f030104be2918536824b075c18c8cf2821f043c5628abb047a2612087c10f134608c44cf410f846e347a082c0110089027e31b801305ee1832022c881110a21e4646882e8023004402280739b0a206a022c04500fe01cc04f4103862a0e7204fcc43008a01fc04f800106ba004440f83151b0a0e7446a8513108a066c3478777178e0b940d780ab0fd9027e0008339067a) (ReplayFast.packedGroup 6 0x137c47a4015903601d4664801516e61fa466d8862802b0054032ccc90ff9005603283750d1e1de43a78777178e1dd43ab872b0a2605740438317041e1ec4402830505d62cac09684ad0192037c6508e1300a2228c0cc8d41014e231c45b83db1b2210f400a84eb0649021e66d887680cb31ec0328cc90fda0194668868f0eee2f1c66d886700e204cc1448c6d1196262c46d4071862e2cf425681a102ba04c40c78071032101d600788d080cb003c1be8c7b1765016e055825103510136061852711dd008e007821c80330de431d81690cae2ec40e381f118a20afc0cd81f50cfe0ab2007c00f06fa008c00c8e07119601d41a680651035006600c87e88077146428e88fa803301d4011800f0032232c44f85190099006601d802300ea016c00c403b804601d400788cb0a32013401d889e809b0134129403b8046065c03a8019010e00ec1698c7a810f008c1a681970032003c19d8883019e0b4c28c88c11b9501866238836804701d4420802300c21a2c0d8806680c32ee4011cd9d0d16206c1868067001e232c40d806111061fa4169802280eb006460088d880c30cec00c404d8c62018200cc019009a043446b406182121e045e380e71a8101360308853009a01d2042cc2711d901d600788cb00c20064345837d103a051c09c825480c30214420804d80321a2c1be81cf06ea13cc030403f898a185c106401986fa0064063809c8033013400c8519007e065c0568826807f01344298075007e021c026801901ae074c1bd80d501de07140e38dd30a0e053c25d846b0d3e17b44138139061a02bc0f5408786fa030404380c79c0e01d2060c087032e006428c80ad009a209a056c1391816131409c841280eb013403a87fa810f013403a87eb198a214a026c08700ea0df40268085810a006203ac8d7013a038c00c837d030202b446c807505aa03045b98868818301d41be80e3030218ec59e81f280eb065c1be80e303021374299816101822dcc03a88628183131430b8bd10266146414b8d5b0e721b5c37786f5070e1d9c3dd8309090216040c7840b01f901d630b830b0182131430b8bd10276146423a838700ea1cdc39c86330c5e2d045f084810b0209342b5876c81830c2c2d38493070d02b630b85190ebe145408d87b301ce080a04ec8d7010f006401f808510820df40fd8340810b091440d403f807e236a030c6ab00c100fe01f8019001e0df430b86ab10aa073c6ab407598ca191201fc019120609144144023861a04e428c84c518d60e1c251815102aa1ce439d8bf1178e2d0460f8c2b0c3206a4093817307b234e200cc8cb001f0df4011800f009a006201dc34d0349003e0078019032e00ec01f889f02122f1c6ad88ba807f003c00c834d036618c4345803b113e019c6708cb10f020c24461814f0192069c1124019801e00ec011889f188e0c241378840801f0df40118521010a381c0078075007e173c59a87e911760064461403f80460df40428e070fd21354290800f004601d42a4837d010a381c0cb803b010e00fc46c408780ea361c45988d91186195c31d815e810b003c01180751902210203ac6a111b100fe0e8846c8077008c1be803f0076013670387e8807f00fc007804d0076016e09788ba809b003c63e88d8807f003c01f8c130cfa2cd201fc00f009a008c091865d08ee00fc01d834d1166037446183c308a6032c2b186fd0e021d743e48438807700ec420404d8046308c3f4403f8046003c63e8123184600ec32e84770ffa23e442a80dd11fe114c2c3403b9772008e007837d0a420134011803f0d42206c42088d9061a016a011c81b061a003c0438521001e00ec01188d90c6211dc29a865d034214240268b510fd2206c24484d502d20dac62d822f0792052404e856114fa13c42e1833b0cfa220c03a82b301a5013640d830d0076003c26a852106fa22ec459804d1082016c46c86a10cae30d42a481df08ca230c150889f010a1bf43ae83d30895013640d830d001e0134043c19f00cd013601d881b198a22cc45d80c102d61fa419380ad0a7d008e3508022807713a41be84d5001e00ec158804d11b2016c420404d86fa1354007803b05621ffc043881e807700ec22787e8807713541be80e30076077c0078c3316aa148423b8535009a304460a8089083204ac33b85088077003c643881b061a00ec033c8d9188e227a026c67d001d00ee0b4800f09aa148423b85350342316c1b5822f1b8e032401e84010c3e158401d863d05e612f402687850676031c441813305a602ac03386f10cfa1b6c2a4844901f105ae058829c818313542908d6b018204541154145871e05fa0a1c37904b905062738186811f18ec047413d86c205c2093c519055d048e26c8140821b193428f834d19761f045f08673021a14cc0cb8631165e126c35d8409036e1f1c37f81b901ce2f1c0d6801f0526022c3aa81270a2e04f208ec4cf02dd044e20381fc8223146c20b410d8a3e32e2084c34f0939036e28f8226801f235c3b2800f00922fac42040d3861a0e1c39c873b178e1dcc0338c4919dd021e1a68631170a05e41c081330e7610ec705405b89a6065c4af834d0c1e3784043403d8a42135429a847714fa02240df86490346059401dc1490c7a0422007c8d7001e00ec0e7884101a62362007c8d700760df401e81d9039e1fa400e88410142))) (q (q (ReplayFast.packedGroup 6 0xa4140801b108100be1cb805680530a0440080390685009e62980da802f1754088401586561ec2009c883002a004c01088d911a2005c19b833d18be228200bc1970a3e0cdc00b8797035a1e5437586ef068e134c5a98bed183e31dc65e8ccb05ba0c3c06485ed17fe216200bc153032e04cc09c88cb0012009c70587df0c1e1dec3d987b916a62fb43798cbd1a42332c6ad80c9113217b422288968027234400b80210026206c00a802f1106363c09988cb0a32065c0d686eb0ea200a419b88a08053363c099802880671934318803f098a185c0998427024a341a017c02f110500a628c803e80270054010881f110a236c28f81db09ba065c6c78259026600a40d68d1b0dde1d9c3b58013119500be23b8013866e004a013c75119d5005600a8017802e0082011ccf903d9005e19e8882802b005401088d11082235c0ea8bf9032a0fa401c80271105005600a801700460cf44484023802a008c00bc883002e3614010c00f1151005e19e8020802b003c00a8887002e2034419801b86b20d0a00bc015101220d4007801b110d005600b802f004620fc1b18169104a0c5420d8c61039a038400a88cb0086313c25f88d30a3223543268861116218c430b818a80630d8c18980f6805f005c19b8023801e229a00bc017004600bc3ff84dd03b6363c12c81330052346c00988cb0bd6210c3b4806c8027363c26e81db04b200a41ae831501c20b740b085350a4200245aa813f100a08540098dab04ee328c1f682411be217846f38093055900be00d881a804f07546e8835d02c613cc00d816905ba135404480d11a922d7c18088050c6e0aec6b781e88047008c007884a80470dd401084dd039e13cc0314021801e204200bc337001e212c0078bb91041005626c8042801f005400b815300ea1a3c3bc8c1f0b3e0c343bf873f070e065c2898777178e06bc076837d001e05b40d981e300f21fa200cc63d022d005e00b8023108200641be833f002a0c340b6800f06fa0084103821f1195008e0288841002a05b4011401786fa006400b833e80431edc01b4017802a05b4007837d002d0066007801502da0df400c81e30042134c18680270cae18ec66685ff00ea144c017875900f20cec44c81bb0fbd00be00c8840804f009c00a802f09ca2362017c01900420054186884506760182013c00f002a00640da884e8033003c1be801502da00bc00c81e70c76140c08385ed00ea1a3c3bb8bc70042144c5938213113e230c64a8c0d119604cc013815b1176135c20e88b2805f003c1be801502da2c9c0244027837a05a41ba819d0a0a13ec2ef80bd0866017c1da81190f0a13dc10a804f0956056a00cc16906ea18ec007837d020e00540b68213033a141c0ca8b2700420c346e8801902023144160819b014a009c0198031005e0c1c1338b5f0b4201644658c2b0dde06aa010c021006a016c00a800f06fa1ac43b28c4b0536210a02dc035001e00540b6837d04d22c9c00a8085120500d6007837d0d620084347877f0e7e1dd45f68015061a05b41c38bf3059a0d1c02d81e314f20df41a0831b063a312c10780351516378a02dc01502da003c1be8269164e014600a8049861a019a01ac37d11462c9c0f1804910890086007837d0d62008462587648043003c00a8021184e2352010c37d001e00540b6802111d624045928b2710a1008600a816d001e0df444e88d5021a005e593883e802b01d434787790e9e1ddc5e3877516a6144c265881b006a005464680b50eb20d246a08c0d17be198416f830b003e04cc0ab8159059a028404588670fda1adc35a8ca100421b3c36088b70b42033400b83da802b227c00a881b001e0df401a805b062e2cf4028806480b7016c03a833b1106162c431406580ea206c336864280b700d403a80151036003c1be86b118960194007837d0d62312c02d88d880cb0da4032834d00a22a0a032c37d11b60124028c05103c9016e3478775021a0d343488b0b1c3a2194124838480a30c5c1b480a2806b0054420402180ee2de200ac81b002a01d401a80210a262fbc66487ee806b336c347877f0e7e008436e87790ee61dd43ab851317de057442c8375062e083c3d8830503da12b431b863d025a2cac65080c901be00d444a889908ba05341bf80fa806b083c5f784cb0c620df432383870b420b34693833f03ee158413c82c70bda239421e88dc804300840e587e880433344064821b0d1e1dfc36e873f0eee2f1c0ae802105a602ac1258387035203cc22a845d061204cc0288b47115900860ae821b00420cec01a8cd101921a3c3bb8b41178e1dd45f687570a26132c318807102660a2443f887d09062f6c309856f0a26096c0d481ad18da02a427682370d1900d6347877f0e7e08e4185803480430df40108344806b1a3c3bf873f0eee2f1c42b8871049500861b7815d183a0684140805b05b60c5c10780710f6205f40968263006a008202dccdb04362194347877717c21dd45f685130c9a2f946658c4d05da184442e85ef10be17c426c828d049d005640d801500ea162c0328c7f00b62dcc3eb405b86f616a4347877f0dba1cfc3bb8bc70b16144c0ae824b05a61ab422a845d070e065418481c90192016c26f8b7310d50196032868f0efe1b7439f8777178e144c0ae824b05a61ab436f845508ba0e1c0ca83470612072406480df00b6) (ReplayFast.packedGroup 6 0x7a01fc60f0ac900ee5e7803989de193400fc0510ff9002e18a835502c2098401484d908ee14e400e863b001604f412f801f1c2e095c02685ff057a23a401c8c13007e179c27380be807337ac6b780be80630e640b34029867a00244688337000900966838a2d007608d41198970804716cc151855505462e0c01f400b86c2007400581c0800b235c01180051176227c3d58777178e35143ba87570ca6010c64585130812103c46c8753003a0d8424b81c10bda17fc21b88c28017097c31d853902c231140054005800a227a005c5ff11d1001646b800b000a322c46c801d195a00c4293801d04f6194c0cb85130c760d840dd81c100521df422e84c90eea1ddc3bc87630606016402487d50e562f1c3a781330c1e351424880a7073e0ecc1c984af0ad20d8429c8df5011e0bac012859b064a15845be85bb0c061c643c183c50b460f72014c5ff115900160028837000a210c01c8029006100e600580310a4e001413d883b00721ffa014c4d909960122005c89f0016235a00fc02907f9002e01184cb187e1dd45a9877717c22f1c3958199080e00c423e86531a8a326c02c8043003e18440058cbd026a023419282ef0e4e1b3401a8cd68017007c329877717c22f1c3ba872b03320234005832480931f5414f8058806300ac62188cb0982144c2a08775004623643a8807e8057235c289802b00620d5c01180490cc618ec67f81bb0bfe230a024c8cb0982144c01580310a821ddc5e3802301b6232c26085130a821ddc19b804a806300ac0028513006222844218c8d11b600741b0863b05520702018c049006200ac289835d009e007431d81c103760362027c049009e232a018c8cb0982144c2a0877717c2001401885eb184100ae01587e880a70d54081404b80962212015c02b0672014c6228055119634fc011405583ae189409981251ace16cc6838a8e80a7232c011850d0eee0484607404f8a1a1ddc45088a300972f8428983ea8057227c0158c431196249446b402b8056227a018c005108d00ae46580050a7a008c646892511b60cf40824023800a2102010c51303050016010800180020c5402a8001039a05741af81c709e6058c00284d119e90016289800106b20c540e6815d0a7a0014465850d0eee2f1c01181330101008e0e6815d06be071c1ac831502c607b402580ff17f2141c5db818d0312137c6fa82f916be156404f85ab00d600ac15a8cc110c500161af81c702c61aa401140018042000400e8cad07320e4c0a14001800a0ce4002835f009e00c40008162809f206c002889f03322364136881b026604e4465852910c630a43bc8773099a144c0a586e71a5609f4459400591ae001418e881b03662afc46c8c290eee2f843ba8bed001e30ec66583510e6601c4461400591ae2364037881b099a001402c889e800b206c5a188cb06c630a43bb8be10eea04cc002804f165600c4431404f82d219341b18bed0a26037c4318313041e0c1401a84ad0c5a08645df868d0b6e183c24788c3073e17c404b8062800b04cc0b4881b1686232c1b18c290eea2fb4289805300ce220c16e80051656227c64d8ccb0dce183c2f688b3009e34ba002c137026a30a43bc8c1f0eee2f1c3ba8bed01be227c4618c9b199631d46a2806d02aa029c002406f80de1fa2038c06d0ef501be1f2802080db1854308823080c72f3c031804280cf1dfc36e8777178e02ac03282d1077203ca021c51100850096012828a80cb147c35640638c22093a030c39701c9017e56582b301e20a9202dc09b018a0c4202cc0990c9d01560e6814280a3147c21087aa809f135c11f4049924a232a021cb0f0f5500fe26b827e80731eac64d845d00aa1de43a78c1f0239002601c8129001100e60218009007200fa021cc01001100fe6258340807b37ac3d840098a7a002201dc96b14c608ec510403788ee00da01cc00f115214f43528008804f3064247401b8a4e020a00bc01708b60eea00bc7f30fe9004e2ac855f0bc500462bf85e28013004c00480110041002600d80130012232c28c8139002e009c1408345068600e446581390a32131c0b681470c4a286c2f5819702a606b450486eb0dde07741ca8b53183e37145098cbd01d205d200bc01b0026002400b402791aa00fc469401785020d143128399119604e40b6814700dd002601d801300362344140834500120d0c01c816d1082054c00b87e905020d0c1a2835511ae065c32680271786183c01e88ba802f065c26a88db0fda02ac06d86eb002e2d4c45f8d211b0e231a01dc01305020d0c1a2839917d60e4c1c68397003600ec46a88d3107e19340cb8bc31172054c0cb88d30a3e05b42698631008604cc0d686eb0dde2d4c5f68c1f197a332c63b80c90bda127c6f240438a4e2ed44588bab10c233ec3d882f500f500ee140834507320e5c1a185350a421354004809116aa00ec0268425066601a201dc4770502039402b8331006f15fc1324035850200441a14033850a07e200dc01b11a100be26c8b4d04120bea014c63d042d006e46c8013004201cc00d881b005e00a4465803b006a311401988d6806b235c0ed82810bce22ec3f485d5022500be61188d70fd200bc6b38026805f076c26e85230a9611242978c2311ae1fa4461864d0156032c15b86d701ea0962014c1db050200246e480910186179c017401b8022)) (q (ReplayFast.packedGroup 5 0x289c2b086670346171419a400d801a05141c9866b000a14440148011097e135c32785b30eee2a445e385b5032e06bc1498db100322a5a008c9270052050451a828f05220a0c4e28a9714b20e8c2158331006d0036335800506aa001c2888029003614e40b38e17002212fc5b0864f057a0b043bb800d178e2f8433984ef035e0294030832f072e047a008c029028219ac00282e506aa00a400f801d00d20e8c21585bf002100761958c5c803719ac0028355000e14f43548c92803335e451a40078cd60014011831319f600a40038b4d001619ac011802f0031001e014800b000e19ac002801906c2008c189801d0382059c31d8539072e33ec3ec853d03c219ac026802110f6149c00d8bb5022a084200dc20b0a7a164442685ab1a1a006c247819308e602c40754023800e002c29e81e10052215c3ec802302820cbc5b284d711160172011c007005200640b3800b0cd600143ec839306c200740e081670a7a07840148857072e33046e680230b66304c099868f04b61ddc6078830800f006431d8361001614f40f0866b005200140038313004a2d3401984af1bea2d841798deb048608f41148d6d0fc500ce0148b4d005f0c4c1b080b30f6205946f58229091d009600383130cd6001400c801d001614f40f08cfb0a7200a402682e1003d001e00c8167072619ac002801906c200740b38539001614f40f08029004a00bc26b8006804b070431d8b4d0282139c5b7849116c2149c15e8af30fc5001e00580070b6619ac002801906c200740e081670a7214f40f08511005e12fc5b0864f057a1ddc0068bc717c219cc27780650fa60e5c012402f805201341cb801f8052015c07283a30662149c01b4019802e19ac29e86a9001607840028355003e135c00c866b0a7a1aa40f080050052050451a814b14f20514148828f05062a5c4e28a590746004c6b7842b08520254667401f8cd614f435481e1000a0d5401f801986262bda005c00b002f00a4441400b89b2002c62a8017194201f46398031026619ac014853d0d520e5400c860f1826179c061805f169a1b842bd83c6803306146fc401782c2002c059866b0a7a1aa426c800b18aa00a418a803b0c1e006401782850a4e080400b84730af607ba00cc00b0cd614f4354800506aa0c540b08019003e00a417080b90006381402f401f8cd614f4354800505c2014a005c66b000a14f400586a9003e075c622803e803f19ac002800b003e19ac29e86a909b200a401980391826179c0618043072a017a021ca35152e0a544e240398cd614f43548039007e16cc6838ac9072a2c341488042807f16cc6838a90803f183c01f8bcf09de) (q (ReplayFast.packedGroup 3 0x33ec3358005001a001c005853d00520d54189801105ce0e743548e1700262d3400a8527002e09ac0134017840a0cac15f82fd048e047a00acb4d0059004e1aa8313002a01a2006c017001a0e440068031002500462f385270021004e006800b0cd600140038511005214f43548395002612b425784bf047a193c3bb8bc7003235e4153814b0081006602d80a5021606bc08781971059004e01481410cd614f4354800d000e004c2f3805f0216043c431401380520504335800b0a7a1aa40028355001a001c293801100be029408580bb016e043c3cf826100f604cc0d48bc70eee30a4403401180262e546b7857f14fa) (ReplayFast.packedGroup 2 0x400488d08003003c45480010006310c00280290a7a00d402240058672000e46b80030cd600aa001c0010052220c003800d0cd600140058013062619ac67d831306aa00a41cc8003169a00f4023848e800700a41aa831300220b9c001805e80270034189866b000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18814 : (runProg 6 (evenMask 217) (s18814,get4 s18814 0) p18814).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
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
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6281 := (m.poolC false [15, 54] [40] 0 0 (by decide))
  have Z6283 := (m.poolC false [15, 54] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h26 h30 h56 h60 h64 h78 h87 h90 h91 h94 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4453 u26 26) u56 56) u90 90) u120 120)
  have u81 := (R (R (R (R Z4454 u26 26) u56 56) u90 90) u120 120)
  have u33 := (R (R (R (R Z4455 u26 26) u56 56) u90 90) u120 120)
  have u97 := (R (R (R (R Z4456 u26 26) u56 56) u90 90) u120 120)
  have u14 := (R (R (R (R (R Z5123 u26 26) u56 56) u78 78) u90 90) u120 120)
  have good : Claims4 f s18814 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4933 u56 56) u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z934 u81 81) u90 90),(R Z7183 u16 16),(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,(R u109 Z1924 109),(R Z2834 u120 120)⟩,⟨⟨Z189,(R (R Z5438 u26 26) u90 90),Z189,Z189⟩,⟨Z1095,(R Z7375 u16 16),Z1095,Z1095⟩,Z2176,(R u94 Z3200 94)⟩,⟨⟨Z381,Z5868,Z381,Z381⟩,⟨(R u91 Z1409 91),Z7648,(R u91 Z1409 91),(R u91 Z1409 91)⟩,(R u109 Z2324 109),Z3467⟩,⟨⟨Z605,Z6788,Z605,Z605⟩,(R (R (R Z1648 u16 16) u30 30) u64 64),(R u113 Z2555 113),Z3765⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5017 u56 56) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z992,(R Z7295 u16 16),Z992,Z992⟩,Z1982,(R Z2993 u124 124)⟩,⟨⟨(R u65 Z239 65),(R (R Z5606 u26 26) u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u94 Z1132 94),Z7406,(R u94 Z1132 94),(R u94 Z1132 94)⟩,(R u43 Z2223 43),Z3293⟩,⟨⟨Z401,(R Z6283 u16 16),Z401,Z401⟩,⟨(R Z1489 u30 30),(R Z7836 u64 64),(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R u109 Z2356 109),Z3547⟩,⟨⟨(R u109 Z660 109),Z6843,(R u109 Z660 109),(R u109 Z660 109)⟩,Z1742,Z2628,Z3858⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R (R Z5243 u26 26) u56 56) u90 90) u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1008,(R Z7316 u16 16),Z1008,Z1008⟩,Z2038,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R Z295 u78 78),(R (R Z5632 u26 26) u90 90),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u87 Z1193 87),Z7445,(R u87 Z1193 87),(R u87 Z1193 87)⟩,(R u43 Z2243 43),Z3352⟩,⟨⟨Z500,Z6434,Z500,Z500⟩,(R u94 (R (R Z1568 u78 78) u90 90) 94),(R (R Z2458 u16 16) u64 64),Z3620⟩,⟨⟨Z772,(R Z6929 u16 16),Z772,Z772⟩,Z1784,(R u113 Z2712 113),Z3882⟩⟩,⟨⟨⟨Z165,(R (R Z5347 u26 26) u90 90),Z165,Z165⟩,⟨Z1034,(R Z7337 u16 16),Z1034,Z1034⟩,Z2077,(R u109 Z3145 109)⟩,⟨⟨Z348,(R (R Z5728 u56 56) u120 120),Z348,Z348⟩,⟨(R u87 Z1232 87),Z7574,(R u87 Z1232 87),(R u87 Z1232 87)⟩,(R u45 Z2299 45),Z3415⟩,⟨⟨(R u107 (R u91 Z548 91) 107),(R Z6732 u16 16),(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,(R u91 Z1605 91),(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3691⟩,⟨⟨(R Z825 u78 78),Z6978,(R Z825 u78 78),(R Z825 u78 78)⟩,Z1862,(R Z2781 u120 120),(R (R Z4829 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4953 u26 26) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z959 u17 17) u23 23),(R (R Z7187 u16 16) u64 64),(R (R Z959 u17 17) u23 23),(R (R Z959 u17 17) u23 23)⟩,Z1953,(R u113 Z2928 113)⟩,⟨⟨Z194,Z5473,Z194,Z194⟩,⟨Z1101,(R Z7381 u16 16),Z1101,Z1101⟩,Z2202,Z3205⟩,⟨⟨Z388,Z6062,Z388,Z388⟩,⟨Z1413,(R Z7672 u64 64),Z1413,Z1413⟩,(R u109 Z2328 109),Z3495⟩,⟨⟨Z612,Z6796,Z612,Z612⟩,(R u94 Z1652 94),(R u49 Z2576 49),Z3794⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5053 u56 56) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z996,(R Z7300 u16 16),Z996,Z996⟩,Z1988,(R Z2997 u90 90)⟩,⟨⟨(R u14 Z258 14),(R (R (R (R Z5613 u26 26) u56 56) u90 90) u120 120),(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1140,Z7413,Z1140,Z1140⟩,(R u107 Z2227 107),(R (R Z3311 u120 120) u124 124)⟩,⟨⟨(R u1 Z414 1),Z6318,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u94 Z1494 94),(R u109 Z2361 109),Z3585⟩,⟨⟨(R (R (R u14 Z692 14) u16 16) u30 30),(R Z6901 u16 16),(R (R (R u14 Z692 14) u16 16) u30 30),(R (R (R u14 Z692 14) u16 16) u30 30)⟩,(R Z1756 u33 33),(R Z2651 u56 56),Z3862⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5267,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1020,(R Z7321 u16 16),Z1020,Z1020⟩,Z2049,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z300,(R (R Z5638 u26 26) u90 90),Z300,Z300⟩,⟨(R u87 Z1198 87),(R Z7482 u64 64),(R u87 Z1198 87),(R u87 Z1198 87)⟩,(R u43 Z2247 43),Z3372⟩,⟨⟨(R Z509 u90 90),Z6462,(R Z509 u90 90),(R Z509 u90 90)⟩,Z1575,Z2482,Z3637⟩,⟨⟨Z776,Z6934,Z776,Z776⟩,(R u107 Z1818 107),(R u113 Z2719 113),Z3886⟩⟩,⟨⟨⟨Z174,(R (R Z5369 u56 56) u120 120),Z174,Z174⟩,⟨Z1040,(R Z7341 u16 16),Z1040,Z1040⟩,Z2090,Z3153⟩,⟨⟨Z359,(R (R Z5743 u56 56) u120 120),Z359,Z359⟩,⟨(R Z1253 u120 120),Z7593,(R Z1253 u120 120),(R Z1253 u120 120)⟩,(R u45 Z2308 45),Z3437⟩,⟨⟨(R u107 (R u91 Z557 91) 107),(R Z6766 u16 16),(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,(R u91 (R u87 Z1609 87) 91),(R u49 Z2527 49),Z3713⟩,⟨⟨Z883,Z7017,Z883,Z883⟩,Z1870,Z2785,(R (R (R (R Z4834 u26 26) u56 56) u90 90) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4981 u26 26) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z970 91),Z7234,(R u91 Z970 91),(R u91 Z970 91)⟩,Z1962,(R u60 Z2947 60)⟩,⟨⟨(R u65 Z221 65),(R (R Z5499 u56 56) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1108,(R (R Z7391 u16 16) u64 64),Z1108,Z1108⟩,Z2206,(R Z3235 u64 64)⟩,⟨⟨Z393,(R Z6234 u16 16),Z393,Z393⟩,⟨(R (R Z1434 u26 26) u27 27),(R Z7684 u64 64),(R (R Z1434 u26 26) u27 27),(R (R Z1434 u26 26) u27 27)⟩,(R u45 Z2332 45),Z3501⟩,⟨⟨Z616,Z6808,Z616,Z616⟩,(R u94 Z1663 94),(R u113 Z2602 113),Z3816⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5214,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1000,(R Z7304 u16 16),Z1000,Z1000⟩,Z1993,(R u60 (R u43 Z3005 43) 60)⟩,⟨⟨(R u14 Z267 14),(R (R Z5620 u26 26) u90 90),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u87 Z1178 87),Z7423,(R u87 Z1178 87),(R u87 Z1178 87)⟩,(R u107 Z2232 107),(R (R Z3316 u120 120) u124 124)⟩,⟨⟨Z455,Z6350,Z455,Z455⟩,(R u94 Z1500 94),(R u45 (R u43 Z2394 43) 45),Z3606⟩,⟨⟨(R (R (R u14 Z697 14) u16 16) u30 30),(R Z6919 u16 16),(R (R (R u14 Z697 14) u16 16) u30 30),(R (R (R u14 Z697 14) u16 16) u30 30)⟩,Z1772,(R Z2678 u124 124),Z3868⟩⟩,⟨⟨⟨Z141,Z5305,Z141,Z141⟩,⟨Z1026,(R Z7327 u16 16),Z1026,Z1026⟩,Z2054,(R u45 Z3113 45)⟩,⟨⟨(R u87 Z332 87),(R (R (R (R Z5643 u26 26) u56 56) u90 90) u120 120),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1213,Z7507,Z1213,Z1213⟩,(R u43 Z2251 43),Z3388⟩,⟨⟨(R u43 Z516 43),(R Z6566 u64 64),(R u43 Z516 43),(R u43 Z516 43)⟩,(R (R Z1593 u23 23) u27 27),(R u49 Z2496 49),Z3656⟩,⟨⟨Z811,(R Z6945 u64 64),Z811,Z811⟩,Z1837,Z2731,(R (R Z4771 u26 26) u90 90)⟩⟩,⟨⟨⟨Z181,(R (R Z5399 u56 56) u120 120),Z181,Z181⟩,⟨(R (R Z1065 u17 17) u23 23),(R Z7357 u16 16),(R (R Z1065 u17 17) u23 23),(R (R Z1065 u17 17) u23 23)⟩,(R Z2100 u120 120),(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z372,Z5790,Z372,Z372⟩,⟨(R (R Z1279 u17 17) u26 26),Z7625,(R (R Z1279 u17 17) u26 26),(R (R Z1279 u17 17) u26 26)⟩,(R u45 Z2312 45),Z3455⟩,⟨⟨Z579,(R Z6774 u16 16),Z579,Z579⟩,(R u87 Z1613 87),(R u49 Z2531 49),Z3738⟩,⟨⟨(R (R Z907 u17 17) u26 26),(R Z7053 u16 16),(R (R Z907 u17 17) u26 26),(R (R Z907 u17 17) u26 26)⟩,Z1879,Z2804,Z4870⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4986 u26 26) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u91 Z982 91),(R Z7286 u64 64),(R u91 Z982 91),(R u91 Z982 91)⟩,Z1970,(R u60 Z2960 60)⟩,⟨⟨(R u65 Z231 65),(R (R Z5601 u26 26) u90 90),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u94 Z1126 94),(R (R Z7396 u16 16) u64 64),(R u94 Z1126 94),(R u94 Z1126 94)⟩,(R u43 Z2217 43),Z3260⟩,⟨⟨Z397,(R Z6246 u16 16),Z397,Z397⟩,⟨Z1456,(R Z7758 u64 64),Z1456,Z1456⟩,(R u45 (R u14 Z2336 14) 45),Z3521⟩,⟨⟨(R u45 (R u14 Z628 14) 45),Z6822,(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,(R u94 Z1667 94),(R u113 Z2613 113),Z3825⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5237 u26 26) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1004,(R Z7308 u16 16),Z1004,Z1004⟩,Z2018,(R u107 Z3042 107)⟩,⟨⟨Z283,(R (R Z5627 u26 26) u90 90),Z283,Z283⟩,⟨(R u87 Z1184 87),Z7430,(R u87 Z1184 87),(R u87 Z1184 87)⟩,(R u107 Z2239 107),Z3322⟩,⟨⟨(R u14 Z472 14),Z6418,(R u14 Z472 14),(R u14 Z472 14)⟩,(R u94 Z1549 94),(R u109 (R u107 Z2420 107) 109),Z3615⟩,⟨⟨(R Z748 u16 16),(R Z6925 u16 16),(R Z748 u16 16),(R Z748 u16 16)⟩,(R Z1779 u97 97),(R u49 Z2687 49),Z3878⟩⟩,⟨⟨⟨Z161,(R (R Z5341 u26 26) u90 90),Z161,Z161⟩,⟨Z1030,(R (R Z7331 u16 16) u64 64),Z1030,Z1030⟩,Z2062,(R u109 Z3137 109)⟩,⟨⟨(R u87 Z340 87),(R (R (R (R Z5649 u26 26) u56 56) u90 90) u120 120),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R Z1224 u23 23) u56 56),Z7567,(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,(R u107 Z2272 107),Z3394⟩,⟨⟨(R u43 Z530 43),Z6716,(R u43 Z530 43),(R u43 Z530 43)⟩,Z1601,(R u113 Z2508 113),Z3682⟩,⟨⟨Z821,Z6967,Z821,Z821⟩,Z1853,(R Z2757 u56 56),(R (R Z4800 u26 26) u90 90)⟩⟩,⟨⟨⟨Z185,(R (R Z5432 u26 26) u90 90),Z185,Z185⟩,⟨(R u87 Z1072 87),(R (R Z7361 u16 16) u64 64),(R u87 Z1072 87),(R u87 Z1072 87)⟩,(R u109 (R u107 Z2140 107) 109),(R u94 Z3191 94)⟩,⟨⟨(R Z377 u16 16),(R (R Z5813 u56 56) u120 120),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R (R Z1305 u81 81) u90 90),Z7644,(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,(R u109 Z2316 109),Z3462⟩,⟨⟨(R Z590 u16 16),Z6779,(R Z590 u16 16),(R Z590 u16 16)⟩,(R u91 Z1617 91),(R u113 Z2551 113),Z3760⟩,⟨⟨(R (R Z930 u81 81) u90 90),(R Z7174 u16 16),(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,Z1887,(R u87 Z2828 87),(R (R Z4890 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4939 u26 26) u90 90),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z936,(R Z7184 u16 16),Z936,Z936⟩,(R u109 Z1925 109),Z2893⟩,⟨⟨Z190,(R (R (R (R Z5439 u26 26) u56 56) u90 90) u120 120),Z190,Z190⟩,⟨Z1096,(R (R Z7376 u16 16) u64 64),Z1096,Z1096⟩,Z2177,(R u94 Z3202 94)⟩,⟨⟨Z382,(R (R Z5871 u56 56) u120 120),Z382,Z382⟩,⟨(R u91 Z1410 91),(R Z7651 u64 64),(R u91 Z1410 91),(R u91 Z1410 91)⟩,(R u109 Z2325 109),Z3488⟩,⟨⟨Z606,Z6789,Z606,Z606⟩,(R (R (R Z1649 u16 16) u30 30) u64 64),(R u113 Z2556 113),Z3769⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5023,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z993,(R Z7296 u16 16),Z993,Z993⟩,Z1984,(R (R Z2994 u90 90) u124 124)⟩,⟨⟨Z244,(R (R Z5607 u26 26) u90 90),Z244,Z244⟩,⟨(R u94 Z1135 94),(R Z7410 u64 64),(R u94 Z1135 94),(R u94 Z1135 94)⟩,(R u43 Z2224 43),Z3294⟩,⟨⟨Z402,(R Z6286 u16 16),Z402,Z402⟩,⟨(R Z1490 u30 30),(R Z7839 u64 64),(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R u109 Z2357 109),Z3553⟩,⟨⟨(R u109 Z663 109),(R Z6847 u64 64),(R u109 Z663 109),(R u109 Z663 109)⟩,(R Z1752 u33 33),(R u60 Z2636 60),Z3859⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5245 u26 26) u90 90),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1016,(R Z7317 u16 16),Z1016,Z1016⟩,Z2044,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R Z297 u78 78),(R (R (R (R Z5634 u26 26) u56 56) u90 90) u120 120),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u87 Z1194 87),Z7448,(R u87 Z1194 87),(R u87 Z1194 87)⟩,(R u43 Z2244 43),Z3353⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z6438,(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,(R u94 (R (R Z1570 u78 78) u90 90) 94),(R (R Z2459 u16 16) u64 64),Z3632⟩,⟨⟨Z773,(R Z6930 u16 16),Z773,Z773⟩,(R u43 Z1789 43),(R u113 Z2713 113),Z3883⟩⟩,⟨⟨⟨Z166,(R (R (R (R Z5348 u26 26) u56 56) u90 90) u120 120),Z166,Z166⟩,⟨Z1036,(R Z7338 u16 16),Z1036,Z1036⟩,Z2080,(R u109 Z3147 109)⟩,⟨⟨Z353,Z5730,Z353,Z353⟩,⟨(R u87 Z1233 87),Z7576,(R u87 Z1233 87),(R u87 Z1233 87)⟩,(R u45 Z2300 45),Z3432⟩,⟨⟨(R u107 Z551 107),Z6752,(R u107 Z551 107),(R u107 Z551 107)⟩,(R u87 Z1606 87),(R u49 Z2523 49),Z3707⟩,⟨⟨(R Z826 u78 78),(R Z6981 u64 64),(R Z826 u78 78),(R Z826 u78 78)⟩,Z1863,(R Z2782 u120 120),(R (R Z4830 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4957,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z960 u17 17) u27 27),Z7217,(R (R Z960 u17 17) u27 27),(R (R Z960 u17 17) u27 27)⟩,Z1955,(R u113 Z2937 113)⟩,⟨⟨(R u1 Z195 1),(R (R Z5477 u56 56) u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1102,(R Z7386 u16 16),Z1102,Z1102⟩,Z2203,Z3211⟩,⟨⟨Z390,Z6064,Z390,Z390⟩,⟨(R u60 Z1431 60),Z7680,(R u60 Z1431 60),(R u60 Z1431 60)⟩,Z2329,Z3496⟩,⟨⟨Z613,Z6801,Z613,Z613⟩,(R u94 Z1654 94),(R u49 Z2579 49),Z3799⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5195 u26 26) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z997,(R Z7301 u16 16),Z997,Z997⟩,Z1989,(R (R Z2998 u90 90) u124 124)⟩,⟨⟨(R u14 Z261 14),(R (R Z5617 u26 26) u90 90),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u94 Z1141 94),Z7415,(R u94 Z1141 94),(R u94 Z1141 94)⟩,(R u107 Z2228 107),(R (R Z3312 u120 120) u124 124)⟩,⟨⟨(R u65 Z437 65),Z6320,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u94 Z1497 94),(R u109 Z2363 109),Z3589⟩,⟨⟨(R (R u14 Z693 14) u16 16),(R Z6916 u64 64),(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,Z1768,(R (R Z2675 u120 120) u124 124),Z3863⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5273 u56 56) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1021,(R Z7322 u16 16),Z1021,Z1021⟩,Z2050,Z3105⟩,⟨⟨Z309,(R (R (R (R Z5639 u26 26) u56 56) u90 90) u120 120),Z309,Z309⟩,⟨(R u87 Z1199 87),(R Z7485 u64 64),(R u87 Z1199 87),(R u87 Z1199 87)⟩,(R u60 (R u43 Z2248 43) 60),Z3375⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z6464,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,Z1576,Z2483,Z3639⟩,⟨⟨Z808,Z6936,Z808,Z808⟩,(R u107 Z1819 107),(R u113 Z2720 113),(R (R Z4738 u26 26) u90 90)⟩⟩,⟨⟨⟨Z175,Z5383,Z175,Z175⟩,⟨Z1041,(R (R Z7342 u16 16) u64 64),Z1041,Z1041⟩,Z2093,Z3158⟩,⟨⟨Z360,Z5745,Z360,Z360⟩,⟨Z1254,(R Z7596 u64 64),Z1254,Z1254⟩,(R u45 Z2309 45),Z3451⟩,⟨⟨(R u107 (R u91 Z558 91) 107),(R Z6767 u16 16),(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,(R u91 Z1610 91),(R u49 Z2528 49),Z3719⟩,⟨⟨Z895,(R Z7021 u64 64),Z895,Z895⟩,Z1875,(R Z2786 u120 120),(R (R Z4836 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z4982 u26 26) u90 90),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u91 Z971 91),(R Z7237 u64 64),(R u91 Z971 91),(R u91 Z971 91)⟩,Z1964,(R u60 Z2949 60)⟩,⟨⟨(R u65 Z225 65),(R (R Z5504 u56 56) u120 120),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1111,(R Z7392 u16 16),Z1111,Z1111⟩,(R u43 Z2213 43),(R Z3236 u64 64)⟩,⟨⟨Z394,(R Z6236 u16 16),Z394,Z394⟩,⟨(R u91 Z1444 91),(R Z7687 u64 64),(R u91 Z1444 91),(R u91 Z1444 91)⟩,(R u45 (R u14 Z2333 14) 45),Z3506⟩,⟨⟨Z617,Z6818,Z617,Z617⟩,(R u94 Z1664 94),(R u113 Z2603 113),Z3817⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5217,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1001,(R Z7305 u16 16),Z1001,Z1001⟩,Z1994,(R u60 (R u43 Z3007 43) 60)⟩,⟨⟨Z270,(R (R (R (R Z5621 u26 26) u56 56) u90 90) u120 120),Z270,Z270⟩,⟨(R u87 Z1179 87),Z7424,(R u87 Z1179 87),(R u87 Z1179 87)⟩,(R u107 Z2233 107),Z3318⟩,⟨⟨Z459,Z6402,Z459,Z459⟩,(R u94 Z1501 94),(R u45 (R u43 Z2395 43) 45),Z3612⟩,⟨⟨Z724,(R Z6920 u16 16),Z724,Z724⟩,Z1774,(R (R Z2679 u120 120) u124 124),Z3873⟩⟩,⟨⟨⟨Z158,(R (R Z5308 u56 56) u120 120),Z158,Z158⟩,⟨Z1027,(R Z7328 u16 16),Z1027,Z1027⟩,Z2056,(R u45 Z3115 45)⟩,⟨⟨Z333,(R (R Z5645 u26 26) u90 90),Z333,Z333⟩,⟨Z1215,(R Z7511 u64 64),Z1215,Z1215⟩,(R u60 (R u43 Z2252 43) 60),Z3390⟩,⟨⟨(R u43 Z519 43),(R Z6568 u64 64),(R u43 Z519 43),(R u43 Z519 43)⟩,(R (R Z1597 u23 23) u27 27),(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3672⟩,⟨⟨Z812,Z6959,Z812,Z812⟩,Z1847,Z2734,(R (R Z4786 u26 26) u90 90)⟩⟩,⟨⟨⟨Z182,(R (R Z5404 u56 56) u120 120),Z182,Z182⟩,⟨(R (R Z1068 u17 17) u23 23),(R Z7358 u16 16),(R (R Z1068 u17 17) u23 23),(R (R Z1068 u17 17) u23 23)⟩,(R Z2101 u120 120),(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R Z374 u16 16),(R (R Z5792 u56 56) u120 120),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u91 Z1292 91),Z7628,(R u91 Z1292 91),(R u91 Z1292 91)⟩,(R u109 Z2313 109),Z3456⟩,⟨⟨(R Z586 u16 16),(R Z6775 u16 16),(R Z586 u16 16),(R Z586 u16 16)⟩,Z1614,(R u49 Z2532 49),Z3756⟩,⟨⟨(R (R Z908 u17 17) u26 26),(R Z7055 u16 16),(R (R Z908 u17 17) u26 26),(R (R Z908 u17 17) u26 26)⟩,Z1882,(R (R Z2809 u23 23) u56 56),(R (R Z4872 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R (R (R Z4987 u26 26) u56 56) u90 90) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z989,(R Z7292 u64 64),Z989,Z989⟩,Z1973,(R Z2971 u26 26)⟩,⟨⟨(R u65 Z232 65),(R (R Z5602 u26 26) u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u94 Z1129 94),(R (R Z7397 u16 16) u64 64),(R u94 Z1129 94),(R u94 Z1129 94)⟩,(R u43 Z2218 43),Z3261⟩,⟨⟨Z398,(R Z6248 u16 16),Z398,Z398⟩,⟨(R (R Z1465 u90 90) u124 124),(R Z7765 u64 64),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,(R u45 Z2337 45),Z3524⟩,⟨⟨(R u45 Z634 45),Z6824,(R u45 Z634 45),(R u45 Z634 45)⟩,Z1668,(R u113 Z2614 113),Z3830⟩⟩,⟨⟨⟨Z87,(R (R Z5238 u26 26) u90 90),Z87,Z87⟩,⟨Z1005,(R Z7310 u16 16),Z1005,Z1005⟩,Z2020,(R u107 (R u91 Z3044 91) 107)⟩,⟨⟨Z286,(R (R (R (R Z5628 u26 26) u56 56) u90 90) u120 120),Z286,Z286⟩,⟨(R u87 Z1186 87),(R Z7433 u64 64),(R u87 Z1186 87),(R u87 Z1186 87)⟩,(R u107 Z2240 107),Z3327⟩,⟨⟨(R u14 Z477 14),Z6422,(R u14 Z477 14),(R u14 Z477 14)⟩,(R u94 Z1554 94),(R u109 (R u107 Z2421 107) 109),Z3616⟩,⟨⟨(R Z749 u16 16),(R Z6926 u16 16),(R Z749 u16 16),(R Z749 u16 16)⟩,(R Z1780 u97 97),(R u49 Z2688 49),Z3879⟩⟩,⟨⟨⟨Z162,(R (R Z5344 u26 26) u90 90),Z162,Z162⟩,⟨Z1031,(R Z7333 u16 16),Z1031,Z1031⟩,Z2064,(R u109 Z3139 109)⟩,⟨⟨(R u87 Z343 87),(R (R Z5652 u26 26) u90 90),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1228 87),Z7568,(R u87 Z1228 87),(R u87 Z1228 87)⟩,(R u107 Z2273 107),Z3395⟩,⟨⟨(R u107 Z542 107),Z6725,(R u107 Z542 107),(R u107 Z542 107)⟩,Z1602,(R u113 Z2511 113),Z3683⟩,⟨⟨Z822,(R Z6970 u64 64),Z822,Z822⟩,Z1856,Z2770,Z4804⟩⟩,⟨⟨⟨Z186,(R (R Z5435 u26 26) u90 90),Z186,Z186⟩,⟨(R u87 Z1082 87),(R Z7372 u16 16),(R u87 Z1082 87),(R u87 Z1082 87)⟩,(R u109 (R u107 Z2141 107) 109),(R u94 Z3193 94)⟩,⟨⟨(R Z378 u16 16),(R (R Z5824 u56 56) u120 120),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u91 Z1388 91),Z7645,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u109 Z2317 109),Z3463⟩,⟨⟨(R Z591 u16 16),Z6781,(R Z591 u16 16),(R Z591 u16 16)⟩,(R u87 Z1618 87),(R u113 Z2552 113),Z3762⟩,⟨⟨(R (R Z931 u81 81) u90 90),(R Z7175 u16 16),(R (R Z931 u81 81) u90 90),(R (R Z931 u81 81) u90 90)⟩,Z1889,Z2830,(R (R Z4899 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z4946,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R (R Z957 u17 17) u23 23) u27 27),(R Z7185 u16 16),(R (R (R Z957 u17 17) u23 23) u27 27),(R (R (R Z957 u17 17) u23 23) u27 27)⟩,(R Z1939 u97 97),(R u49 Z2902 49)⟩,⟨⟨Z192,(R (R Z5442 u26 26) u90 90),Z192,Z192⟩,⟨Z1098,(R Z7378 u16 16),Z1098,Z1098⟩,Z2178,(R u94 Z3203 94)⟩,⟨⟨Z384,Z5978,Z384,Z384⟩,⟨(R u91 Z1411 91),Z7663,(R u91 Z1411 91),(R u91 Z1411 91)⟩,(R u109 Z2326 109),Z3489⟩,⟨⟨Z608,(R Z6792 u64 64),Z608,Z608⟩,(R (R Z1650 u16 16) u64 64),(R u113 Z2557 113),Z3773⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5047 u56 56) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z994,(R Z7297 u16 16),Z994,Z994⟩,Z1985,(R (R Z2995 u90 90) u124 124)⟩,⟨⟨Z247,(R (R Z5611 u26 26) u90 90),Z247,Z247⟩,⟨(R u94 Z1136 94),Z7411,(R u94 Z1136 94),(R u94 Z1136 94)⟩,(R u43 Z2225 43),Z3300⟩,⟨⟨Z406,(R Z6288 u16 16),Z406,Z406⟩,⟨(R Z1491 u30 30),Z7844,(R Z1491 u30 30),(R Z1491 u30 30)⟩,(R u109 Z2358 109),Z3555⟩,⟨⟨(R u109 Z664 109),Z6859,(R u109 Z664 109),(R u109 Z664 109)⟩,(R Z1754 u33 33),(R u60 Z2642 60),Z3860⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5246 u26 26) u90 90),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1017,(R Z7318 u16 16),Z1017,Z1017⟩,Z2046,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R Z298 u78 78),(R (R Z5636 u26 26) u90 90),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u87 Z1195 87),(R Z7452 u64 64),(R u87 Z1195 87),(R u87 Z1195 87)⟩,(R u60 (R u43 Z2245 43) 60),Z3357⟩,⟨⟨(R Z507 u78 78),Z6442,(R Z507 u78 78),(R Z507 u78 78)⟩,(R u94 (R (R Z1571 u78 78) u90 90) 94),(R (R Z2460 u16 16) u64 64),Z3633⟩,⟨⟨Z774,(R (R Z6931 u16 16) u64 64),Z774,Z774⟩,(R u43 Z1792 43),(R u113 Z2714 113),Z3884⟩⟩,⟨⟨⟨Z167,(R (R Z5350 u26 26) u90 90),Z167,Z167⟩,⟨Z1037,(R Z7339 u16 16),Z1037,Z1037⟩,Z2084,(R u109 Z3150 109)⟩,⟨⟨Z354,(R (R Z5734 u56 56) u120 120),Z354,Z354⟩,⟨(R u87 Z1235 87),(R Z7577 u64 64),(R u87 Z1235 87),(R u87 Z1235 87)⟩,(R u45 Z2301 45),Z3433⟩,⟨⟨(R u107 (R u91 Z554 91) 107),(R Z6764 u16 16),(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,(R u87 Z1607 87),(R u49 Z2525 49),Z3708⟩,⟨⟨(R Z827 u78 78),Z6997,(R Z827 u78 78),(R Z827 u78 78)⟩,Z1866,(R Z2783 u120 120),(R (R Z4831 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4961,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R (R Z962 u17 17) u23 23) u27 27),Z7228,(R (R (R Z962 u17 17) u23 23) u27 27),(R (R (R Z962 u17 17) u23 23) u27 27)⟩,Z1956,Z2942⟩,⟨⟨(R u1 Z200 1),Z5482,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1105,(R Z7388 u16 16),Z1105,Z1105⟩,Z2204,(R Z3232 u64 64)⟩,⟨⟨Z391,Z6118,Z391,Z391⟩,⟨(R u60 Z1432 60),(R Z7681 u64 64),(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u45 Z2330 45),Z3498⟩,⟨⟨Z614,(R Z6805 u64 64),Z614,Z614⟩,(R u94 Z1655 94),(R u49 Z2588 49),Z3800⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5204 u56 56) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z998,(R Z7302 u16 16),Z998,Z998⟩,Z1990,Z2999⟩,⟨⟨(R u14 Z262 14),(R (R Z5618 u26 26) u90 90),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1144,Z7419,Z1144,Z1144⟩,(R u107 Z2229 107),(R Z3313 u124 124)⟩,⟨⟨(R u65 Z440 65),(R Z6346 u64 64),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u94 Z1498 94),(R u45 (R u43 Z2383 43) 45),Z3591⟩,⟨⟨(R (R (R u14 Z694 14) u16 16) u30 30),(R Z6917 u16 16),(R (R (R u14 Z694 14) u16 16) u30 30),(R (R (R u14 Z694 14) u16 16) u30 30)⟩,Z1770,(R (R Z2676 u120 120) u124 124),Z3864⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5281 u56 56) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1022,(R Z7325 u16 16),Z1022,Z1022⟩,Z2051,(R u45 Z3108 45)⟩,⟨⟨(R Z323 u23 23),(R (R Z5641 u26 26) u90 90),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1201,Z7502,Z1201,Z1201⟩,(R u43 Z2249 43),Z3378⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R Z6490 u64 64),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,Z1582,Z2484,Z3641⟩,⟨⟨Z809,Z6938,Z809,Z809⟩,(R u107 Z1828 107),(R u113 Z2725 113),Z4743⟩⟩,⟨⟨⟨Z178,Z5384,Z178,Z178⟩,⟨Z1042,(R Z7348 u16 16),Z1042,Z1042⟩,(R Z2098 u120 120),Z3163⟩,⟨⟨Z365,(R (R Z5748 u56 56) u120 120),Z365,Z365⟩,⟨(R (R (R Z1275 u17 17) u26 26) u27 27),Z7608,(R (R (R Z1275 u17 17) u26 26) u27 27),(R (R (R Z1275 u17 17) u26 26) u27 27)⟩,(R u45 Z2310 45),Z3452⟩,⟨⟨Z565,(R Z6769 u16 16),Z565,Z565⟩,(R u91 Z1611 91),(R u49 Z2529 49),Z3733⟩,⟨⟨(R (R Z904 u17 17) u26 26),(R Z7026 u64 64),(R (R Z904 u17 17) u26 26),(R (R Z904 u17 17) u26 26)⟩,Z1876,Z2787,(R (R Z4837 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4984 u26 26) u90 90),Z35,Z35⟩,⟨(R u91 (R u87 Z979 87) 91),Z7253,(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,Z1965,(R u60 Z2957 60)⟩,⟨⟨(R u65 Z226 65),(R (R Z5599 u26 26) u90 90),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1114,(R Z7393 u16 16),Z1114,Z1114⟩,(R u43 Z2214 43),Z3237⟩,⟨⟨Z395,(R Z6242 u16 16),Z395,Z395⟩,⟨(R u91 Z1445 91),(R Z7729 u64 64),(R u91 Z1445 91),(R u91 Z1445 91)⟩,(R u45 Z2334 45),Z3517⟩,⟨⟨Z618,Z6819,Z618,Z618⟩,(R u94 Z1665 94),(R u113 Z2604 113),Z3818⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5218 u56 56) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1002,(R (R Z7306 u16 16) u64 64),Z1002,Z1002⟩,Z2006,(R u107 Z3037 107)⟩,⟨⟨Z276,(R (R Z5623 u26 26) u90 90),Z276,Z276⟩,⟨(R u87 Z1180 87),Z7426,(R u87 Z1180 87),(R u87 Z1180 87)⟩,(R u107 Z2234 107),Z3319⟩,⟨⟨(R u14 Z460 14),Z6410,(R u14 Z460 14),(R u14 Z460 14)⟩,Z1518,(R u109 (R u107 Z2409 107) 109),Z3613⟩,⟨⟨(R Z746 u16 16),(R Z6922 u16 16),(R Z746 u16 16),(R Z746 u16 16)⟩,Z1775,(R (R Z2680 u120 120) u124 124),Z3874⟩⟩,⟨⟨⟨Z159,(R (R Z5309 u56 56) u120 120),Z159,Z159⟩,⟨Z1028,(R Z7329 u16 16),Z1028,Z1028⟩,Z2058,(R u45 Z3121 45)⟩,⟨⟨(R u87 Z334 87),(R (R Z5646 u26 26) u90 90),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1218,Z7526,Z1218,Z1218⟩,(R u107 Z2269 107),Z3392⟩,⟨⟨(R u43 Z521 43),Z6616,(R u43 Z521 43),(R u43 Z521 43)⟩,(R u91 Z1599 91),(R u113 Z2506 113),Z3675⟩,⟨⟨Z813,Z6961,Z813,Z813⟩,Z1849,Z2754,Z4793⟩⟩,⟨⟨⟨Z183,(R (R Z5408 u56 56) u120 120),Z183,Z183⟩,⟨(R u87 Z1070 87),(R Z7359 u16 16),(R u87 Z1070 87),(R u87 Z1070 87)⟩,(R u45 (R u43 Z2103 43) 45),(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R Z375 u16 16),Z5801,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u91 Z1293 91),Z7639,(R u91 Z1293 91),(R u91 Z1293 91)⟩,(R u109 Z2314 109),Z3458⟩,⟨⟨(R Z587 u16 16),(R Z6777 u16 16),(R Z587 u16 16),(R Z587 u16 16)⟩,(R u91 (R u87 Z1615 87) 91),(R u113 Z2549 113),Z3758⟩,⟨⟨Z921,(R Z7056 u16 16),Z921,Z921⟩,Z1885,(R (R Z2810 u23 23) u56 56),(R (R Z4879 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4989 u26 26) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z990,(R Z7293 u16 16),Z990,Z990⟩,Z1976,Z2978⟩,⟨⟨(R u65 Z233 65),(R (R Z5603 u26 26) u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u94 Z1130 94),Z7399,(R u94 Z1130 94),(R u94 Z1130 94)⟩,(R u43 Z2221 43),Z3262⟩,⟨⟨Z399,(R Z6278 u16 16),Z399,Z399⟩,⟨Z1466,(R Z7822 u64 64),Z1466,Z1466⟩,(R u45 (R u14 Z2338 14) 45),Z3525⟩,⟨⟨(R u109 Z657 109),Z6825,(R u109 Z657 109),(R u109 Z657 109)⟩,Z1676,(R u113 Z2616 113),Z3847⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5241 u26 26) u90 90),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1006,(R Z7313 u16 16),Z1006,Z1006⟩,Z2021,(R u107 (R u91 Z3045 91) 107)⟩,⟨⟨Z289,(R (R Z5630 u26 26) u90 90),Z289,Z289⟩,⟨(R u87 Z1187 87),Z7440,(R u87 Z1187 87),(R u87 Z1187 87)⟩,(R u107 Z2241 107),Z3328⟩,⟨⟨(R Z483 u26 26),Z6426,(R Z483 u26 26),(R Z483 u26 26)⟩,(R u94 Z1560 94),Z2435,Z3618⟩,⟨⟨Z752,(R Z6927 u16 16),Z752,Z752⟩,(R Z1781 u97 97),(R u49 Z2694 49),Z3880⟩⟩,⟨⟨⟨Z163,(R (R Z5345 u26 26) u90 90),Z163,Z163⟩,⟨Z1032,(R Z7335 u16 16),Z1032,Z1032⟩,Z2067,(R u109 Z3141 109)⟩,⟨⟨(R u87 Z345 87),(R (R Z5721 u56 56) u120 120),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u87 Z1229 87),Z7570,(R u87 Z1229 87),(R u87 Z1229 87)⟩,(R u107 Z2275 107),Z3399⟩,⟨⟨(R u107 Z545 107),Z6727,(R u107 Z545 107),(R u107 Z545 107)⟩,(R u91 (R u87 Z1603 87) 91),(R u113 Z2512 113),Z3684⟩,⟨⟨Z823,Z6972,Z823,Z823⟩,Z1858,Z2779,Z4805⟩⟩,⟨⟨⟨Z187,(R (R Z5436 u26 26) u90 90),Z187,Z187⟩,⟨(R u87 Z1083 87),(R Z7373 u16 16),(R u87 Z1083 87),(R u87 Z1083 87)⟩,Z2155,(R u94 Z3197 94)⟩,⟨⟨(R Z379 u16 16),(R (R Z5834 u56 56) u120 120),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u91 Z1407 91),Z7646,(R u91 Z1407 91),(R u91 Z1407 91)⟩,(R u109 Z2322 109),Z3464⟩,⟨⟨Z602,Z6783,Z602,Z602⟩,Z1625,(R u113 Z2553 113),Z3763⟩,⟨⟨(R Z932 u81 81),(R Z7176 u16 16),(R Z932 u81 81),(R Z932 u81 81)⟩,(R u45 Z1892 45),(R u87 Z2831 87),(R (R Z4900 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4948 u56 56) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R Z958 u17 17) u23 23) u27 27),(R Z7186 u16 16),(R (R (R Z958 u17 17) u23 23) u27 27),(R (R (R Z958 u17 17) u23 23) u27 27)⟩,Z1943,(R u113 Z2924 113)⟩,⟨⟨Z193,(R (R Z5469 u56 56) u120 120),Z193,Z193⟩,⟨Z1099,(R Z7379 u16 16),Z1099,Z1099⟩,Z2201,(R u94 Z3204 94)⟩,⟨⟨Z385,Z6050,Z385,Z385⟩,⟨(R u91 Z1412 91),Z7669,(R u91 Z1412 91),(R u91 Z1412 91)⟩,(R u109 Z2327 109),Z3493⟩,⟨⟨Z611,Z6794,Z611,Z611⟩,(R (R (R Z1651 u16 16) u30 30) u64 64),(R u113 Z2558 113),Z3774⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5052 u56 56) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z995,(R Z7299 u16 16),Z995,Z995⟩,Z1987,(R (R Z2996 u90 90) u124 124)⟩,⟨⟨(R u14 Z249 14),(R (R Z5612 u26 26) u90 90),(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u94 Z1138 94),Z7412,(R u94 Z1138 94),(R u94 Z1138 94)⟩,(R u107 Z2226 107),Z3306⟩,⟨⟨(R u1 Z408 1),(R (R Z6292 u16 16) u64 64),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u94 Z1493 94),(R u109 Z2360 109),Z3560⟩,⟨⟨(R Z665 u78 78),(R Z6885 u16 16),(R Z665 u78 78),(R Z665 u78 78)⟩,(R Z1755 u33 33),(R u60 Z2648 60),Z3861⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5264 u56 56) u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1018,(R Z7320 u16 16),Z1018,Z1018⟩,Z2048,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨(R Z299 u78 78),(R (R Z5637 u26 26) u90 90),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u87 Z1196 87),Z7464,(R u87 Z1196 87),(R u87 Z1196 87)⟩,(R u43 Z2246 43),Z3359⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R Z6446 u64 64),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,Z1572,Z2481,Z3635⟩,⟨⟨Z775,Z6933,Z775,Z775⟩,(R u107 Z1815 107),(R u113 Z2718 113),Z3885⟩⟩,⟨⟨⟨Z172,(R (R Z5351 u26 26) u90 90),Z172,Z172⟩,⟨Z1038,(R Z7340 u16 16),Z1038,Z1038⟩,Z2086,(R u109 Z3151 109)⟩,⟨⟨Z356,Z5736,Z356,Z356⟩,⟨Z1244,Z7584,Z1244,Z1244⟩,(R u45 Z2307 45),Z3434⟩,⟨⟨(R u107 Z556 107),(R Z6765 u16 16),(R u107 Z556 107),(R u107 Z556 107)⟩,Z1608,(R u49 Z2526 49),Z3710⟩,⟨⟨(R Z829 u78 78),Z7012,(R Z829 u78 78),(R Z829 u78 78)⟩,Z1867,(R Z2784 u120 120),(R (R Z4833 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4980 u26 26) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 (R u87 Z967 87) 91),Z7230,(R u91 (R u87 Z967 87) 91),(R u91 (R u87 Z967 87) 91)⟩,Z1959,Z2946⟩,⟨⟨(R u1 Z206 1),(R (R Z5495 u56 56) u120 120),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1107,(R Z7390 u16 16),Z1107,Z1107⟩,Z2205,(R Z3234 u64 64)⟩,⟨⟨Z392,Z6182,Z392,Z392⟩,⟨(R u60 Z1433 60),Z7683,(R u60 Z1433 60),(R u60 Z1433 60)⟩,(R u45 Z2331 45),Z3500⟩,⟨⟨Z615,Z6806,Z615,Z615⟩,(R u94 Z1662 94),(R u49 Z2591 49),Z3810⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5209 u26 26) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z999,(R Z7303 u16 16),Z999,Z999⟩,Z1991,(R u60 (R u43 Z3002 43) 60)⟩,⟨⟨Z263,(R (R Z5619 u26 26) u90 90),Z263,Z263⟩,⟨(R u87 Z1177 87),(R Z7422 u64 64),(R u87 Z1177 87),(R u87 Z1177 87)⟩,(R u107 Z2230 107),(R (R Z3315 u120 120) u124 124)⟩,⟨⟨(R u65 Z449 65),(R Z6348 u64 64),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u94 Z1499 94),(R u45 (R u43 Z2393 43) 45),Z3595⟩,⟨⟨(R (R (R u14 Z695 14) u16 16) u30 30),(R Z6918 u16 16),(R (R (R u14 Z695 14) u16 16) u30 30),(R (R (R u14 Z695 14) u16 16) u30 30)⟩,Z1771,(R Z2677 u120 120),Z3866⟩⟩,⟨⟨⟨Z139,(R (R Z5303 u56 56) u120 120),Z139,Z139⟩,⟨Z1025,(R Z7326 u16 16),Z1025,Z1025⟩,Z2053,(R u45 Z3111 45)⟩,⟨⟨(R u87 Z329 87),(R (R Z5642 u26 26) u90 90),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1212,Z7504,Z1212,Z1212⟩,(R u60 (R u43 Z2250 43) 60),Z3385⟩,⟨⟨Z512,(R Z6492 u64 64),Z512,Z512⟩,Z1588,Z2485,Z3654⟩,⟨⟨Z810,Z6942,Z810,Z810⟩,(R Z1833 u97 97),(R u113 Z2726 113),Z4745⟩⟩,⟨⟨⟨Z180,(R (R Z5393 u56 56) u120 120),Z180,Z180⟩,⟨Z1050,(R Z7355 u16 16),Z1050,Z1050⟩,(R Z2099 u120 120),(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z369,(R (R Z5749 u56 56) u120 120),Z369,Z369⟩,⟨(R (R (R Z1278 u17 17) u26 26) u27 27),Z7614,(R (R (R Z1278 u17 17) u26 26) u27 27),(R (R (R Z1278 u17 17) u26 26) u27 27)⟩,(R u45 Z2311 45),Z3454⟩,⟨⟨Z573,(R Z6773 u16 16),Z573,Z573⟩,(R u87 Z1612 87),(R u49 Z2530 49),Z3735⟩,⟨⟨(R Z906 u17 17),(R Z7033 u64 64),(R Z906 u17 17),(R Z906 u17 17)⟩,Z1877,Z2801,(R (R Z4855 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4985 u26 26) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 (R u87 Z980 87) 91),Z7268,(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,Z1968,(R u60 Z2958 60)⟩,⟨⟨(R u65 Z227 65),(R (R Z5600 u26 26) u90 90),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u94 Z1123 94),(R (R Z7394 u16 16) u64 64),(R u94 Z1123 94),(R u94 Z1123 94)⟩,(R u43 Z2216 43),Z3258⟩,⟨⟨Z396,(R Z6244 u16 16),Z396,Z396⟩,⟨(R u91 Z1447 91),Z7744,(R u91 Z1447 91),(R u91 Z1447 91)⟩,(R u45 Z2335 45),Z3519⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z6821,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,(R u94 Z1666 94),(R u113 Z2605 113),Z3823⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5236 u26 26) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1003,(R Z7307 u16 16),Z1003,Z1003⟩,Z2017,(R u107 (R u91 Z3041 91) 107)⟩,⟨⟨Z277,(R (R Z5624 u26 26) u90 90),Z277,Z277⟩,⟨(R u87 Z1181 87),Z7429,(R u87 Z1181 87),(R u87 Z1181 87)⟩,(R u107 Z2238 107),Z3321⟩,⟨⟨(R u14 Z470 14),Z6412,(R u14 Z470 14),(R u14 Z470 14)⟩,(R u94 Z1547 94),(R u109 (R u107 Z2419 107) 109),Z3614⟩,⟨⟨(R Z747 u16 16),(R Z6924 u16 16),(R Z747 u16 16),(R Z747 u16 16)⟩,(R Z1778 u97 97),(R u49 Z2682 49),Z3875⟩⟩,⟨⟨⟨Z160,(R (R Z5323 u56 56) u120 120),Z160,Z160⟩,⟨Z1029,(R Z7330 u16 16),Z1029,Z1029⟩,Z2060,(R u109 Z3134 109)⟩,⟨⟨Z335,(R (R (R (R Z5648 u26 26) u56 56) u90 90) u120 120),Z335,Z335⟩,⟨(R (R Z1223 u23 23) u56 56),(R Z7563 u64 64),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,(R u107 Z2270 107),Z3393⟩,⟨⟨(R u43 Z525 43),(R Z6715 u16 16),(R u43 Z525 43),(R u43 Z525 43)⟩,(R u87 Z1600 87),(R u113 Z2507 113),Z3680⟩,⟨⟨Z820,Z6963,Z820,Z820⟩,Z1850,(R Z2755 u56 56),(R (R Z4795 u56 56) u120 120)⟩⟩,⟨⟨⟨Z184,(R (R Z5414 u56 56) u120 120),Z184,Z184⟩,⟨(R u87 Z1071 87),(R Z7360 u16 16),(R u87 Z1071 87),(R u87 Z1071 87)⟩,(R u109 (R u107 Z2129 107) 109),(R u94 Z3188 94)⟩,⟨⟨Z376,(R (R Z5803 u56 56) u120 120),Z376,Z376⟩,⟨(R u91 Z1296 91),(R Z7642 u64 64),(R u91 Z1296 91),(R u91 Z1296 91)⟩,(R u109 Z2315 109),Z3460⟩,⟨⟨(R Z588 u16 16),(R (R Z6778 u16 16) u64 64),(R Z588 u16 16),(R Z588 u16 16)⟩,(R u91 (R u87 Z1616 87) 91),(R u113 Z2550 113),Z3759⟩,⟨⟨Z922,(R Z7173 u16 16),Z922,Z922⟩,Z1886,Z2827,Z4882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z4990 u26 26) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z991,(R Z7294 u16 16),Z991,Z991⟩,Z1979,Z2989⟩,⟨⟨(R u65 Z237 65),(R (R (R (R Z5604 u26 26) u56 56) u90 90) u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1131,Z7401,Z1131,Z1131⟩,(R u43 Z2222 43),Z3263⟩,⟨⟨Z400,(R Z6281 u16 16),Z400,Z400⟩,⟨Z1477,(R Z7829 u64 64),Z1477,Z1477⟩,(R u45 (R u14 Z2339 14) 45),Z3546⟩,⟨⟨(R u109 Z659 109),(R Z6828 u64 64),(R u109 Z659 109),(R u109 Z659 109)⟩,Z1731,(R u113 Z2617 113),Z3854⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5242 u26 26) u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1007,(R Z7315 u16 16),Z1007,Z1007⟩,Z2032,(R u60 Z3067 60)⟩,⟨⟨(R Z294 u78 78),(R (R Z5631 u26 26) u90 90),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u87 Z1190 87),(R Z7443 u64 64),(R u87 Z1190 87),(R u87 Z1190 87)⟩,Z2242,Z3351⟩,⟨⟨Z489,Z6430,Z489,Z489⟩,(R u94 (R (R Z1566 u78 78) u90 90) 94),(R Z2457 u16 16),Z3619⟩,⟨⟨Z761,(R Z6928 u16 16),Z761,Z761⟩,(R Z1782 u97 97),(R u113 Z2708 113),Z3881⟩⟩,⟨⟨⟨Z164,(R (R Z5346 u26 26) u90 90),Z164,Z164⟩,⟨Z1033,(R Z7336 u16 16),Z1033,Z1033⟩,(R Z2072 u56 56),(R u109 Z3143 109)⟩,⟨⟨(R u87 Z346 87),Z5723,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1230 87),Z7571,(R u87 Z1230 87),(R u87 Z1230 87)⟩,(R u107 Z2277 107),Z3412⟩,⟨⟨(R u107 Z547 107),(R Z6730 u64 64),(R u107 Z547 107),(R u107 Z547 107)⟩,(R u91 Z1604 91),(R u113 Z2515 113),Z3688⟩,⟨⟨(R Z824 u78 78),Z6974,(R Z824 u78 78),(R Z824 u78 78)⟩,Z1859,Z2780,(R (R Z4827 u26 26) u90 90)⟩⟩,⟨⟨⟨Z188,(R (R Z5437 u26 26) u90 90),Z188,Z188⟩,⟨(R Z1093 u81 81),(R Z7374 u16 16),(R Z1093 u81 81),(R Z1093 u81 81)⟩,Z2175,(R u94 Z3199 94)⟩,⟨⟨Z380,(R (R Z5849 u56 56) u120 120),Z380,Z380⟩,⟨(R u91 Z1408 91),Z7647,(R u91 Z1408 91),(R u91 Z1408 91)⟩,(R u109 Z2323 109),Z3465⟩,⟨⟨Z603,Z6785,Z603,Z603⟩,Z1630,(R u113 Z2554 113),Z3764⟩,⟨⟨(R (R Z933 u81 81) u90 90),(R Z7178 u16 16),(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,(R u109 Z1918 109),(R u87 Z2833 87),(R (R Z4924 u26 26) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18814 ok18814)
